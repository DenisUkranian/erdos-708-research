import Mathlib.Tactic

namespace Erdos708.IntegralBound.CapShift

/-! Count set bits in parallel by adding adjacent blocks of equal width. -/

private def laneMask (b t : Nat) := (2^((b+b)*t)-1) / (2^b+1)
private def merge (b t x : Nat) := (x &&& laneMask b t) + ((x >>> b) &&& laneMask b t)
private noncomputable def levels (k bits j : Nat) := Nat.rec (motive := fun _ => Nat) bits
  (fun u prev => merge (2^u) ((2^k)/(2^u+2^u)) prev) j

/-- Number of set bits among the bottom `2^k` positions. -/
noncomputable def pop (k bits : Nat) := levels k bits k % 2^(2^k)

private theorem mask_step (b t : Nat)
    (h : (2^b+1) * laneMask b t + 1 = 2^((b+b)*t)) :
    2^((b+b)*(t+1)) = (2^b+1) * ((2^b-1) + 2^(b+b) * laneMask b t) + 1 := by
  rw [Nat.mul_succ, pow_add, ← h, pow_add 2 b b]
  have hpos := Nat.two_pow_pos b
  generalize 2^b = a at *
  cases a with
  | zero => omega
  | succ a => rw [Nat.succ_sub_one]; ring

private theorem mask_rec (b t : Nat) :
    laneMask b (t+1) = 2^b-1 + 2^(b+b) * laneMask b t := by
  have hm (i : Nat) : (2^b+1) * laneMask b i + 1 = 2^((b+b)*i) := by
    induction i with
    | zero => simp [laneMask]
    | succ i ih =>
      rw [mask_step b i ih]
      congr 2
      rw [laneMask]
      rw [mask_step b i ih, Nat.add_sub_cancel, Nat.mul_div_cancel_left _ (by positivity)]
  apply Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2^b+1)
  exact Nat.add_right_cancel ((hm (t+1)).trans (mask_step b t (hm t)))

private theorem land_rec (b t x : Nat) :
    x &&& laneMask b (t+1) = x % 2^b + 2^(b+b) * ((x/2^(b+b)) &&& laneMask b t) := by
  have hb : 2^b-1 < 2^(b+b) := by
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (show b ≤ b+b by omega)
    have := Nat.two_pow_pos b
    omega
  rw [← Nat.mod_add_div (x &&& laneMask b (t+1)) (2^(b+b)), Nat.and_mod_two_pow,
      Nat.and_div_two_pow, mask_rec, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb,
      Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hb, Nat.zero_add,
      Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega : b ≤ b+b))]

private theorem merge_rec (b t x : Nat) :
    merge b (t+1) x =
      (x % 2^b + x / 2^b % 2^b) + 2^(b+b) * merge b t (x/2^(b+b)) := by
  unfold merge
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, land_rec, land_rec,
      Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, mul_comm ((2:Nat)^b) (2^(b+b))]
  ring

private theorem merge_bound (b x : Nat) (hb : 0 < b) :
    x % 2^b + x / 2^b % 2^b < 2^(b+b) := by
  have h := Nat.pow_le_pow_right (by decide : 0 < 2) hb
  rw [pow_one] at h
  rw [pow_add]
  have h₁ := Nat.mod_lt x (Nat.two_pow_pos b)
  have h₂ := Nat.mod_lt (x / 2^b) (Nat.two_pow_pos b)
  have := Nat.mul_le_mul_right (2^b) h
  omega

private def chunk (b i x : Nat) := x / 2^(b*i) % 2^b

private theorem chunk_add (b i j x : Nat) :
    chunk b (i+j) x = chunk b i (x / 2^(b*j)) := by
  unfold chunk
  rw [Nat.div_div_eq_div_mul, Nat.mul_add, pow_add, mul_comm (2^(b*i))]

private theorem chunk_merge (b t x i : Nat) (hb : 0 < b) (hi : i < t) :
    chunk (b+b) i (merge b t x) = chunk b (i+i) x + chunk b (i+i+1) x := by
  induction i generalizing x t with
  | zero =>
    cases t with
    | zero => omega
    | succ t =>
      rw [merge_rec]
      simp only [chunk, Nat.mul_zero, pow_zero, Nat.div_one, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (merge_bound b x hb), Nat.zero_add, Nat.mul_one]
  | succ i ih =>
    cases t with
    | zero => omega
    | succ t =>
      rw [chunk_add, Nat.mul_one, merge_rec, Nat.add_mul_div_left _ _ (by positivity),
          Nat.div_eq_of_lt (merge_bound b x hb), Nat.zero_add, ih t _ (by omega)]
      rw [show i+1+(i+1) = i+i+2 by omega, show i+i+2+1 = i+i+1+2 by omega,
          chunk_add b (i+i) 2 x, chunk_add b (i+i+1) 2 x, Nat.mul_two]

private def bitSum (bits start w : Nat) :=
  ∑ i ∈ Finset.range w, if bits.testBit (start+i) = true then (1:Nat) else 0

private theorem bitSum_double (bits start w : Nat) :
    bitSum bits start (w+w) = bitSum bits start w + bitSum bits (start+w) w := by
  simp only [bitSum, Finset.sum_range_add, add_assoc]

private theorem levels_chunk (k bits j i : Nat) (h : (i+1)*2^j ≤ 2^k) :
    chunk (2^j) i (levels k bits j) = bitSum bits (2^j*i) (2^j) := by
  induction j generalizing i with
  | zero =>
    change chunk (2^0) i bits = _
    simp only [bitSum, chunk, pow_zero, one_mul, pow_one, Finset.sum_range_one, add_zero,
      Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq]
    rcases Nat.mod_two_eq_zero_or_one (bits / 2^i) with h' | h' <;> simp [h']
  | succ j ih =>
    change chunk _ _ (merge (2^j) ((2^k)/(2^j+2^j)) (levels k bits j)) = _
    rw [pow_succ, Nat.mul_two] at h ⊢
    have hi : i < (2^k)/(2^j+2^j) := (Nat.le_div_iff_mul_le (by positivity)).2 h
    have h₂ : (i+i+1+1)*2^j ≤ 2^k := by
      rw [show (i+i+1+1)*2^j = (i+1)*(2^j+2^j) by ring]
      exact h
    have h₁ := (Nat.mul_le_mul_right (2^j) (Nat.le_succ (i+i+1))).trans h₂
    rw [chunk_merge _ _ _ _ (by positivity) hi, ih (i+i) h₁, ih (i+i+1) h₂, bitSum_double,
        show 2^j*(i+i) = (2^j+2^j)*i by ring, show 2^j*(i+i+1) = (2^j+2^j)*i+2^j by ring]

theorem pop_eq (k bits : Nat) :
    pop k bits = ((Finset.range (2^k)).filter (fun i => bits.testBit i = true)).card := by
  simpa [chunk, pop, bitSum, Finset.sum_boole] using levels_chunk k bits k 0 (by simp)

end Erdos708.IntegralBound.CapShift
