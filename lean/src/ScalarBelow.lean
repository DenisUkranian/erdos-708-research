import CapShiftInduction

/-!
# An executable prime sieve and the finite scalar checks
-/

/-! ## Scalar Large Blocks -/

/-! A block certificate for the purely arithmetic part. The test uses
the lower endpoint for the prime cutoff, and the upper endpoint for all
three cumulative counts. Its soundness does not assume any sieve. -/
namespace Erdos708.IntegralBound.CapShift
open Finset

theorem scalarOmega_factorial (N : Nat) :
    scalarOmega N = ∑ p ∈ scalarPrimes N, N.factorial.factorization p := by
  have fact : N.factorial = ∏ i ∈ Ioc 0 N, i := by
    induction N with
    | zero => simp
    | succ n ih =>
      have eq : Ioc 0 (n+1) = insert (n+1) (Ioc 0 n) := by
        ext i
        simp only [mem_Ioc,mem_insert]
        omega
      rw [eq,prod_insert (by simp),Nat.factorial_succ,ih]
  unfold scalarOmega
  rw [fact]
  apply sum_congr rfl
  intro p _
  exact (Nat.factorization_prod_apply (g := fun i : Nat => i)
    (fun i hi => (mem_Ioc.mp hi).1.ne')).symm

theorem scalarPrimes_mono : Monotone scalarPrimes := by
  intro a b h
  exact filter_subset_filter _ (range_mono (Nat.succ_le_succ h))

theorem scalarOmega_mono : Monotone scalarOmega := by
  intro a b h
  unfold scalarOmega
  apply le_trans _ (sum_le_sum_of_subset (scalarPrimes_mono h))
  exact sum_le_sum (fun _ _ => sum_le_sum_of_subset (Ioc_subset_Ioc_right h))

/-- One line at the two endpoints covers the full block. The vacuous
case covers blocks with too few primes for the large-cutoff hypothesis. -/
def scalarBlock (L U k : Nat) : Prop :=
  let b := (scalarPrimes (L/3)).card + 2
  (scalarPrimes U).card < b ∨
    1 ≤ k ∧ scalarOmega U + ((k+2)*b + (2^(k+1)-1)*((scalarPrimes U).card-b)) +
      (2^k-1)*((scalarPrimes (U/2)).card-b) ≤ (k+2)*L

theorem scalarBlock_sound {L U k N : Nat} (good : scalarBlock L U k)
    (lo : L ≤ N) (hi : N ≤ U)
    (avail : (scalarPrimes (N/3)).card + 2 ≤ (scalarPrimes N).card) :
    1 ≤ k ∧ scalarLine N ((scalarPrimes (N/3)).card+2) k := by
  have ab : (scalarPrimes (L/3)).card + 2 ≤ (scalarPrimes (N/3)).card + 2 :=
    Nat.add_le_add_right (card_le_card (scalarPrimes_mono (Nat.div_le_div_right lo))) 2
  have n := card_le_card (scalarPrimes_mono hi)
  have half := card_le_card (scalarPrimes_mono (Nat.div_le_div_right (c := 2) hi))
  rcases good with vac | ⟨hk,budget⟩
  · exact ((ab.trans (avail.trans n)).not_gt vac).elim
  refine ⟨hk,scalarLine_mono hk ab avail ?_⟩
  exact le_trans (Nat.add_le_add (Nat.add_le_add (scalarOmega_mono hi)
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right n _)) _))
    (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right half _)))
    (budget.trans (Nat.mul_le_mul_left _ lo))

#print axioms scalarOmega_factorial
#print axioms scalarBlock_sound
end Erdos708.IntegralBound.CapShift

/-! ## Scalar Large Mask -/

/-! A kernel-computable sieve. The geometric-series quotient has a
one bit at multiples of d. Starting it at d² marks precisely the
integers requiring a composite witness at divisor d. -/
namespace Erdos708.IntegralBound.CapShift
open Finset

def strideMask (d n : Nat) := (2^(d*n)-1)/(2^d-1)

private theorem stride_step (d n : Nat) (hd : 0 < d) :
    strideMask d (n+1) = 2^d * strideMask d n + 1 := by
  have base := Nat.one_lt_two_pow hd.ne'
  have eq (m : Nat) : strideMask d m * (2^d-1) + 1 = 2^(d*m) := by
    induction m with
    | zero => simp [strideMask]
    | succ m ih =>
      rw [Nat.mul_succ,pow_add]
      have he : 2^(d*m) * 2^d - 1 =
          (2^d * strideMask d m + 1) * (2^d - 1) := by
        apply Nat.sub_eq_of_eq_add
        conv_lhs => rw [← ih]
        rw [Nat.add_mul,one_mul,Nat.add_mul,one_mul]
        rw [Nat.mul_assoc,Nat.add_assoc _ (2^d - 1) 1, Nat.sub_add_cancel base.le]
        ring
      unfold strideMask at *
      rw [Nat.mul_succ,pow_add, Nat.div_eq_of_eq_mul_left (by omega) he, ← he,
        Nat.sub_add_cancel (by positivity : 0 < 2^(d*m)*2^d)]
  apply Nat.eq_of_mul_eq_mul_right (by omega : 0 < 2^d-1)
  apply Nat.add_right_cancel (m := 1)
  rw [eq,Nat.mul_succ,pow_add, ← eq n]
  rw [Nat.add_mul,one_mul,Nat.add_mul,one_mul,Nat.mul_assoc,
    Nat.add_assoc _ (2^d - 1) 1,Nat.sub_add_cancel base.le]
  ring

theorem stride_bit (d n i : Nat) (hd : 0 < d) :
    (strideMask d n).testBit i = true ↔ d ∣ i ∧ i < d*n := by
  induction n generalizing i with
  | zero => simp [strideMask]
  | succ n ih =>
    rw [stride_step d n hd,Nat.testBit_two_pow_mul_add _ (Nat.one_lt_two_pow hd.ne'),
      Nat.mul_succ]
    by_cases hi : i < d
    · rw [if_pos hi]
      by_cases z : i = 0
      · subst i
        simp [hd]
      have non : ¬d ∣ i := fun dvd => hi.not_ge (Nat.le_of_dvd (by omega) dvd)
      have bit := Nat.testBit_lt_two_pow (Nat.one_lt_two_pow z)
      simp [bit,non]
    · rw [if_neg hi,ih]
      have eq : d ∣ i ↔ d ∣ i-d := by
        have h := Nat.dvd_add_right (c := i-d) (Nat.dvd_refl d)
        rwa [Nat.add_sub_of_le (by omega : d ≤ i)] at h
      rw [eq]
      omega

def crossMask (N d : Nat) := strideMask d (N / d + 1) <<< (d*d)

theorem cross_bit (N d i : Nat) (hd : 0 < d) (hi : i ≤ N) :
    (crossMask N d).testBit i = true ↔ d*d ≤ i ∧ d ∣ i := by
  have fit : N < d*(N/d+1) := by
    rw [Nat.mul_succ]
    have := Nat.mod_add_div N d
    have := Nat.mod_lt N hd
    omega
  rw [crossMask,Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq,
    stride_bit d _ _ hd]
  by_cases small : d*d ≤ i
  · have h := Nat.dvd_add_right (c := i-d*d) (Nat.dvd_mul_right d d)
    rw [Nat.add_sub_of_le small] at h
    rw [h]
    omega
  · exact ⟨fun h => (small h.1).elim,fun h => (small h.1).elim⟩

def sieveMask (N : Nat) : Nat → Nat
  | 0 => 3
  | k+1 => sieveMask N k ||| crossMask N (k+2)

private theorem sieve_bit (N k i : Nat) (hi : i ≤ N) :
    (sieveMask N k).testBit i = true ↔
    i < 2 ∨ ∃ d : Nat, 2 ≤ d ∧ d ≤ k+1 ∧ d*d ≤ i ∧ d ∣ i := by
  induction k with
  | zero =>
    rw [sieveMask,show 3 = (2^2-1 : Nat) by decide,Nat.testBit_two_pow_sub_one,
      decide_eq_true_eq]
    exact ⟨Or.inl,fun h => h.resolve_right (by rintro ⟨d,h,h',_⟩; omega)⟩
  | succ k ih =>
    rw [sieveMask,Nat.testBit_or,Bool.or_eq_true,ih,cross_bit _ _ _ (by omega) hi]
    constructor
    · rintro ((sm|⟨d,lo,up,h⟩)|h)
      · exact Or.inl sm
      · exact Or.inr ⟨d,lo,by omega,h⟩
      · exact Or.inr ⟨k+2,by omega,by omega,h⟩
    · rintro (sm|⟨d,lo,up,h⟩)
      · exact Or.inl (Or.inl sm)
      by_cases eq : d = k+2
      · subst d
        exact Or.inr h
      exact Or.inl (Or.inr ⟨d,lo,by omega,h⟩)

def primeMask (N : Nat) :=
  (2^(N+1)-1) ^^^ (sieveMask N N.sqrt % 2^(N+1))

theorem primeMask_bit (N i : Nat) :
    (primeMask N).testBit i = true ↔ i.Prime ∧ i ≤ N := by
  rw [primeMask,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,Nat.testBit_mod_two_pow]
  by_cases h : i ≤ N
  · have hi : i < N+1 := by omega
    simp only [hi,decide_true,Bool.true_and,Bool.true_xor, Bool.not_eq_true',
      h,and_true]
    rw [← Bool.not_eq_true, sieve_bit N _ i h,Nat.prime_def_le_sqrt]
    constructor
    · intro ok
      refine ⟨by omega, ?_⟩
      intro d lo up dvd
      have le := Nat.sqrt_le_sqrt h
      exact ok (Or.inr ⟨d,lo,by omega,Nat.le_sqrt.mp up,dvd⟩)
    · rintro ⟨lo,ok⟩ (low|⟨d,lo',_,fit,dvd⟩)
      · omega
      · exact ok d lo' (Nat.le_sqrt.mpr fit) dvd
  · simp [show ¬i < N+1 by omega,h]

end Erdos708.IntegralBound.CapShift

/-! ## Scalar Pop -/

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

/-! ## Scalar Omega Quot -/

/-! A quotient-grouped evaluation of Ω(n!). Small primes use Legendre's
sum with early stopping. Primes above a cutoff K with n < (K+1)^2
occur only to the first power in any given integer up to n. Their total
contribution is counted by quotient index t and the difference π(n/t)−π(K). -/
namespace Erdos708.IntegralBound.CapShift
open Finset

/-- The cutoff has bounded depth on small inputs. -/
def omegaCut (n : Nat) : Nat :=
  if Nat.blt n 256 then min n 15
  else if Nat.blt n 1024 then 31
  else if Nat.blt n 4096 then 63
  else if Nat.blt n 16384 then 127
  else if Nat.blt n 65536 then 255
  else if Nat.blt n 262144 then 511
  else if Nat.blt n 1048576 then 1023
  else if Nat.blt n 4194304 then 2047
  else n

noncomputable def omegaScan (f : Nat → Nat) :=
  Nat.rec (motive := fun _ => Nat) 0 (fun j s => s + f (j+1))

noncomputable def omegaPay (p : Nat) :=
  Nat.rec (motive := fun _ => Nat → Nat) (fun _ => 0)
    (fun _ g n => let t := n / p; if t == 0 then 0 else t + g t)

/-- Arithmetic evaluation requires counts only at arguments up to n. -/
noncomputable def omegaByPi (pi : Nat → Nat) (n : Nat) : Nat :=
  let K := omegaCut n
  omegaScan (fun i => pi (n/i) - pi K) (n/(K+1)) +
  omegaScan (fun p =>
    if pi p == pi (p-1) then 0 else omegaPay p n n) K

private theorem scan_eq (f : Nat → Nat) (k : Nat) :
    omegaScan f k = ∑ i ∈ Ioc 0 k, f i := by
  induction k with
  | zero => simp [omegaScan]
  | succ k ih =>
    change omegaScan f k + f (k+1) = _
    have h : Ioc 0 (k+1) = insert (k+1) (Ioc 0 k) := by
      ext x
      simp only [mem_insert, mem_Ioc]
      omega
    rw [ih,h,sum_insert (by simp),add_comm]

private theorem pay_sum (p h n : Nat) :
    omegaPay p h n = ∑ j ∈ range h, n / p^(j+1) := by
  induction h generalizing n with
  | zero => simp [omegaPay]
  | succ h ih =>
    change (if n/p == 0 then 0 else n/p + omegaPay p h (n/p)) = _
    have aux (j : Nat) : n / p^(j+1+1) = n/p / p^(j+1) := by
      rw [pow_succ' p (j+1), Nat.div_div_eq_div_mul]
    rw [sum_range_succ', ih, add_comm (∑ _ ∈ _, _)]
    simp only [zero_add,pow_one, aux]
    split
    · next eq =>
      have hz : n/p = 0 := beq_iff_eq.mp eq
      simp [hz]
    · rfl

private theorem cut_ok (n : Nat) : omegaCut n ≤ n ∧ n < (omegaCut n + 1)^2 := by
  unfold omegaCut
  simp only [Nat.blt_eq]
  rw [min_def]
  split_ifs <;> constructor <;> first | omega | nlinarith

private theorem prime_eq_pay (n p : Nat) (hp : Nat.Prime p) :
    omegaPay p n n = n.factorial.factorization p := by
  rw [pay_sum, Nat.factorization_factorial hp (Nat.lt_succ_of_le (Nat.log_le_self p n)),
    sum_Ico_eq_sum_range, Nat.succ_sub_one]
  exact sum_congr rfl (fun i _ => by rw [add_comm 1 i])

private theorem small_eq (pi : Nat → Nat) (n k : Nat) (hk : k ≤ n)
    (hp : ∀ x ≤ n, pi x = (scalarPrimes x).card) :
    omegaScan (fun p => if pi p == pi (p-1) then 0 else omegaPay p n n) k =
      ∑ p ∈ scalarPrimes k, n.factorial.factorization p := by
  have hf : ((Ioc 0 k).filter Nat.Prime) = scalarPrimes k := by
    ext p
    simp only [mem_filter,mem_Ioc,scalarPrimes_mem]
    exact ⟨fun h => ⟨h.2,h.1.2⟩, fun h => ⟨⟨h.1.pos,h.2⟩,h.1⟩⟩
  rw [scan_eq,← hf,sum_filter]
  apply sum_congr rfl
  intro p h
  obtain ⟨h0,hle⟩ := mem_Ioc.mp h
  rw [hp p (by omega),hp (p-1) (by omega)]
  by_cases prime : Nat.Prime p
  · have inc : scalarPrimes p = insert p (scalarPrimes (p-1)) := by
      ext q
      simp only [mem_insert,scalarPrimes_mem]
      by_cases e : q = p
      · subst q; simp [prime]
      · simp only [e,false_or]
        exact and_congr_right fun _ => by omega
    have miss : p ∉ scalarPrimes (p-1) := by
      simp only [scalarPrimes_mem]; omega
    simp [prime,inc,card_insert_of_notMem miss,prime_eq_pay n p prime]
  · have inc : scalarPrimes p = scalarPrimes (p-1) := by
      ext q
      simp only [scalarPrimes_mem]
      exact and_congr_right fun h => by
        have : q ≠ p := fun e => prime (e ▸ h)
        omega
    simp [prime,inc]

private theorem big_prime (n k p : Nat) (hn : n < (k+1)^2) (pp : Nat.Prime p)
    (lo : k < p) (hi : p ≤ n) :
    n.factorial.factorization p = ∑ t ∈ Ioc 0 (n/(k+1)), if p ≤ n/t then 1 else 0 := by
  have np : n < p^2 := lt_of_lt_of_le hn (Nat.pow_le_pow_left lo 2)
  have hl := (Nat.log_lt_iff_lt_pow pp.one_lt (pp.pos.trans_le hi).ne').mpr np
  rw [Nat.factorization_factorial pp hl, sum_Ico_eq_sum_range, sum_boole]
  have hf : ((Ioc 0 (n/(k+1))).filter fun t => p ≤ n/t) = Ioc 0 (n/p) := by
    ext t
    simp only [mem_filter,mem_Ioc]
    by_cases ht : 0 < t
    · rw [Nat.le_div_iff_mul_le ht, Nat.mul_comm p, ←Nat.le_div_iff_mul_le pp.pos]
      have : n/p ≤ n/(k+1) := Nat.div_le_div_left lo (Nat.succ_pos k) (a := n)
      omega
    · simp [ht]
  rw [hf]
  norm_num

private theorem big_eq (pi : Nat → Nat) (n k : Nat) (hk : k ≤ n) (hn : n < (k+1)^2)
    (hp : ∀ x ≤ n, pi x = (scalarPrimes x).card) :
    omegaScan (fun i => pi (n/i) - pi k) (n/(k+1)) =
      ∑ p ∈ scalarPrimes n \ scalarPrimes k, n.factorial.factorization p := by
  rw [scan_eq]
  symm
  calc
    _ = ∑ p ∈ scalarPrimes n \ scalarPrimes k,
        ∑ t ∈ Ioc 0 (n/(k+1)), if p ≤ n/t then 1 else 0 := by
      apply sum_congr rfl
      intro p h
      simp only [mem_sdiff, scalarPrimes_mem] at h
      exact big_prime n k p hn h.1.1 (lt_of_not_ge fun he => h.2 ⟨h.1.1,he⟩) h.1.2
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro t h
      obtain ⟨ht,hb⟩ := mem_Ioc.mp h
      have hkt : k+1 ≤ n/t := by
        rw [Nat.le_div_iff_mul_le ht, Nat.mul_comm]
        exact (Nat.le_div_iff_mul_le (Nat.succ_pos k)).mp hb
      have htn := Nat.div_le_self n t
      have hf : ((scalarPrimes n \ scalarPrimes k).filter (fun p => p ≤ n/t)) =
          scalarPrimes (n/t) \ scalarPrimes k := by
        ext p
        simp only [mem_filter,mem_sdiff,scalarPrimes_mem]
        exact ⟨fun h => ⟨⟨h.1.1.1,h.2⟩,h.1.2⟩, fun h =>
          ⟨⟨⟨h.1.1,h.1.2.trans htn⟩,h.2⟩,h.1.2⟩⟩
      rw [sum_boole,hf,card_sdiff_of_subset (scalarPrimes_mono (Nat.le_of_succ_le hkt)),
         hp (n/t) htn,hp k hk,Nat.cast_id]

theorem omegaByPi_eq (pi : Nat → Nat) (n : Nat)
    (hp : ∀ x ≤ n, pi x = (scalarPrimes x).card) :
    omegaByPi pi n = scalarOmega n := by
  obtain ⟨hk,hn⟩ := cut_ok n
  unfold omegaByPi
  rw [scalarOmega_factorial,←sum_sdiff (scalarPrimes_mono hk)]
  exact congrArg₂ Nat.add (big_eq pi n _ hk hn hp) (small_eq pi n _ hk hp)

end Erdos708.IntegralBound.CapShift

/-! ## Scalar Blocks Check -/

/-! Executable block verification using a single sieve shared among
all the prime counts, including those in the quotient decomposition of Ω. -/
namespace Erdos708.IntegralBound.CapShift
open Finset

noncomputable def bitPi (M n : Nat) : Nat :=
  pop (n.log2+1) (primeMask M % 2^(n+1))

theorem bitPi_eq (M n : Nat) (hn : n ≤ M) : bitPi M n = (scalarPrimes n).card := by
  rw [bitPi,pop_eq]
  apply congrArg Finset.card
  ext i
  have hlo : n < 2^(n.log2+1) := Nat.lt_log2_self
  rw [mem_filter,mem_range,Nat.testBit_mod_two_pow,Bool.and_eq_true,decide_eq_true_eq,
    primeMask_bit, scalarPrimes_mem]
  constructor
  · rintro ⟨_,_,hp,_⟩
    exact ⟨hp,by omega⟩
  · rintro ⟨hp,hi⟩
    exact ⟨by omega,by omega,hp,by omega⟩

noncomputable def okLine (pi : Nat → Nat) (L U k : Nat) : Bool :=
  let b := pi (L/3)+2
  Nat.blt (pi U) b || (Nat.ble 1 k &&
    Nat.ble (omegaByPi pi U + ((k+2)*b + (2^(k+1)-1)*(pi U-b)) +
      (2^k-1)*(pi (U/2)-b)) ((k+2)*L))

theorem okLine_sound (M L U k : Nat) (lm : L ≤ M) (um : U ≤ M)
    (h : okLine (bitPi M) L U k = true) : scalarBlock L U k := by
  simp only [okLine,Bool.or_eq_true,Bool.and_eq_true,Nat.ble_eq,Nat.blt_eq] at h
  rw [omegaByPi_eq _ U (fun x hx => bitPi_eq M x (hx.trans um)), bitPi_eq M U um,
    bitPi_eq M _ ((Nat.div_le_self L 3).trans lm),
    bitPi_eq M _ ((Nat.div_le_self U 2).trans um)] at h
  exact h

/-- Each pair stores the last length and a supporting-line index.
The first length is obtained from the preceding endpoint. -/
noncomputable def checkBlocks (pi : Nat → Nat) (M : Nat) : Nat → List (Nat × Nat) → Bool
  | L, [] => Nat.blt M L
  | L, (U,k)::bs =>
    Nat.ble L U && Nat.ble U M && okLine pi L U k && checkBlocks pi M (U+1) bs

theorem checkBlocks_sound (M L N : Nat) (bs : List (Nat × Nat)) (lo : L ≤ N) (hi : N ≤ M)
    (check : checkBlocks (bitPi M) M L bs = true)
    (avail : (scalarPrimes (N/3)).card + 2 ≤ (scalarPrimes N).card) :
    ∃ k : Nat, 1 ≤ k ∧ scalarLine N ((scalarPrimes (N/3)).card+2) k := by
  induction bs generalizing L with
  | nil =>
    simp only [checkBlocks,Nat.blt_eq] at check
    omega
  | cons row bs ih =>
    obtain ⟨U,k⟩ := row
    simp only [checkBlocks,Bool.and_eq_true,Nat.ble_eq] at check
    obtain ⟨⟨⟨lu,um⟩,ok⟩,rest⟩ := check
    by_cases inBlock : N ≤ U
    · exact ⟨k,scalarBlock_sound (okLine_sound M L U k (lu.trans um) um ok) lo inBlock avail⟩
    · exact ih (U+1) (by omega) rest

end Erdos708.IntegralBound.CapShift

/-! ## Scalar Below -/

/-! A finite certificate generated by ScalarLargeBlocks.py.
Only the endpoint/index pairs are data. The kernel verifies their
inequalities, coverage, and all sieve computations. -/
namespace Erdos708.IntegralBound.CapShift
set_option maxRecDepth 4096

private def blocks : List (Nat × Nat) :=
  [
    (10,1), (12,2), (14,2), (16,2), (18,2), (19,1), (21,2), (23,2),
    (26,2), (29,2), (31,2), (33,2), (36,2), (39,2), (42,2), (45,2),
    (47,2), (50,2), (54,2), (58,2), (62,2), (66,2), (70,2), (73,2),
    (78,2), (81,2), (83,2), (85,2), (88,2), (93,2), (98,2), (102,2),
    (106,2), (108,2), (110,2), (112,2), (115,2), (119,2), (124,2), (129,2),
    (135,2), (139,2), (144,2), (150,2), (156,2), (161,2), (166,2), (172,2),
    (177,2), (182,2), (190,2), (196,2), (199,2), (203,2), (209,2), (215,2),
    (223,2), (230,2), (238,2), (245,2), (253,2), (261,2), (268,2), (275,2),
    (280,2), (285,2), (291,2), (299,2), (306,2), (313,2), (322,2), (333,2),
    (345,2), (357,2), (367,2), (377,2), (385,2), (395,2), (404,2), (415,2),
    (426,2), (438,2), (448,2), (458,2), (466,2), (477,2), (487,2), (497,2),
    (508,2), (520,2), (533,2), (546,2), (561,2), (574,2), (587,2), (600,2),
    (615,2), (629,2), (642,2), (655,2), (666,2), (676,2), (688,2), (702,2),
    (718,2), (734,2), (750,2), (764,2), (778,2), (795,2), (812,2), (829,2),
    (847,2), (864,2), (882,2), (903,3), (921,2), (940,3), (965,3), (987,3),
    (1008,3), (1025,2), (1043,3), (1061,3), (1086,3), (1108,3), (1128,3), (1152,3),
    (1182,3), (1212,3), (1237,3), (1271,3), (1300,3), (1326,3), (1361,3), (1403,3),
    (1450,3), (1488,3), (1530,3), (1576,3), (1619,3), (1658,3), (1700,3), (1745,3),
    (1791,3), (1846,3), (1905,3), (1973,3), (2040,3), (2111,3), (2185,3), (2265,3),
    (2346,3), (2426,3), (2517,3), (2616,3), (2712,3), (2810,3), (2914,3), (3023,3),
    (3141,3), (3270,3), (3406,3), (3554,3), (3701,3), (3862,3), (4024,3), (4208,3),
    (4390,3), (4590,3), (4798,3), (5020,3), (5272,3), (5526,3), (5791,3), (6073,3),
    (6366,3), (6688,3), (7018,3), (7381,3), (7763,3), (8170,3), (8622,3), (9095,3),
    (9588,3), (10102,3), (10659,3), (11263,3), (11916,3), (12601,3), (13326,3), (14099,3),
    (14938,3), (15809,3), (16754,3), (17773,3), (18873,3), (20047,3), (21305,3), (22642,3),
    (24060,3), (25600,3), (27238,3), (29008,3), (30921,3), (32970,3), (35145,3), (37465,3),
    (39978,3), (42671,3), (45564,3), (48683,3), (52046,3), (55660,3), (59517,3), (63666,3),
    (68133,3), (72957,3), (78167,3), (83748,3), (89765,3), (96213,3), (100000,3)]

set_option maxHeartbeats 6000000 in
private theorem checked :
    checkBlocks (bitPi 100000) 100000 9 blocks = true := by decide +kernel

theorem scalarBelow (N : Nat) (lo : 9 ≤ N) (hi : N ≤ 100000) :
    let b := (scalarPrimes (N/3)).card + 2
    b ≤ (scalarPrimes N).card → ∃ k : Nat, 1 ≤ k ∧ scalarLine N b k :=
  checkBlocks_sound 100000 9 N blocks lo hi checked

#print axioms scalarBelow
end Erdos708.IntegralBound.CapShift
