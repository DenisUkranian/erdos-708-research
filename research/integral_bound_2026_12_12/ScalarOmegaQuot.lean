import ScalarLargeBlocks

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
