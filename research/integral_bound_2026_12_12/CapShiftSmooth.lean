import CapShiftFG

/-! Extend the smooth sum by one prime, stripping one copy of it from
the multiples before iterating the resulting recurrence. -/
namespace Erdos708.IntegralBound.CapShift
open Finset
open scoped Classical

theorem prob_new_prime (p : Nat) (ps : List Nat) (pp : Nat.Prime p) (miss : p ∉ ps) :
    prob (p::ps) p = 1/2 := by
  have h : prob ps p = 1 := by
    induction ps with
    | nil => simp [prob]
    | cons q qs ih =>
      have neq : p ≠ q := fun h => miss (by simp [h])
      have tail := ih (fun h => miss (List.mem_cons_of_mem q h))
      change (1/2 : ℚ) ^ p.factorization q * prob qs p = 1
      simp [pp.factorization, neq, tail]
  change (1/2 : ℚ) ^ p.factorization p * prob ps p = 1/2
  rw [pp.factorization_self, pow_one, h, mul_one]

theorem smooth_step (N p : Nat) (ps : List Nat) (pp : Nat.Prime p) (miss : p ∉ ps) :
    B (p::ps) N = B ps N + (1/2 : ℚ) * B (p::ps) (N/p) := by
  have split : B (p::ps) N = B ps N +
      tally 0 N p (mask (smooth (p::ps)) (prob (p::ps))) := by
    unfold B tally multiples
    rw [zero_add, sum_filter, ← sum_add_distrib]
    apply sum_congr rfl
    intro x _
    by_cases div : p ∣ x
    · have no : ¬smooth ps x := fun h => miss (h p pp div)
      simp only [if_pos div, mask, if_neg no, zero_add]
    · have eq : smooth (p::ps) x ↔ smooth ps x := by
        constructor
        · intro h q pq dq
          rcases List.mem_cons.mp (h q pq dq) with rfl | hq
          · exact (div dq).elim
          · exact hq
        · exact fun h q pq dq => List.mem_cons_of_mem p (h q pq dq)
      have pr : prob (p::ps) x = prob ps x := by
        change (1/2 : ℚ) ^ x.factorization p * prob ps x = prob ps x
        rw [Nat.factorization_eq_zero_of_not_dvd div, pow_zero, one_mul]
      simp only [if_neg div, mask, eq, pr, add_zero]
  rw [split, quotient_source _ _ pp.pos]
  congr 1
  rw [B, mul_sum]
  apply sum_congr rfl
  intro x hx
  have eq : smooth (p::ps) (p*x) ↔ smooth (p::ps) x := by
    constructor
    · exact fun h q pq dq => h q pq (dq.trans (dvd_mul_left _ _))
    · intro h q pq dq
      rcases pq.dvd_mul.mp dq with div | div
      · exact List.mem_cons.mpr (.inl ((Nat.prime_dvd_prime_iff_eq pq pp).mp div))
      · exact h q pq div
  simp only [mask, eq, prob_mul _ p x pp.pos (mem_Ioc.mp hx).1, prob_new_prime p ps pp miss,
    mul_ite, mul_zero]

theorem smooth_extension (N p L : Nat) (ps : List Nat)
    (pp : Nat.Prime p) (miss : p ∉ ps) (hi : N ≤ L) :
    B (p::ps) N = B ps N + ∑ j ∈ range L, (1/2 : ℚ)^(j+1) * B ps (N/(p^(j+1))) := by
  induction L generalizing N with
  | zero =>
    have eq : N = 0 := by omega
    simp [eq, B]
  | succ L ih =>
    have le : N/p ≤ L := by
      by_cases h : N = 0
      · simp [h]
      · have := Nat.div_lt_self (show 0 < N by omega) pp.one_lt
        omega
    rw [smooth_step N p ps pp miss, ih _ le, sum_range_succ', mul_add, mul_sum]
    simp only [Nat.div_div_eq_div_mul, pow_one, zero_add]
    congr 1
    rw [add_comm]
    congr 1
    apply sum_congr rfl
    intro j _
    rw [pow_succ' p (j+1), pow_succ' (1/2 : ℚ) (j+1), mul_assoc]

#print axioms smooth_extension
end Erdos708.IntegralBound.CapShift
