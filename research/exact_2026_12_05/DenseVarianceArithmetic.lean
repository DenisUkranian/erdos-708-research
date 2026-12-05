import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-! Integer floor and divisor-sum estimates used in the dense covariance bound. -/
namespace Erdos708.DenseVarianceArithmetic

/-- Write the floor of a product denominator as two successive divisions.
The resulting floor covariance is bounded by the first division's remainder. -/
theorem floor_cross (M d e : ℕ) (he : 0 < e) :
    M * (M / d / e) ≤
      (M / d) * (M / e) + (M % d) * (M / d / e) := by
  let m := M / d
  let k := m / e
  have hk : d * k ≤ M / e := (Nat.le_div_iff_mul_le he).2 <| calc
    (d * k) * e = d * (k * e) := Nat.mul_assoc _ _ _
    _ ≤ d * m := Nat.mul_le_mul_left _ (Nat.div_mul_le_self m e)
    _ ≤ M := Nat.mul_div_le M d
  calc
    M * (M / d / e) = m * (d * k) + (M % d) * k := by
      change M * k = m * (d * k) + (M % d) * k
      conv_lhs => rw [← Nat.div_add_mod M d]
      change (d * m + M % d) * k = _
      ring
    _ ≤ m * (M / e) + (M % d) * k := by gcongr

theorem remainder_cross_lt (M d k : ℕ) (hd : 0 < d) (hk : 0 < k) :
    (M % d) * k < d * k :=
  Nat.mul_lt_mul_of_pos_right (Nat.mod_lt _ hd) hk

/-- On the first at most d indices the summand is at most 2(m-1);
on all the others it is at most m-1. -/
theorem row_sum_lt (m d : ℕ) (hm : 0 < m) :
    (∑ e ∈ Finset.Ioc d m, 2 * d * (m / e)) < m ^ 2 := by
  let S := Finset.Ioc d m
  let A := S.filter (· ≤ 2 * d)
  have sub : A ⊆ Finset.Ioc d (2 * d) := by
    intro e he
    obtain ⟨hS,hsmall⟩ := Finset.mem_filter.mp he
    exact Finset.mem_Ioc.mpr ⟨(Finset.mem_Ioc.mp hS).1,hsmall⟩
  have nA : A.card ≤ d := by
    have h := Finset.card_le_card sub
    rw [Nat.card_Ioc] at h
    omega
  have nAS : A.card ≤ S.card := Finset.card_le_card (Finset.filter_subset _ _)
  have nS : S.card = m - d := Nat.card_Ioc _ _
  have nsum : S.card + A.card ≤ m := by omega
  calc
    (∑ e ∈ Finset.Ioc d m, 2*d*(m/e)) ≤
        ∑ e ∈ S, ((m-1) + if e ≤ 2*d then m-1 else 0) := by
      apply Finset.sum_le_sum
      intro e he
      obtain ⟨hde,hem⟩ := Finset.mem_Ioc.mp he
      have hq : 0 < m/e := Nat.div_pos hem (by omega)
      have hmul := Nat.div_mul_le_self m e
      rw [Nat.mul_comm] at hmul
      by_cases hh : e ≤ 2*d
      · rw [if_pos hh]
        have hs := (Nat.mul_lt_mul_of_pos_right hde hq).trans_le hmul
        rw [Nat.mul_assoc]
        omega
      · rw [if_neg hh, Nat.add_zero]
        have hs := (Nat.mul_lt_mul_of_pos_right (by omega : 2*d < e) hq).trans_le hmul
        omega
    _ = (S.card + A.card) * (m-1) := by
      rw [Finset.sum_add_distrib, ← Finset.sum_filter]
      simp [Finset.sum_const, Nat.add_mul, A]
    _ ≤ m * (m-1) := Nat.mul_le_mul_right _ nsum
    _ < m^2 := by
      rw [pow_two]
      exact Nat.mul_lt_mul_of_pos_left (by omega) hm

#print axioms floor_cross
#print axioms remainder_cross_lt
#print axioms row_sum_lt
end Erdos708.DenseVarianceArithmetic
