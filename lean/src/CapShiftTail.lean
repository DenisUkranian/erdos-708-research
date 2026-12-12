import CapShiftBelow
import ScalarShort

namespace Erdos708.IntegralBound.CapShift
open Finset

/-- Keep only the first two prime powers. All residual coefficients have
total mass at most one quarter. -/
theorem two_powers (L : Nat) (f : Nat → ℚ) (c : ℚ) (hc : 0 ≤ c)
    (hf : ∀ j, -c ≤ f j) :
    (1/2 : ℚ) * f 0 + (1/4 : ℚ) * f 1 - c/4 ≤
      ∑ j ∈ range (L+2), (1/2 : ℚ)^(j+1) * f j := by
  have bound : ∑ j ∈ range L, (1/2 : ℚ)^(j+2+1) ≤ 1/4 := by
    have id : ∑ j ∈ range L, (1/2 : ℚ)^(j+2+1) = 1/4 - (1/2 : ℚ)^(L+2) := by
      induction L with
      | zero => norm_num
      | succ L ih =>
        rw [sum_range_succ, ih, show L+1+2 = L+2+1 by omega, pow_succ]
        ring
    rw [id]
    exact sub_le_self _ (by positivity)
  have low : -(c/4) ≤ ∑ j ∈ range L, (1/2 : ℚ)^(j+2+1) * f (j+2) := by
    apply le_trans _ (sum_le_sum (s := range L) (fun j _ => mul_le_mul_of_nonneg_left
      (hf (j+2)) (show 0 ≤ (1/2:ℚ)^(j+2+1) by positivity)))
    rw [← sum_mul]
    linarith [mul_le_mul_of_nonneg_right bound hc]
  rw [sum_range_succ', sum_range_succ']
  linarith

def gain (r N : Nat) : ℚ :=
  (if 2 < r ∧ 2 ≤ N then 1/2 else 0) + (if 2 < r ∧ 4 ≤ N then 1/4 else 0) +
    (if 3 < r ∧ 6 ≤ N then 1/4 else 0)

theorem gain_nonneg (r N : Nat) : 0 ≤ gain r N := by
  unfold gain
  split_ifs <;> norm_num

theorem gain_values {r N : Nat} (hr : 5 ≤ r) :
    (2 ≤ N → 1/2 ≤ gain r N) ∧ (6 ≤ N → 1 ≤ gain r N) := by
  constructor <;> intro h <;> unfold gain <;> split_ifs <;> first | omega | norm_num

theorem paid_large_prime (p N s : Nat) (hp : 5 ≤ p) (fit : p ≤ N)
    (g : ∀ s n, 0 < n → gain p n ≤ G (below p) s n) :
    (N < 9 → 1/2 ≤ G (below p) s (N/p)) ∧
    (p ≤ N/3 → N < p*p → 1 ≤ G (below p) s (N/p)) ∧
    (p ≤ N/3 → 1/2 ≤ G (below p) s (N/p)) := by
  have pp : 0 < p := by omega
  have div : 1 ≤ N/p := (Nat.le_div_iff_mul_le pp).mpr (by simpa using fit)
  have div3 (h : p ≤ N/3) : 3 ≤ N/p := (Nat.le_div_iff_mul_le pp).mpr (by omega)
  have sm := short_G s (N/p) p (below p) (below_nd p) (fun q => mem_below q p) hp
  have h := g s _ div
  refine ⟨?_,?_,?_⟩
  · intro low
    have lt : N/p < 2 := (Nat.div_lt_iff_lt_mul pp).mpr (by omega)
    have eq : N/p = 1 := by omega
    simpa only [if_pos eq] using sm (by omega) (.inl eq)
  · intro h3 h2
    have := div3 h3
    by_cases ht : 6 ≤ N/p
    · exact ((gain_values hp).2 ht).trans h
    · have lt := (Nat.div_lt_iff_lt_mul pp).mpr h2
      simpa only [if_neg (show N/p ≠ 1 by omega)] using sm lt (by omega)
  · intro h3
    exact ((gain_values hp).1 (by have := div3 h3; omega)).trans h

end Erdos708.IntegralBound.CapShift
