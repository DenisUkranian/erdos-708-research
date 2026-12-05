import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

namespace Erdos708.HallMargin

theorem correction_le (x : ℝ) : x^2 - 6 * (x - 1/6)^2 ≤ 1/30 := by
  nlinarith [sq_nonneg (x - 1/5)]

theorem log_six_lt : Real.log 6 < 9/5 := by
  apply (Real.log_lt_iff_lt_exp (by norm_num)).mpr
  apply lt_of_lt_of_le _ (Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 9/5) 7)
  norm_num [Finset.sum_range_succ, Nat.factorial]

theorem hall_margin (x : ℝ) :
    (1 + Real.log 6)/3 + (x^2 - 6 * (x - 1/6)^2) < 49/50 := by
  linarith [correction_le x, log_six_lt]

#print axioms hall_margin
end Erdos708.HallMargin
