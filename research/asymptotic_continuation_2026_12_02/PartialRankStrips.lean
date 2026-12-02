import Lean

namespace Erdos708.PartialRankStrips

def pp (a : Rat) : Rat := max a 0

/-- Removing a basis element changes a hinge by at most its price. -/
theorem deletion_payment (load cutoff price : Rat)
    (h : 0 ≤ price) :
    pp (load - cutoff) - pp (load - cutoff - price) =
      min (pp (load - cutoff)) price := by
  unfold pp
  grind

/-- On a contributing deleted set the telescoped loss is at most the cutoff. -/
theorem deletion_cutoff (load cutoff sumOfMinima : Rat)
    (h : sumOfMinima ≤ load) :
    sumOfMinima - pp (load - cutoff) ≤ cutoff := by
  unfold pp
  grind




/-- The factorial-moment numerator reduces to second and third moments. -/
theorem factorial_moment_split (h : Int) :
    h*(h-1)*(h-1) = h*(h-1) + h*(h-1)*(h-2) := by grind

/-- The conditional minimum is bounded by a convex call on the omitted load. -/
theorem conditional_minimum (w y : Rat) (hw : 0 ≤ w) :
    (1+w) * min w (max 0 (1-y)) ≤ w * max 0 (2-y) := by
  by_cases h₁ : y ≤ 1-w
  · have hA : 0 ≤ 1-y := by grind
    have hB : 0 ≤ 2-y := by grind
    have hC : w ≤ 1-y := by grind
    simp only [Rat.max_def, Rat.min_def, if_pos hA, if_pos hB, if_pos hC]
    have hm := Rat.mul_nonneg hw (show 0 ≤ 1-w-y by grind)
    grind
  · by_cases h₂ : y ≤ 1
    · have hA : 0 ≤ 1-y := by grind
      have hB : 0 ≤ 2-y := by grind
      have hC : ¬ w ≤ 1-y := by grind
      simp only [Rat.max_def, Rat.min_def, if_pos hA, if_pos hB, if_neg hC]
      grind
    · have hA : ¬ 0 ≤ 1-y := by grind
      have hC : min w 0 = 0 := by grind
      rw [show max 0 (1-y) = 0 by simp [Rat.max_def, hA], hC]
      have hm := Rat.mul_nonneg hw (show 0 ≤ max 0 (2-y) by grind)
      grind

theorem fair_call_bound (w : Rat) (hw : 0 ≤ w) : (3+2*w)/8 ≤ 3*(1+w)/8 := by grind

theorem log_base_endpoint : (6 : Rat)/5 = 2*((3 : Rat)/5) := by decide +kernel

theorem decay_logarithm : (1 : Rat)/5 < 2*((3 : Rat)/13) := by decide +kernel

theorem tail_endpoint : 10*((5 : Rat)/8)^5 < 1 := by decide +kernel

theorem one_rank_condition (R : Int) (hR : 4 ≤ R) : 3*2^2 ≤ R*(R-1) := by
  have h := Int.mul_nonneg (show 0 ≤ R-4 by omega) (show 0 ≤ R+3 by omega)
  grind

theorem two_rank_condition (R : Int) (hR : 7 ≤ R) : 4*3^2 ≤ R*(R-1) := by
  have h := Int.mul_nonneg (show 0 ≤ R-7 by omega) (show 0 ≤ R+6 by omega)
  grind

#print axioms deletion_payment
#print axioms deletion_cutoff
#print axioms factorial_moment_split
#print axioms conditional_minimum
#print axioms fair_call_bound
#print axioms log_base_endpoint
#print axioms decay_logarithm
#print axioms tail_endpoint
#print axioms one_rank_condition
#print axioms two_rank_condition

end Erdos708.PartialRankStrips
