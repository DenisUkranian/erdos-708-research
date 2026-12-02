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

/-- The first three logarithm-series terms suffice for the tail exponent. -/
theorem logarithm_partial_sum :
    (183 : Rat)/200 ≤ 2*((3 : Rat)/7 + ((3 : Rat)/7)^3/3 + ((3 : Rat)/7)^5/5) := by
  decide +kernel

/-- The exponential-series lower bound certifies the final Markov estimate. -/
theorem exponential_partial_sum :
    (50 : Rat)/27 < 1 + (5 : Rat)/8 + ((5 : Rat)/8)^2/2 + ((5 : Rat)/8)^3/6 := by
  decide +kernel

theorem adjusted_exponent : (183 : Rat)/200 - (3 : Rat)/8 = 27/50 := by decide +kernel

theorem one_rank_condition (R : Int) (hR : 4 ≤ R) : 3*2^2 ≤ R*(R-1) := by
  have h := Int.mul_nonneg (show 0 ≤ R-4 by omega) (show 0 ≤ R+3 by omega)
  grind

theorem two_rank_condition (R : Int) (hR : 7 ≤ R) : 4*3^2 ≤ R*(R-1) := by
  have h := Int.mul_nonneg (show 0 ≤ R-7 by omega) (show 0 ≤ R+6 by omega)
  grind

#print axioms deletion_payment
#print axioms deletion_cutoff
#print axioms factorial_moment_split
#print axioms logarithm_partial_sum
#print axioms exponential_partial_sum
#print axioms adjusted_exponent
#print axioms one_rank_condition
#print axioms two_rank_condition

end Erdos708.PartialRankStrips
