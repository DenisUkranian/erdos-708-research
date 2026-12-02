import Std
import Lean

namespace Erdos708.UniformSix

/-- Six times the first count minorant. -/
def c₁ (n : Int) : Int := n*(5-n)

/-- Twelve times the second count minorant. -/
def c₂ (n : Int) : Int := n*(n-1)*(5-n)

theorem countCaps (n : Int) (hn : 0 ≤ n) :
    c₁ n ≤ (if n ≥ 1 then 6 else 0) ∧
    c₂ n ≤ (if n ≥ 2 then 12 else 0) := by
  by_cases h : n ≥ 5
  · have hp₁ := Int.mul_nonpos_of_nonneg_of_nonpos hn (show 5-n ≤ 0 by omega)
    have hp₂ := Int.mul_nonpos_of_nonneg_of_nonpos
      (Int.mul_nonneg hn (show 0 ≤ n-1 by omega)) (show 5-n ≤ 0 by omega)
    unfold c₁ c₂
    split <;> split <;> omega
  · have hcases : n=0 ∨ n=1 ∨ n=2 ∨ n=3 ∨ n=4 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl <;> decide

/-- Twenty-four times the rank-seven threshold-two minorant. -/
def c₇ (n : Int) : Int := n*(n-1)*(6-n)

theorem countCapSeven (n : Int) (hn : 0 ≤ n) :
    c₇ n ≤ (if n ≥ 2 then 24 else 0) := by
  by_cases h : n ≥ 6
  · have hp := Int.mul_nonpos_of_nonneg_of_nonpos
      (Int.mul_nonneg hn (show 0 ≤ n-1 by omega)) (show 6-n ≤ 0 by omega)
    unfold c₇
    split <;> omega
  · have hcases : n=0 ∨ n=1 ∨ n=2 ∨ n=3 ∨ n=4 ∨ n=5 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem lowerBandSeven (w : Rat) (hlo : 1 ≤ 3*w) (hhi : 2*w ≤ 1) :
    5*w-2 ≤ 3*w-1 ∧
    6*w-2 ≤ 31*(3*w-1)/12 := by
  grind

/-- The root-score lower bounds on ranks four, five and six pay the
ordinary source hinge in the common low-price band. -/
theorem upperBand (w : Rat) (_hlo : 1 ≤ 2*w) (hhi : 100*w ≤ 59) :
    4*w-2 ≤ 2*(2*w-1) ∧
    5*w-2 ≤ (3*w)/2 + (13*(2*w-1))/6 ∧
    6*w-2 ≤ (25*w-5)/6 := by
  constructor
  · grind
  constructor
  · have hlo := _hlo
    grind
  · grind

theorem lowerBand (w : Rat) (hlo : 1 ≤ 3*w) (hhi : 2*w ≤ 1) :
    4*w-2 ≤ 0 ∧
    5*w-2 ≤ (3*(3*w-1))/2 ∧
    6*w-2 ≤ (5*(3*w-1))/2 := by
  grind

theorem narrowBand (a b : Rat) (hb : 2*b ≤ 1) (hab : 12*b+1 ≤ 15*a) :
    4*b-2 ≤ 0 ∧
    5*b-2 ≤ 3*(3*a-1)/2 ∧
    6*b-2 ≤ 5*(3*a-1)/2 := by
  grind

#print axioms countCapSeven
#print axioms lowerBandSeven
#print axioms narrowBand
#print axioms countCaps
#print axioms upperBand
#print axioms lowerBand

end Erdos708.UniformSix
