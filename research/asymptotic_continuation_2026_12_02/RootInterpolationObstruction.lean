import Std
import Lean

namespace Erdos708.RootInterpolationObstruction

/-- Values (a) and (b) at ranks 2 and 3, and (c) at rank 4,
for a symmetric degree-four polynomial vanishing at ranks 0 and 1. -/
def atSix (a b c : Rat) : Rat :=
  15*a + 20*(b-3*a) + 15*(c-4*(b-3*a)-6*a)

/-- The root's target payment at rank 6 forces a loss at rank 2 if
one enforces nonnegative contributions on all admissible predecessor masks. -/
theorem unavoidableEarlyLoss (a b c : Rat)
    (hb : b ≤ 1/2) (hc : 0 ≤ c) (h6 : atSix a b c ≤ 1/2) :
    a ≤ 41/90 := by
  unfold atSix at h6
  grind

/-- Consequently exact payment at the admissible two-label prefix is
incompatible with the local target and nonnegativity requirements. -/
theorem noExactOneRoot (a b c : Rat) (h2 : 2*a = 1)
    (h3 : 2*b ≤ 1) (h4 : 0 ≤ c) :
    1 < 2*atSix a b c := by
  unfold atSix
  grind

#print axioms unavoidableEarlyLoss
#print axioms noExactOneRoot

end Erdos708.RootInterpolationObstruction
