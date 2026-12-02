import Std
import Lean

namespace Erdos708.FullVerticalBand

def redPoly (x : Rat) : Rat :=
  (33/100)^3*(12/100)*(x-21/100)^2*(x-34/100)^2 -
  (21/100)^2*(34/100)^2*(x-12/100)*(x-33/100)^3

/-- Exact polynomial comparison of rough banks and semiprime demand. -/
theorem red_transition (t : Rat) (h₀ : 0 ≤ t) (h₁ : t ≤ 1) :
    (91402299/1250000000000000 : Rat) ≤ redPoly (45/100+t/100) := by
  have hs : 0 ≤ t*t := Rat.mul_nonneg h₀ h₀
  have h2 := Rat.mul_le_mul_of_nonneg_right h₁ h₀
  have h3 := Rat.mul_le_mul_of_nonneg_right h₁ hs
  have h4 := Rat.mul_le_mul_of_nonneg_right h2 hs
  have hex : redPoly (45/100+t/100) =
      24057/244140625000 - (1399923/78125000000000)*t -
      (17474697/2500000000000000)*(t*t) -
      (1247211/2500000000000000)*(t*(t*t)) -
      (9819/1250000000000000)*((t*t)*(t*t)) := by
    unfold redPoly
    grind
  grind

def exp5 (x : Rat) : Rat := 1+x+x^2/2+x^3/6+x^4/24+x^5/120

theorem rate_constants :
    exp5 (241/500) > 55/34 ∧ exp5 (11/50) > 21/17 ∧
    exp5 (37/50) > 25/12 ∧ exp5 (51/50) > 11/4 ∧
    (1/33 : Rat)-(1/33)^2/2+(1/33)^3/3 < 3/100 ∧
    (2 : Rat)*((5/17)+(5/17)^3/3)>3/5 ∧
    (4950/4641 : Rat)-1-((4950/4641)-1)^2/2 > 23/400 ∧
    (97/100 : Rat)^2/(1+9/10)>241/500 ∧
    (97/100 : Rat)^2/(1+51/50) > 11/50 + (241/500-11/50)*(37/50)/(9/10) ∧
    (8/15 : Rat)*2*((7/15)+(7/15)^3/3)>1/2 ∧
    (1/2 : Rat)/(3/25)-2*(3/100)/(11/100)>1/(45/100) ∧
    (2*66/100 : Rat)-33/100 < 1 := by cbv

theorem overlap_budget (smooth rough overlap : Nat) (hs : overlap ≤ smooth+2*rough) :
    (smooth+2*rough-overlap)+(smooth+overlap)=2*(smooth+rough) := by omega

#print axioms red_transition
#print axioms rate_constants
#print axioms overlap_budget
end Erdos708.FullVerticalBand
