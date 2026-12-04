import Std
import Lean

namespace DensityPrefix

def pos (x : Rat) : Rat := max x 0

theorem squared_increment (x d : Rat) (hx : 0 ≤ x) (hx' : x ≤ 1) :
    x*x - d*x ≤ pos (x-d) := by
  unfold pos
  by_cases h : 0 ≤ x-d
  · have h₀ := Rat.mul_nonneg (show 0 ≤ 1-x by grind) h
    grind
  · have h₀ := Rat.mul_nonneg hx (show 0 ≤ d-x by grind)
    grind

theorem upper_charge (w f : Rat) (hw : 0 ≤ w) (hw' : w ≤ 1) :
    f*w + pos (w+f-1) ≤ w*(1-w)+2*pos (w+f-1) := by
  unfold pos
  by_cases h : 0 ≤ w+f-1
  · have h₀ := Rat.mul_nonneg (show 0 ≤ 1-w by grind) h
    grind
  · have h₀ := Rat.mul_nonneg hw (show 0 ≤ 1-w-f by grind)
    grind

theorem cubic_minorant (x t : Rat) (hx : 0 ≤ x) (ht : 0 ≤ t) (ht' : t ≤ 2) :
    (x-1)*(2*t*x - (t*x)*(t*x)) ≤ pos (x-1) := by
  unfold pos
  by_cases h : 1 ≤ x
  · have hs : 0 ≤ (1-t*x)*(1-t*x) := by
      by_cases hn : 0 ≤ 1-t*x
      · exact Rat.mul_nonneg hn hn
      · have hp := Rat.mul_nonneg (show 0 ≤ -(1-t*x) by grind) (show 0 ≤ -(1-t*x) by grind)
        grind
    have h₀ := Rat.mul_nonneg (show 0 ≤ x-1 by grind) hs
    grind
  · have h₁ := Rat.mul_nonneg ht (show 0 ≤ 1-x by grind)
    have h₂ := Rat.mul_nonneg ht hx
    have h₃ := Rat.mul_nonneg h₂ (show 0 ≤ 2-t*x by grind)
    have h₀ := Rat.mul_nonneg (show 0 ≤ 1-x by grind) h₃
    grind

theorem shifted_square (a e : Rat) (ha : 0 ≤ a) (he : 0 ≤ e) :
    a*a - 2*a*e ≤ pos (a-e) * pos (a-e) := by
  unfold pos
  by_cases h : 0 ≤ a-e
  · have eqv : max (a-e) 0 = a-e := by grind
    rw [eqv]
    have h₁ := Rat.mul_nonneg he he
    grind
  · have eqv : max (a-e) 0 = 0 := by grind
    rw [eqv]
    have h₁ := Rat.mul_nonneg ha (show 0 ≤ 2*e-a by grind)
    grind

theorem margin_constants :
    (2 : Rat) * ((625/1000)*(1401/1000)/(375/1000) +
      ((625/1000)*(1401/1000) + (583/1000)*(656/1000))/(25/1000)) < 110
    ∧ (2 : Rat) / (608/1000) < 4
    ∧ (114 : Rat) / 1000000000 < 16/32000000 := by cbv

#print axioms shifted_square
#print axioms margin_constants
#print axioms squared_increment
#print axioms upper_charge
#print axioms cubic_minorant

end DensityPrefix
