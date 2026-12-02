import Std
import Lean

namespace Erdos708.SharpTriangle

def numerator (w x y z : Rat) : Rat :=
  x*y + x*z + y*z - (1-w)*((x+y)/2+2*z)

def clipped (w s : Rat) : Rat :=
  min w (max (s+w-2) 0)

theorem numerator_lower {a w x y z : Rat}
    (hx : a ≤ x) (hy : a ≤ y) (hz : a ≤ z) (hw : w ≤ 1) :
    (a+w-1)*(2*(x+y+z)-3*a) ≤ numerator w x y z := by
  have pxy := Rat.mul_nonneg (show 0 ≤ x-a by grind) (show 0 ≤ y-a by grind)
  have pxz := Rat.mul_nonneg (show 0 ≤ x-a by grind) (show 0 ≤ z-a by grind)
  have pyz := Rat.mul_nonneg (show 0 ≤ y-a by grind) (show 0 ≤ z-a by grind)
  have p := Rat.mul_nonneg (show 0 ≤ 1-w by grind)
    (show 0 ≤ 2*(x+y+z)-3*a-((x+y)/2+2*z) by grind)
  unfold numerator
  grind

theorem compare_clipped {a w s : Rat} (al : 1 ≤ 2*a) (ar : 3*a ≤ 2)
    (wl : 0 ≤ w) (wr : w ≤ 1) (hs : 3*a ≤ s) :
    (4-3*a)*clipped w s ≤ w*(2*s-3*a) := by
  have ha : 0 ≤ 4-3*a := by grind
  by_cases h : s ≤ 2
  · have prod := Rat.mul_nonneg (show 0 ≤ 1-w by grind) (show 0 ≤ 2-s by grind)
    have n := Rat.mul_nonneg wl (show 0 ≤ s-1 by grind)
    have cb : clipped w s ≤ w*(s-1) := by unfold clipped; grind
    have b₁ := Rat.mul_le_mul_of_nonneg_left cb ha
    have p := Rat.mul_nonneg (show 0 ≤ 2-3*a by grind) (show 0 ≤ 2-s by grind)
    have scalar : (4-3*a)*(s-1) ≤ 2*s-3*a := by grind
    have b₂ := Rat.mul_le_mul_of_nonneg_left scalar wl
    grind
  · have cb : clipped w s ≤ w := by unfold clipped; grind
    have b₁ := Rat.mul_le_mul_of_nonneg_left cb ha
    have b₂ := Rat.mul_le_mul_of_nonneg_left (show 4-3*a ≤ 2*s-3*a by grind) wl
    grind

/-- The two cheap prices are x and y. If z is expensive, this proves that
    three predecessor-pair coefficients with denominator
    h = (2 - 1/a) * (4 - 3*a) cover the full source increment. -/
theorem mixed_triangle {a w x y z : Rat} (al : 1 ≤ 2*a) (ar : 3*a ≤ 2)
    (wl : a ≤ w) (wr : w ≤ 1) (hx : a ≤ x) (hy : a ≤ y) (hz : a ≤ z) :
    (2*a-1)*(4-3*a)*clipped w (x+y+z) ≤ a*numerator w x y z := by
  have az : 0 ≤ a := by grind
  have s : 3*a ≤ x+y+z := by grind
  have cl := compare_clipped al ar (show 0 ≤ w by grind) wr s
  have cl' := Rat.mul_le_mul_of_nonneg_left cl (show 0 ≤ 2*a-1 by grind)
  have nl := numerator_lower hx hy hz wr
  have nl' := Rat.mul_le_mul_of_nonneg_left nl az
  have k := Rat.mul_nonneg (show 0 ≤ 1-a by grind) (show 0 ≤ w-a by grind)
  have lower : (2*a-1)*w ≤ a*(a+w-1) := by grind
  have low' := Rat.mul_le_mul_of_nonneg_right lower (show 0 ≤ 2*(x+y+z)-3*a by grind)
  grind

theorem all_cheap_triangle {a w x y z : Rat} (al : 1 ≤ 2*a) (ar : 3*a ≤ 2)
    (wl : a ≤ w) (wr : w ≤ 1) (hx : a ≤ x) (hy : a ≤ y) (hz : a ≤ z) :
    (2*a-1)*(4-3*a)*clipped w (x+y+z) ≤
      a*(x*y+x*z+y*z-(1-w)*(x+y+z)) := by
  have c₁ := mixed_triangle al ar wl wr hx hy hz
  have c₂ := mixed_triangle al ar wl wr hx hz hy
  have c₃ := mixed_triangle al ar wl wr hy hz hx
  have cc₂ : clipped w (x+z+y) = clipped w (x+y+z) := by congr 1; grind
  have cc₃ : clipped w (y+z+x) = clipped w (x+y+z) := by congr 1; grind
  rw [cc₂] at c₂
  rw [cc₃] at c₃
  unfold numerator at c₁ c₂ c₃
  grind

def a : Rat := 623/1000
def v : Rat := 2-1/a
def h : Rat := v*(4-3*a)
def g : Rat := v/a
def upperMass : Rat := 317/250
def lowerEarly : Rat := 87/200
def split : Rat := 87/100
def logUpper : Rat := 811/2000
def c : Rat := (1/h-1)/2
def scaling : Rat := (1+1/h)/2

def globalCost : Rat :=
  (1-h)^2/(6*h) + scaling*(upperMass^3-1)/3 - (upperMass^2-1)/2

def reserve (s : Rat) : Rat := g*(s^2/2-scaling*s^3/3)

def costRatio (s : Rat) : Rat :=
  (upperMass-h)^2/(2*h) -
    (1-h)*s*(upperMass-h)/(2*h) + (1-h)^2*s^2/(6*h)

theorem constants :
    1 ≤ 2*a ∧ 3*a ≤ 2 ∧ v = 246/623 ∧ h = 262113/311500 ∧
    0 < h ∧ h ≤ 1 ∧ 6*a*v ≥ h ∧ h-logUpper > lowerEarly ∧
    0 < lowerEarly ∧ lowerEarly < split ∧
    scaling*split < 1 ∧ 1 < upperMass := by cbv <;> simp

theorem mertens_band_log_bound :
    1+logUpper+logUpper^2/2+logUpper^3/6+logUpper^4/24+
      logUpper^5/120 > 3/2 := by cbv

theorem cutoff_bound :
    0 < 3-upperMass ∧ (3-upperMass)^2 < 3 := by cbv

theorem integral_checks :
    globalCost < reserve split ∧
    costRatio lowerEarly < reserve lowerEarly/lowerEarly ∧
    costRatio lowerEarly < reserve split/split := by cbv

#print axioms mixed_triangle
#print axioms all_cheap_triangle
#print axioms integral_checks

end Erdos708.SharpTriangle
