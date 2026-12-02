import Std
import Lean

namespace Erdos708.ProductBudget

def a : Rat := 16/25
def v : Rat := 2-1/a
def h : Rat := 3*a*v
def g : Rat := (2*a-1)/a^2
def upperMass : Rat := 317/250
def lowerEarly : Rat := 217/500
def split : Rat := 7/10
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
    v = 7/16 ∧ h = 21/25 ∧ g = 175/256 ∧ 0 < h ∧ h ≤ 1 ∧
    h-logUpper > lowerEarly ∧ 0 < lowerEarly ∧ lowerEarly < split ∧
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

theorem pair_coefficient_bound (x y weight : Rat)
    (hx : v ≤ x) (hy : 0 ≤ y) (hyw : y ≤ weight) (hw : a ≤ weight) :
    max (x*y) (1/3) ≤ x*weight/h := by
  have hV : 0 ≤ v := by cbv
  have hH : 0 < h := by cbv
  have hH' : h ≤ 1 := by cbv
  have hX := Rat.le_trans hV hx
  have hA : 0 ≤ a := by cbv
  have hW := Rat.le_trans hA hw
  have hXY := Rat.mul_nonneg hX hy
  have hF := Rat.mul_le_mul_of_nonneg_left hyw hX
  have hav : v*a ≤ x*weight := Rat.le_trans
    (Rat.mul_le_mul_of_nonneg_left hw hV) (Rat.mul_le_mul_of_nonneg_right hx hW)
  apply Rat.le_of_mul_le_mul_right _ hH
  rw [Rat.div_mul_cancel (Rat.ne_of_gt hH)]
  by_cases hs : (1 : Rat)/3 ≤ x*y
  · rw [show max (x*y) (1/3) = x*y by grind]
    apply Rat.le_trans _ hF
    simpa using Rat.mul_le_mul_of_nonneg_left hH' hXY
  · rw [show max (x*y) (1/3) = 1/3 by grind]
    have hEq : (1 : Rat)/3*h = v*a := by cbv
    rwa [hEq]

theorem complete_square_bound (z b : Rat) :
    b*(z/h-1)-c*b^2 ≤ (z-h)^2/(2*h*(1-h)) := by
  have hp : 0 ≤ (2/21 : Rat) := by cbv
  have identity : (z-h)^2/(2*h*(1-h)) - (b*(z/h-1)-c*b^2) =
      (2/21 : Rat)*(b- (25/4)*(z-h))^2 := by
    have hh : h = (21/25 : Rat) := constants.2.1
    have hc : c = (2/21 : Rat) := by cbv <;> rfl
    rw [hh, hc]
    have hd : 2*(21/25 : Rat)*(1-21/25) = 168/625 := by cbv <;> rfl
    rw [hd]
    grind
  have hn : 0 ≤ (b- (25/4)*(z-h))^2 := by
    by_cases hh : 0 ≤ b- (25/4)*(z-h)
    · simpa [Rat.pow_succ] using Rat.mul_nonneg hh hh
    · have hh' : 0 ≤ -(b- (25/4)*(z-h)) := by grind
      have := Rat.mul_nonneg hh' hh'
      grind
  have := Rat.mul_nonneg hp hn
  grind

#print axioms integral_checks
#print axioms pair_coefficient_bound
#print axioms complete_square_bound
end Erdos708.ProductBudget
