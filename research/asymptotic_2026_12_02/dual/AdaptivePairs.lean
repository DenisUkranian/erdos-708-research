import Std
import Lean

namespace Erdos708.AdaptivePairs

def a : Rat := 31/50
def h : Rat := (2*a-1)*(4-3*a)/a
def g : Rat := (2*a-1)/a^2
def upperMass : Rat := 317/250
def logUpper : Rat := 811/2000
def lowerEarly : Rat := 211/500
def middle : Rat := 1/2
def split : Rat := 17/20
def scaling : Rat := (1+1/h)/2

def globalCost : Rat :=
  (1-h)^2/(6*h) + scaling*(upperMass^3-1)/3 - (upperMass^2-1)/2

def reserve (s : Rat) : Rat := g*(s^2/2-scaling*s^3/3)

def costRatio (s : Rat) : Rat :=
  (upperMass-h)^2/(2*h) -
    (1-h)*s*(upperMass-h)/(2*h) + (1-h)^2*s^2/(6*h)

def cappedRatio : Rat := (upperMass-h)*(middle+logUpper-h)/h

theorem constants :
    h = 642/775 ∧ g = 600/961 ∧ 0 < h ∧ h ≤ 1 ∧ h ≤ 6*(2*a-1) ∧
    h-logUpper > lowerEarly ∧ 0 < lowerEarly ∧ lowerEarly < middle ∧ middle < split ∧
    scaling*split < 1 ∧ 1 < upperMass := by cbv <;> simp

theorem log_bound :
    1+logUpper+logUpper^2/2+logUpper^3/6+logUpper^4/24+
      logUpper^5/120 > 3/2 := by cbv

theorem cutoff_bound :
    0 < 3-upperMass ∧ (3-upperMass)^2 < 3 := by cbv

theorem integral_checks :
    globalCost < reserve split ∧
    cappedRatio < reserve lowerEarly/lowerEarly ∧
    cappedRatio < reserve middle/middle ∧
    costRatio middle < reserve middle/middle ∧
    costRatio middle < reserve split/split := by cbv

def baseNumerator (w x y z : Rat) : Rat :=
  (x+w-1)*(y+z)+(y+w-1)*z

set_option maxHeartbeats 2000000 in
theorem baseNumerator_lower (x y z : Rat) (hx : a ≤ x) (hy : a ≤ y) (hz : a ≤ z) :
    (2*a-1)*(2*(x+y+z)-3*a) ≤ baseNumerator a x y z := by
  have hxx : 0 ≤ x-a := by grind
  have hyy : 0 ≤ y-a := by grind
  have hzz : 0 ≤ z-a := by grind
  have hh : 0 ≤ 1-a := by cbv
  have hxy := Rat.mul_nonneg hxx hyy
  have hxz := Rat.mul_nonneg hxx hzz
  have hyz := Rat.mul_nonneg hyy hzz
  have hxy' : 0 ≤ 2*(x-a)+(y-a) := by grind
  have hn := Rat.mul_nonneg hh hxy'
  have hid : baseNumerator a x y z - (2*a-1)*(2*(x+y+z)-3*a) =
      (x-a)*(y-a)+(x-a)*(z-a)+(y-a)*(z-a)+(1-a)*(2*(x-a)+(y-a)) := by
    unfold baseNumerator
    grind
  grind

set_option maxHeartbeats 2000000 in
theorem triple_charge (w x y z : Rat) (hw : a ≤ w) (hx : a ≤ x) (hy : a ≤ y)
    (hz : a ≤ z) (hX : x ≤ 1) (hY : y ≤ 1) :
    h * min w (w+x+y+z-2) ≤ baseNumerator w x y z := by
  let s := x+y+z
  let t := y+2*z
  let b := (1-x)*(y+z)+(1-y)*z
  have ha : 0 < a := by cbv
  have H : 0 < h := by cbv
  have hs : 3*a ≤ s := by dsimp [s]; grind
  have hw' : 0 ≤ w-a := by grind
  have hx' : 0 ≤ 1-x := by grind
  have hy' : 0 ≤ 1-y := by grind
  have hz' : 0 ≤ z := by grind
  have hyz' : 0 ≤ y+z := by grind
  have hb : 0 ≤ b := by
    dsimp [b]
    have := Rat.mul_nonneg hx' hyz'
    have := Rat.mul_nonneg hy' hz'
    grind
  have hb' : 0 ≤ b-(2-s)*t := by
    have hyz'' : 0 ≤ y+z-1 := by
      have hv : 1 ≤ 2*a := by cbv
      grind
    have hxz'' : 0 ≤ x+z-1 := by
      have hv : 1 ≤ 2*a := by cbv
      grind
    have := Rat.mul_nonneg hyz'' hyz'
    have := Rat.mul_nonneg hxz'' hz'
    have hid : b-(2-s)*t = (y+z-1)*(y+z)+(x+z-1)*z := by
      dsimp [b,s,t]
      grind
    rw [hid]
    grind
  have hn (v : Rat) : baseNumerator v x y z = v*t-b := by
    dsimp [baseNumerator,b,t]
    grind
  have hlo := baseNumerator_lower x y z hx hy hz
  change (2*a-1)*(2*s-3*a) ≤ baseNumerator a x y z at hlo
  have hfac : 0 ≤ 2*a-1 := by cbv
  have hfac' : 0 ≤ (2*a-1)*(4-5*a) := by cbv
  have hha : h*a = (2*a-1)*(4-3*a) := by cbv
  have hidMin : w+x+y+z-2 = w+s-2 := by dsimp [s]; grind
  rw [hidMin]
  by_cases hS : 2 ≤ s
  · have hS' : min w (w+s-2) = w := by grind
    rw [hS']
    have hgap : 0 ≤ 2*(s-2) := by grind
    have hf := Rat.mul_nonneg hfac hgap
    have haN : h*a ≤ baseNumerator a x y z := by grind
    have hrep : a*baseNumerator w x y z-w*baseNumerator a x y z = (w-a)*b := by
      rw [hn w, hn a]
      grind
    have hh := Rat.mul_nonneg hw' hb
    have hwa : 0 ≤ w := by grind
    have hmult := Rat.mul_le_mul_of_nonneg_left haN hwa
    apply Rat.le_of_mul_le_mul_right _ ha
    grind
  · have hS' : min w (w+s-2) = w+s-2 := by grind
    rw [hS']
    have ha' : 0 < a+s-2 := by
      have hv : 2 < 4*a := by cbv
      grind
    have hs' : 0 ≤ 2-s := by grind
    have hf := Rat.mul_nonneg hfac' hs'
    have hrep' : a*((2*a-1)*(2*s-3*a))-a*(h*(a+s-2)) =
        ((2*a-1)*(4-5*a))*(2-s) := by
      rw [show a*(h*(a+s-2)) = (h*a)*(a+s-2) by grind, hha]
      grind
    have hmult := Rat.mul_le_mul_of_nonneg_left hlo (Rat.le_of_lt ha)
    have hprev : h*(a+s-2) ≤ baseNumerator a x y z := by
      apply Rat.le_of_mul_le_mul_right _ ha
      grind
    have hrep : (a+s-2)*baseNumerator w x y z-(w+s-2)*baseNumerator a x y z =
        (w-a)*(b-(2-s)*t) := by
      rw [hn w, hn a]
      grind
    have hh := Rat.mul_nonneg hw' hb'
    have hwa : 0 ≤ w+s-2 := by grind
    have hmult := Rat.mul_le_mul_of_nonneg_left hprev hwa
    apply Rat.le_of_mul_le_mul_right _ ha'
    grind

#print axioms integral_checks
#print axioms baseNumerator_lower
#print axioms triple_charge
end Erdos708.AdaptivePairs
