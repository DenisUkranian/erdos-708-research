import Lean

namespace Erdos708.GrowingCore

def hinge (x : Rat) : Rat := max x 0

theorem clipped_target (a v r : Rat) (hr : 0 ≤ r) (h : 0 < r → a ≤ v) :
    hinge (v+r-a) = r + hinge (v-a) := by
  by_cases hzero : r = 0
  · subst r
    unfold hinge
    grind
  · have hpos : 0 < r := by grind
    have hv := h hpos
    unfold hinge
    grind

theorem clipped_source (a v r : Rat) (ha : a ≤ 1) (hr : 0 ≤ r) :
    hinge (v+r-(1+a)) ≤ r + hinge (v-2*a) := by
  unfold hinge
  grind

theorem positive_scale (a v : Rat) (ha : 0 ≤ a) :
    hinge (a*v) = a * hinge v := by
  unfold hinge
  by_cases hv : 0 ≤ v
  · have hm := Rat.mul_nonneg ha hv
    grind
  · have hm := Rat.mul_le_mul_of_nonneg_left (show v ≤ 0 by grind) ha
    grind

theorem core_cap_target (t w : Rat) (hw : 0 ≤ w) :
    hinge (t+w-1) = hinge (t-1) + hinge (min t 1+w-1) := by
  unfold hinge
  grind

theorem core_cap_source (t w : Rat) :
    hinge (t+w-2) ≤ hinge (t-1) + hinge (min t 1+w-2) := by
  unfold hinge
  grind

theorem lipschitz_one_side (x y d : Rat) (hd : 0 ≤ d) (hxy : x ≤ y+d) :
    hinge x ≤ hinge y+d := by
  unfold hinge
  grind

#print axioms clipped_target
#print axioms clipped_source
#print axioms positive_scale
#print axioms core_cap_target
#print axioms core_cap_source
#print axioms lipschitz_one_side

end Erdos708.GrowingCore
