import Std
import Lean

namespace Erdos708.FourRank

def pos (x : Rat) : Rat := max 0 x

theorem two_covers_one (u v : Rat) (hv : 0 ≤ v) (hu1 : u ≤ 1) :
    u ≤ u+v-u*v := by
  have h := Rat.mul_nonneg hv (show 0 ≤ 1-u by grind)
  grind

theorem quadratic_nonneg_three (u v z : Rat)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hz : 0 ≤ z)
    (hu1 : u ≤ 1) (hv1 : v ≤ 1) (hz1 : z ≤ 1) :
    0 ≤ u+v+z-u*v-u*z-v*z := by
  have huv := Rat.mul_nonneg hu (show 0 ≤ 1-v by grind)
  have hvz := Rat.mul_nonneg hv (show 0 ≤ 1-z by grind)
  have hzu := Rat.mul_nonneg hz (show 0 ≤ 1-u by grind)
  grind

theorem third_predecessor_loss (u v z : Rat) (hz : 0 ≤ z) (hz1 : z ≤ 1) :
    (u+v-u*v)-(u+v+z-u*v-u*z-v*z) ≤ pos (u+v-1) := by
  unfold pos
  by_cases h : 0 ≤ u+v-1
  · have h0 := Rat.mul_nonneg h (show 0 ≤ 1-z by grind)
    grind
  · have h0 := Rat.mul_nonneg hz (show 0 ≤ 1-u-v by grind)
    grind

theorem pair_reserve (a b t : Rat) (ha : a ≤ 1) (hb : b ≤ 1) (ht : t ≤ 1) (ht0 : 0 ≤ t) :
    pos (pos (a+t-1)+pos (b+t-1)-t) ≤ pos (a+b-1) := by
  unfold pos
  grind

theorem rank_three_budget (a b c : Rat) (hc : c ≤ 1) :
    pos (a+b+c-2) ≤ pos (a+b-1)+pos (a+c-1) := by
  unfold pos
  grind

theorem rank_four_budget (a b c e l r : Rat)
    (hl : c-min (1-a) (1-b) ≤ l)
    (hr : e-min (1-a) (1-b) ≤ r) :
    a+b+c+e-2 ≤ l+r := by
  grind

theorem rank_four_compatibility (a b c e : Rat)
    (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hce : c ≤ e)
    (hs : a+b+c+e ≤ 1) :
    2*a+b ≤ 1 ∧ 2*b+c ≤ 1 ∧ 2*b+e ≤ 1 := by
  grind

theorem five_half_obstruction :
    pos ((1/2 : Rat)+(1/2)-1)=0 ∧ pos (5*(1/2 : Rat)-2)=1/2 := by
  decide +kernel

#print axioms quadratic_nonneg_three
#print axioms third_predecessor_loss
#print axioms pair_reserve
#print axioms rank_four_budget
#print axioms rank_four_compatibility
#print axioms five_half_obstruction

end Erdos708.FourRank
