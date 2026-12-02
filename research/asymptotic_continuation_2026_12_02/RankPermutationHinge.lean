import Std
import Lean

namespace Erdos708.RankPermutationHinge

theorem consecutive_pair_nonnegative (n j : Int) :
    0 ≤ (n-j)*(n-j-1) := by
  by_cases before : n ≤ j
  · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  · exact Int.mul_nonneg (by omega) (by omega)

def hinge (x : Rat) : Rat := max 0 x

theorem last_increment_bound (x w : Rat) (positive : 0 ≤ w) (bounded : w ≤ 1) :
    0 ≤ hinge (x+w)-hinge x ∧ hinge (x+w)-hinge x ≤ 1 := by
  unfold hinge
  grind

theorem convex_marginal_superadditive (x h j : Rat) (hh : 0 ≤ h) (hj : 0 ≤ j) :
    hinge (x+h+j)-hinge x ≥ (hinge (x+h)-hinge x)+(hinge (x+j)-hinge x) := by
  unfold hinge
  grind

theorem joint_last_loss (x w h loss0 lossH : Rat) (positive : 0 ≤ w) (bounded : w ≤ 1)
    (first : loss0 ≤ hinge (x+w)-hinge x)
    (second : lossH ≤
      (hinge (x+w+h)-hinge (x+w))-(hinge (x+h)-hinge x)) :
    loss0+lossH ≤ 1 := by
  have bound := (last_increment_bound (x+h) w positive bounded).2
  grind

theorem hinge_source_lower (x g : Rat) (nonneg : 0 ≤ g) (loss : hinge x-g ≤ 1) :
    hinge (x-1) ≤ g := by
  unfold hinge at *
  grind

theorem two_exception_mixed_gap (w h j : Rat)
    (hh : h ≤ 1) (hj : j ≤ 1) (excess : 2 < w+h+j) :
    0 < w+h-1 ∧ 0 < w+j-1 ∧
      hinge (w+h+j-2) = hinge (w+h-1)+hinge (w+j-1)-w := by
  unfold hinge
  grind

theorem two_exception_endpoint_budget (w a b : Rat)
    (hw : 1 ≤ w) (hw' : w ≤ 2) (ha : 2*a ≤ 1) (hb : b ≤ 1) :
    w*a+(b-a)*(2-w) ≤ 1 := by
  have p := Rat.mul_nonneg (show 0 ≤ w-1 by grind)
    (show 0 ≤ 1-2*a by grind)
  have q := Rat.mul_nonneg (show 0 ≤ 2-w by grind)
    (show 0 ≤ 1-b by grind)
  grind

theorem split_even_weight_numerator (n r : Rat) (hn : 0 ≤ n) (hr : n ≤ r) :
    n*(r+n-2) ≤ 2*n*(r-1) := by
  have bound := Rat.mul_nonneg hn (show 0 ≤ r-n by grind)
  grind

theorem split_odd_weight_numerator (n r : Rat) (hn : 1 ≤ n) (hr : n+1 ≤ r) :
    n*(2*r-n-1) ≤ r*(r-1) ∧ n*(2*r-n-1) ≤ 2*n*(r-1) := by
  have first := Rat.mul_nonneg (show 0 ≤ r-n by grind) (show 0 ≤ r-n-1 by grind)
  have second := Rat.mul_nonneg (show 0 ≤ n by grind) (show 0 ≤ n-1 by grind)
  grind

theorem remaining_cap (v n : Rat) (hv : 0 ≤ v) (hn : 3 ≤ n) (bound : v ≤ n-2) :
    v ≤ (n-2)*min 1 v := by
  by_cases h : v ≤ 1
  · have hmin : min 1 v = v := by grind
    rw [hmin]
    have slack := Rat.mul_nonneg hv (show 0 ≤ n-3 by grind)
    grind
  · have hmin : min 1 v = 1 := by grind
    rw [hmin, Rat.mul_one]
    exact bound

theorem wide_rank_two_exception_budget (w a b c : Rat)
    (hw : 0 ≤ w) (hw' : w ≤ 3) (ha : a ≤ 1/39) (hb : b ≤ 1/13) (hc : c ≤ 1/13) :
    w*(a+2*b+2*c) ≤ 1 := by
  have h0 : a+2*b+2*c ≤ 1/3 := by grind
  have h1 := Rat.mul_le_mul_of_nonneg_left h0 hw
  have h2 := Rat.mul_le_mul_of_nonneg_right hw' (show 0 ≤ (1:Rat)/3 by grind)
  grind

theorem second_increment_bounds (x h j : Rat) (hh : 0 ≤ h) (hj : 0 ≤ j) :
    0 ≤ hinge (x+h+j)-hinge (x+h)-hinge (x+j)+hinge x ∧
      hinge (x+h+j)-hinge (x+h)-hinge (x+j)+hinge x ≤ (h+j)/2 := by
  unfold hinge
  grind

theorem second_increment_vanishes (x h j : Rat) (hx : 0 ≤ x)
    (hh : 0 ≤ h) (hj : 0 ≤ j) :
    hinge (x+h+j)-hinge (x+h)-hinge (x+j)+hinge x = 0 := by
  unfold hinge
  grind

theorem second_rank_odd_numerator (n r : Rat) (hn : 2 ≤ n) (hr : n ≤ r) :
    n*(n-1)*(3*r-2*n-2) ≤ 3*n*(r-1)*(r-2) := by
  have p := Rat.mul_nonneg (show 0 ≤ r-n by grind) (show 0 ≤ r-2 by grind)
  have q := Rat.mul_nonneg (show 0 ≤ n-1 by grind) (show 0 ≤ 2*n-4 by grind)
  have t : 0 ≤ 3*(r-1)*(r-2)-(n-1)*(3*r-2*n-2) := by grind
  have n0 : 0 ≤ n := by grind
  have prod := Rat.mul_nonneg n0 t
  grind

theorem second_rank_previous_numerator (n r : Rat) (hn : 2 ≤ n) (hr : n ≤ r) :
    n*(n-1)*(n-2) ≤ n*(r-1)*(r-2) := by
  have p := Rat.mul_nonneg (show 0 ≤ r-n by grind) (show 0 ≤ r+n-3 by grind)
  have t : 0 ≤ (r-1)*(r-2)-(n-1)*(n-2) := by grind
  have n0 : 0 ≤ n := by grind
  have prod := Rat.mul_nonneg n0 t
  grind

#print axioms consecutive_pair_nonnegative
#print axioms convex_marginal_superadditive
#print axioms joint_last_loss
#print axioms hinge_source_lower
#print axioms two_exception_mixed_gap
#print axioms two_exception_endpoint_budget
#print axioms split_even_weight_numerator
#print axioms split_odd_weight_numerator
#print axioms remaining_cap
#print axioms wide_rank_two_exception_budget
#print axioms second_increment_bounds
#print axioms second_increment_vanishes
#print axioms second_rank_odd_numerator
#print axioms second_rank_previous_numerator

end Erdos708.RankPermutationHinge
