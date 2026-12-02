import Std
import Lean

namespace Erdos708.OptimalThird

def hinge (x : Rat) : Rat := if 0 ≤ x-1 then x-1 else 0
def loss (x z : Rat) : Rat := hinge x-z*(x-1)
def active (y z : Rat) : Prop :=
  0 ≤ z ∧ z ≤ 1 ∧ (y < 1 → z = 0) ∧ (1 < y → z = 1)

theorem loss_nonnegative (x z : Rat) (hz : 0 ≤ z) (hz' : z ≤ 1) :
    0 ≤ loss x z := by
  unfold loss hinge
  split
  · have h := Rat.mul_nonneg (show 0 ≤ 1-z by grind) (show 0 ≤ x-1 by grind)
    grind
  · have h := Rat.mul_nonneg hz (show 0 ≤ 1-x by grind)
    grind

theorem threshold_cases (x y z : Rat) (hz : active y z) :
    (x ≤ 1 → y < 1 → loss x z = 0) ∧
    (1 ≤ x → 1 < y → loss x z = 0) ∧
    (x = 1 → loss x z = 0) ∧
    (x = y → loss x z = 0) := by
  rcases hz with ⟨hz,hz',h0,h1⟩
  unfold loss hinge
  grind

theorem bounded_loss (x y z : Rat) (hz : active y z)
    (hx : 0 ≤ x) (hscale : x ≤ 3*y/2) :
    loss x z ≤ 1 := by
  rcases hz with ⟨hz,hz',h0,h1⟩
  unfold loss hinge
  split
  · by_cases hy : 1 < y
    · rw [h1 hy] <;> grind
    · have hp := Rat.mul_nonneg hz (show 0 ≤ x-1 by grind)
      grind
  · have hp := Rat.mul_nonneg (show 0 ≤ 1-z by grind) (show 0 ≤ 1-x by grind)
    grind

theorem near_one (e z : Rat) (hz : 0 ≤ z) (hz' : z ≤ 1) :
    loss (1+e) z ≤ max e (-e) := by
  unfold loss hinge
  split
  · have hp := Rat.mul_nonneg hz (show 0 ≤ e by grind)
    grind
  · have hp := Rat.mul_nonneg (show 0 ≤ 1-z by grind) (show 0 ≤ -e by grind)
    grind

def thirdRound (w : Rat) : Rat := if w ≤ 2/3 then 1/2 else 1

theorem round_single (w c z : Rat)
    (hc : 0 ≤ c) (hz : active (c+w) z) :
    loss (c+thirdRound w) z ≤ c := by
  rcases hz with ⟨hz,hz',h0,h1⟩
  unfold thirdRound loss hinge
  split
  · rename_i hm
    split
    · have h := Rat.mul_nonneg hz (show 0 ≤ c+1/2-1 by grind)
      grind
    · by_cases hb : c+w < 1
      · rw [h0 hb] <;> grind
      · have hp := Rat.mul_nonneg (show 0 ≤ 1-z by grind) (show 0 ≤ 1-(c+1/2) by grind)
        grind
  · have ids : 0 ≤ c+1-1 := by grind
    simp only [if_pos ids]
    have hp := Rat.mul_nonneg hz hc
    grind

theorem round_pair (x y c z : Rat)
    (hx : 1/3 < x) (hy : 1/3 < y) (hc : 0 ≤ c) (hz : active (c+x+y) z) :
    loss (c+thirdRound x+thirdRound y) z ≤ c := by
  rcases hz with ⟨hz,hz',h0,h1⟩
  unfold thirdRound
  split <;> split
  all_goals
    unfold loss hinge
    have hp := Rat.mul_nonneg hz hc
    grind

theorem offset_many (d a actual reference e : Rat)
    (hd : 0 < d) (ha : d/3 < a) (hea : -(a-d/3) < e)
    (hed : -(d/3) < e) (hactual : 3*a ≤ actual)
    (href : 3*d/2 ≤ reference) :
    1 < (1-d)+e+actual ∧ 1 < (1-d)+e+reference := by grind

theorem offset_mixed_pair (d a x y r e : Rat)
    (hd : 0 < d) (hx : 2*d/3 < x) (hy : a ≤ y)
    (hea : -(a-d/3) < e) (hed : -(d/3) < e) (hr : 3*d/2 ≤ r) :
    1 < (1-d)+e+x+y ∧ 1 < (1-d)+e+r := by grind

theorem offset_single_moderate (d x e : Rat)
    (hd : 0 < d) (hx : x ≤ 2*d/3) (he : e < d/3) :
    (1-d)+e+x < 1 ∧ (1-d)+e+d/2 < 1 := by grind

theorem reference_ratio (w d : Rat) (hd : 0 < d) (hw : d/3 < w) :
    (if d ≤ w then w else if w ≤ 2*d/3 then d/2 else d) ≤ 3*w/2 := by
  split <;> (try split) <;> grind

theorem near_opt_above (x y z eta : Rat)
    (_hz : 0 ≤ z) (hz' : z ≤ 1) (he : 0 < eta)
    (hy : 1+eta ≤ y) (hx : 1 ≤ x) (hscale : x ≤ 3*y/2) :
    loss x z ≤ (3/2+(1/2)/eta)*loss y z := by
  have hxp : 0 ≤ x-1 := by grind
  have hyp : 0 ≤ y-1 := by grind
  have hscale' : x-1 ≤ (3/2)*(y-1)+1/2 := by grind
  have e0 : 0 ≤ 1-z := by grind
  have e1 := Rat.mul_nonneg e0 (show 0 ≤ ((3/2)*(y-1)+1/2)-(x-1) by grind)
  have ep : 0 ≤ (y-1)/eta-1 := by
    have hi := Rat.mul_nonneg (show 0 ≤ eta⁻¹ by exact Rat.le_of_lt (Rat.inv_pos.mpr he)) (show 0 ≤ y-1-eta by grind)
    grind
  have en := Rat.mul_nonneg e0 (show 0 ≤ ((y-1)/eta-1)/2 by grind)
  simp only [loss, hinge, if_pos hxp, if_pos hyp]
  grind

theorem inverseFourth (g r : Rat)
    (_hg : 0 < g) (hg1 : g ≤ 1) (hr : 0 ≤ r)
    (hh : g*g/2 ≤ (12*g+96)*r) : g*g/216 ≤ r := by
  have hm := Rat.mul_nonneg (show 0 ≤ (108:Rat)-(12*g+96) by grind) hr
  have hk : (12*g+96)*r ≤ 108*r := by grind
  have hmain : g*g/2 ≤ 108*r := Rat.le_trans hh hk
  grind

#print axioms threshold_cases
#print axioms round_single
#print axioms round_pair
#print axioms bounded_loss
#print axioms near_opt_above
#print axioms reference_ratio
#print axioms inverseFourth
#print axioms offset_many
#print axioms offset_mixed_pair
#print axioms offset_single_moderate

end Erdos708.OptimalThird
