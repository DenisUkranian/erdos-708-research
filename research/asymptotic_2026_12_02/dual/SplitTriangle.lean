import Std
import Lean

namespace Erdos708.SplitTriangle

def a : Rat := 121/200
def alpha : Rat := 57/50
def beta : Rat := 1387/1000
def radius : Rat := 2-3*a
def cheapFactor : Rat := (alpha+1)/2
def loss : Rat := beta-cheapFactor
def g : Rat := (2*a-1)/a^2

def clipped (w s : Rat) : Rat :=
  min w (max (s+w-2) 0)

theorem affine_nonneg {lo hi t b d : Rat}
    (hl : lo ≤ t) (hh : t ≤ hi) (h₁ : 0 ≤ b+d*lo) (h₂ : 0 ≤ b+d*hi) :
    0 ≤ b+d*t := by
  by_cases hd : 0 ≤ d
  · have p := Rat.mul_le_mul_of_nonneg_left hl hd
    grind
  · have p := Rat.mul_le_mul_of_nonneg_left hh (show 0 ≤ -d by grind)
    grind

theorem one_slope_cover {w base slope r : Rat} (hr : 0 ≤ r)
    (hb : 0 ≤ base) (hs : 0 ≤ slope) (start : 3*a+w-2 ≤ base)
    (finish : w ≤ base+slope*radius) :
    clipped w (3*a+r) ≤ base+slope*r := by
  have product := Rat.mul_nonneg hs hr
  by_cases small : r ≤ radius
  · have cmp : 0 ≤ (base-(3*a+w-2))+(slope-1)*r :=
      affine_nonneg hr small (by grind) (by unfold radius at *; grind)
    unfold clipped
    grind
  · have prod := Rat.mul_le_mul_of_nonneg_left (show radius ≤ r by grind) hs
    unfold clipped
    grind

def base (w : Rat) : Rat := (alpha+2*beta)*a*(a+w-1)
def slopeXY (w : Rat) : Rat := alpha*(a-(1-w)/2)+beta*a
def slopeZ (w : Rat) : Rat := 2*beta*(a+w-1)
def cheapBase (w : Rat) : Rat := alpha*3*a*(a+w-1)
def cheapSlope (w : Rat) : Rat := alpha*(2*a+w-1)

theorem base_checks (w : Rat) (wl : a ≤ w) (wr : w ≤ 1) :
    0 ≤ base w ∧ 0 ≤ slopeXY w ∧ 0 ≤ slopeZ w ∧
    3*a+w-2 ≤ base w ∧
    w ≤ base w+slopeXY w*radius ∧ w ≤ base w+slopeZ w*radius ∧
    0 ≤ cheapBase w ∧ 0 ≤ cheapSlope w ∧
    3*a+w-2 ≤ cheapBase w ∧ w ≤ cheapBase w+cheapSlope w*radius := by
  have a₁ : 0 ≤ ((alpha+2*beta)*a*(a-1)) + ((alpha+2*beta)*a)*a := by cbv
  have a₂ : 0 ≤ ((alpha+2*beta)*a*(a-1)) + ((alpha+2*beta)*a)*1 := by cbv
  have b₁ : 0 ≤ (alpha*(a-1/2)+beta*a)+(alpha/2)*a := by cbv
  have b₂ : 0 ≤ (alpha*(a-1/2)+beta*a)+(alpha/2)*1 := by cbv
  have c₁ : 0 ≤ 2*beta*(a-1)+2*beta*a := by cbv
  have c₂ : 0 ≤ 2*beta*(a-1)+2*beta*1 := by cbv
  have d₁ : 0 ≤ ((alpha+2*beta)*a*(a-1)-(3*a-2)) + ((alpha+2*beta)*a-1)*a := by cbv
  have d₂ : 0 ≤ ((alpha+2*beta)*a*(a-1)-(3*a-2)) + ((alpha+2*beta)*a-1)*1 := by cbv
  have e₁ : 0 ≤ ((alpha+2*beta)*a*(a-1)+(alpha*(a-1/2)+beta*a)*radius) +
      ((alpha+2*beta)*a+(alpha/2)*radius-1)*a := by cbv
  have e₂ : 0 ≤ ((alpha+2*beta)*a*(a-1)+(alpha*(a-1/2)+beta*a)*radius) +
      ((alpha+2*beta)*a+(alpha/2)*radius-1)*1 := by cbv
  have f₁ : 0 ≤ ((alpha+2*beta)*a*(a-1)+2*beta*(a-1)*radius) +
      ((alpha+2*beta)*a+2*beta*radius-1)*a := by cbv
  have f₂ : 0 ≤ ((alpha+2*beta)*a*(a-1)+2*beta*(a-1)*radius) +
      ((alpha+2*beta)*a+2*beta*radius-1)*1 := by cbv
  have g₁ : 0 ≤ alpha*3*a*(a-1)+alpha*3*a*a := by cbv
  have g₂ : 0 ≤ alpha*3*a*(a-1)+alpha*3*a*1 := by cbv
  have h₁ : 0 ≤ alpha*(2*a-1)+alpha*a := by cbv
  have h₂ : 0 ≤ alpha*(2*a-1)+alpha*1 := by cbv
  have i₁ : 0 ≤ (alpha*3*a*(a-1)-(3*a-2))+(alpha*3*a-1)*a := by cbv
  have i₂ : 0 ≤ (alpha*3*a*(a-1)-(3*a-2))+(alpha*3*a-1)*1 := by cbv
  have j₁ : 0 ≤ (alpha*3*a*(a-1)+alpha*(2*a-1)*radius) +
      (alpha*3*a+alpha*radius-1)*a := by cbv
  have j₂ : 0 ≤ (alpha*3*a*(a-1)+alpha*(2*a-1)*radius) +
      (alpha*3*a+alpha*radius-1)*1 := by cbv
  have aa := affine_nonneg wl wr a₁ a₂
  have bb := affine_nonneg wl wr b₁ b₂
  have cc := affine_nonneg wl wr c₁ c₂
  have dd := affine_nonneg wl wr d₁ d₂
  have ee := affine_nonneg wl wr e₁ e₂
  have ff := affine_nonneg wl wr f₁ f₂
  have gg := affine_nonneg wl wr g₁ g₂
  have hh := affine_nonneg wl wr h₁ h₂
  have ii := affine_nonneg wl wr i₁ i₂
  have jj := affine_nonneg wl wr j₁ j₂
  unfold base slopeXY slopeZ cheapBase cheapSlope
  grind

theorem mixed_triangle {w x y z : Rat}
    (wl : a ≤ w) (wr : w ≤ 1) (hx : a ≤ x) (hy : a ≤ y) (hz : a ≤ z) :
    clipped w (x+y+z) ≤
      alpha*(x*y-(1-w)*(x+y)/2)+beta*((x+y)*z-2*(1-w)*z) := by
  have pxy := Rat.mul_nonneg (show 0 ≤ x-a by grind) (show 0 ≤ y-a by grind)
  have pxz := Rat.mul_nonneg (show 0 ≤ x-a by grind) (show 0 ≤ z-a by grind)
  have pyz := Rat.mul_nonneg (show 0 ≤ y-a by grind) (show 0 ≤ z-a by grind)
  have pxy' := Rat.mul_nonneg (show 0 ≤ alpha by cbv) pxy
  have pxz' := Rat.mul_nonneg (show 0 ≤ beta by cbv) pxz
  have pyz' := Rat.mul_nonneg (show 0 ≤ beta by cbv) pyz
  have cmp : base w + slopeXY w*(x+y-2*a)+slopeZ w*(z-a) ≤
      alpha*(x*y-(1-w)*(x+y)/2)+beta*((x+y)*z-2*(1-w)*z) := by
    unfold base slopeXY slopeZ
    grind
  obtain ⟨hb,hxy,hz',hs,hfxy,hfz,_,_,_,_⟩ := base_checks w wl wr
  have hr : 0 ≤ x+y+z-3*a := by grind
  have rew : 3*a+(x+y+z-3*a)=x+y+z := by grind
  apply Rat.le_trans _ cmp
  by_cases h : slopeXY w ≤ slopeZ w
  · have bound := one_slope_cover hr hb hxy hs hfxy
    rw [rew] at bound
    have p := Rat.mul_le_mul_of_nonneg_right h (show 0 ≤ z-a by grind)
    grind
  · have bound := one_slope_cover hr hb hz' hs hfz
    rw [rew] at bound
    have p := Rat.mul_le_mul_of_nonneg_right (show slopeZ w ≤ slopeXY w by grind)
      (show 0 ≤ x+y-2*a by grind)
    grind

theorem all_cheap_triangle {w x y z : Rat}
    (wl : a ≤ w) (wr : w ≤ 1) (hx : a ≤ x) (hy : a ≤ y) (hz : a ≤ z) :
    clipped w (x+y+z) ≤ alpha*(x*y+x*z+y*z-(1-w)*(x+y+z)) := by
  have pxy := Rat.mul_nonneg (show 0 ≤ x-a by grind) (show 0 ≤ y-a by grind)
  have pxz := Rat.mul_nonneg (show 0 ≤ x-a by grind) (show 0 ≤ z-a by grind)
  have pyz := Rat.mul_nonneg (show 0 ≤ y-a by grind) (show 0 ≤ z-a by grind)
  have pxy' := Rat.mul_nonneg (show 0 ≤ alpha by cbv) pxy
  have pxz' := Rat.mul_nonneg (show 0 ≤ alpha by cbv) pxz
  have pyz' := Rat.mul_nonneg (show 0 ≤ alpha by cbv) pyz
  obtain ⟨_,_,_,_,_,_,hb,hs,hb',he⟩ := base_checks w wl wr
  have cov := one_slope_cover (r:=x+y+z-3*a) (by grind) hb hs hb' he
  have rew : 3*a+(x+y+z-3*a)=x+y+z := by grind
  rw [rew] at cov
  unfold cheapBase cheapSlope at cov
  grind

def upperMass : Rat := 317/250
def logUpper : Rat := 811/2000
def start : Rat := 31/100
def step : Rat := (upperMass-start)/100
def point (i : Nat) : Rat := start+step*(i : Rat)

def positive (x : Rat) : Rat := max 0 x

def envelope (b z : Rat) : Rat :=
  (positive (beta*z-1)^2-positive (beta*z-1-2*loss*b)^2)/(4*loss)

def primitive (b z : Rat) : Rat :=
  (positive (beta*z-1)^3-positive (beta*z-1-2*loss*b)^3)/(12*loss*beta)

def regular (z : Rat) : Rat := g*(z^2/2-cheapFactor*z^3/3)
def late (z : Rat) : Rat := cheapFactor*z^3/3-z^2/2

def reserve (s : Rat) : Rat :=
  let z := min s (1/cheapFactor)
  regular z-late s+late z

def expense (lo hi : Rat) : Rat :=
  let t := min upperMass (hi+logUpper)
  primitive hi t-primitive hi lo+(upperMass-t)*envelope hi t

def margin (i : Nat) : Rat :=
  let lo := point i
  let hi := point (i+1)
  min (reserve lo) (reserve hi)-expense lo hi

theorem constants :
    1 < alpha ∧ alpha ≤ beta ∧ 0 < loss ∧ 0 < start ∧ 0 < step ∧
    beta*(start+logUpper) < 1 ∧ point 0 = start ∧ point 100 = upperMass ∧
    1 ≤ 6*alpha*(2*a-1) := by cbv <;> simp

theorem mertens_band_log_bound :
    1+logUpper+logUpper^2/2+logUpper^3/6+logUpper^4/24+
      logUpper^5/120 > 3/2 := by cbv

theorem cutoff_bound :
    0 < 3-upperMass ∧ (3-upperMass)^2 < 3 := by cbv

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem interval_grid :
    (List.range 100).all (fun i => decide (1/2000 < margin i)) = true := by decide +kernel

theorem interval_margin (i : Nat) (hi : i < 100) :
    1/2000 < margin i := by
  exact of_decide_eq_true ((List.all_eq_true.mp interval_grid) i (List.mem_range.mpr hi))

#print axioms mixed_triangle
#print axioms all_cheap_triangle
#print axioms interval_grid

end Erdos708.SplitTriangle
