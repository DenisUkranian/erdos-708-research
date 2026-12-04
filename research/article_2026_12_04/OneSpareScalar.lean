import Mathlib.Data.Real.Basic
import Mathlib.Tactic

namespace Erdos708.OneSpareScalar

noncomputable section

def h (s : ℝ) : ℝ := (min s 1)^2/2-(min s 1)^3/6

def g (d s : ℝ) : ℝ := min s 1-2*max (h s-d) 0

def need (l s : ℝ) : ℝ :=
  (411/1000)*min l 1+(67/500)*g (max (s-1) 0) s+
    (31/200)*g (max (l-1) 0) s

def base (s : ℝ) : ℝ := 1+s^2/2+(max (s-203/500) 0)^3/6

def avail (l s : ℝ) : ℝ := 1-1/(base s+l)

private theorem bp (s : ℝ) : 0<base s := by
  unfold base
  positivity

private theorem ap {l s : ℝ} (l0 : 0≤l) : 0<base s+l := add_pos_of_pos_of_nonneg (bp s) l0

private theorem product_iff {f v : ℝ} (fp : 0<f) : v≤1-1/f ↔ 1≤f*(1-v) := by
  rw [le_sub_comm,div_le_iff₀ fp,mul_comm]

private theorem avail_mono {l k s : ℝ} (l0 : 0≤l) (lk : l≤k) :
    avail l s ≤ avail k s := by
  unfold avail
  exact sub_le_sub_left (one_div_le_one_div_of_le (ap l0) (by linarith)) _

private theorem segment {l x r f a b : ℝ} (fl : 0<f+l) (lx : l≤x) (xr : x≤r) (bn : 0≤b)
    (low : a+b*l≤1-1/(f+l)) (high : a+b*r≤1-1/(f+r)) :
    a+b*x≤1-1/(f+x) := by
  by_cases eq : l=r
  · have ex : x=l := by linarith
    exact ex ▸ low
  have gap : 0<r-l := sub_pos.mpr (lt_of_le_of_ne (lx.trans xr) eq)
  have low' := (product_iff fl).mp low
  have high' := (product_iff (show 0<f+r by linarith)).mp high
  apply (product_iff (show 0<f+x by linarith)).mpr
  apply le_of_mul_le_mul_left _ gap
  have left := mul_le_mul_of_nonneg_left low' (sub_nonneg.mpr xr)
  have right := mul_le_mul_of_nonneg_left high' (sub_nonneg.mpr lx)
  have bonus : 0≤b*(r-l)*(x-l)*(r-x) := by positivity
  have eqn : (r-l)*((f+x)*(1-(a+b*x))) =
      (r-x)*((f+l)*(1-(a+b*l)))+(x-l)*((f+r)*(1-(a+b*r)))+b*(r-l)*(x-l)*(r-x) := by ring
  linarith only [left,right,bonus,eqn]

private theorem h_nonneg {s : ℝ} (s0 : 0≤s) : 0≤h s := by
  have m0 : 0≤min s 1 := le_min s0 (by norm_num)
  have m1 : min s 1≤1 := min_le_right ..
  have hb := mul_nonneg (sq_nonneg (min s 1)) (sub_nonneg.mpr m1)
  unfold h
  nlinarith only [hb,sq_nonneg (min s 1)]

private theorem small_h {s : ℝ} (s1 : s≤1) : s^2/3≤h s := by
  unfold h
  rw [min_eq_left s1]
  nlinarith only [mul_nonneg (sq_nonneg s) (sub_nonneg.mpr s1)]

private theorem low_formula {l s : ℝ} (l1 : l≤1) (s1 : s≤1) (s0 : 0≤s) :
    need l s=(411/1000)*l+(289/1000)*(s-2*h s) := by
  unfold need g
  simp only [min_eq_left l1,min_eq_left s1,max_eq_right (sub_nonpos.mpr l1),
    max_eq_right (sub_nonpos.mpr s1),sub_zero,max_eq_left (h_nonneg s0)]
  ring

private theorem mid_formula {l s : ℝ} (l1 : 1≤l) (lh : l≤1+h s) :
    need l s=411/1000+(67/500)*g (max (s-1) 0) s+
      (31/200)*(min s 1-2*h s-2+2*l) := by
  unfold need
  simp only [min_eq_right l1]
  conv_lhs => rhs; unfold g
  rw [max_eq_left (sub_nonneg.mpr l1),max_eq_left (show 0≤h s-(l-1) by linarith)]
  ring

private theorem top_formula {l s : ℝ} (lh : 1+h s≤l) (s0 : 0≤s) :
    need l s=411/1000+(67/500)*g (max (s-1) 0) s+(31/200)*min s 1 := by
  have l1 : 1≤l := by linarith only [lh,h_nonneg s0]
  unfold need
  simp only [min_eq_right l1]
  conv_lhs => rhs; unfold g
  rw [max_eq_left (sub_nonneg.mpr l1),max_eq_right (show h s-(l-1)≤0 by linarith)]
  ring

private theorem quadratic {s c : ℝ} (cb : 47/200≤c) :
    0≤89/1000-(289/1000)*s+c*s^2 := by
  nlinarith only [sq_nonneg (s-289/470),mul_nonneg (sq_nonneg s) (sub_nonneg.mpr cb)]

private theorem diag_small {s : ℝ} (s0 : 0≤s) (s1 : s≤1) : need s s≤avail s s := by
  rw [low_formula s1 s1 s0]
  have square : s^2≤1 := by nlinarith only [mul_nonneg (sub_nonneg.mpr s1) (by linarith : 0≤1+s)]
  have poly : 0≤1+s/2-(1+s+s^2/2)*(7/10-(289/1500)*s) := by
    have e : 1+s/2-(1+s+s^2/2)*(7/10-(289/1500)*s) =
        3/10-(11/1500)*s-(59/375)*s^2+(289/3000)*s^3 := by ring
    have cs : 0≤s^3 := pow_nonneg s0 _
    linarith only [e,cs,s1,square]
  have p0 : 0<1+s+s^2/2 := by positivity
  have pay : (7/10)*s-(289/1500)*s^2≤1-1/(1+s+s^2/2) := by
    apply (product_iff p0).mpr
    nlinarith only [mul_nonneg s0 poly]
  calc
    _ ≤ (7/10)*s-(289/1500)*s^2 := by linarith only [small_h s1]
    _ ≤ 1-1/(1+s+s^2/2) := pay
    _ ≤ avail s s := by
      unfold avail base
      exact sub_le_sub_left (one_div_le_one_div_of_le p0 (by nlinarith only [pow_nonneg (le_max_right (s-203/500) 0) 3])) _

private theorem one_small {s : ℝ} (s0 : 0≤s) (s1 : s≤1) : need 1 s≤avail 1 s := by
  rw [low_formula le_rfl s1 s0]
  have square : s^2≤1 := by nlinarith only [mul_nonneg (sub_nonneg.mpr s1) (by linarith : 0≤1+s)]
  have p0 : 0<2+s^2/2 := by positivity
  have pay : 1/2+s^2/10≤1-1/(2+s^2/2) := by
    apply (product_iff p0).mpr
    nlinarith only [mul_nonneg (sq_nonneg s) (sub_nonneg.mpr square)]
  calc
    _ ≤ 1/2+s^2/10 := by
      linarith only [small_h s1,quadratic (s:=s) (c:=439/1500) (by norm_num)]
    _ ≤ 1-1/(2+s^2/2) := pay
    _ ≤ avail 1 s := by
      unfold avail base
      exact sub_le_sub_left (one_div_le_one_div_of_le p0 (by nlinarith only [pow_nonneg (le_max_right (s-203/500) 0) 3])) _

private theorem top_small {s : ℝ} (s0 : 0≤s) (s1 : s≤1) : need (1+h s) s≤avail (1+h s) s := by
  rw [top_formula le_rfl s0]
  have gg : g (max (s-1) 0) s=s-2*h s := by
    simp [g,min_eq_left s1,max_eq_right (sub_nonpos.mpr s1),max_eq_left (h_nonneg s0)]
  rw [gg,min_eq_left s1]
  have square : s^2≤1 := by nlinarith only [mul_nonneg (sub_nonneg.mpr s1) (by linarith : 0≤1+s)]
  have p0 : 0<2+5*s^2/6 := by positivity
  have pay : 1/2+5*s^2/34≤1-1/(2+5*s^2/6) := by
    apply (product_iff p0).mpr
    nlinarith only [mul_nonneg (sq_nonneg s) (sub_nonneg.mpr square)]
  calc
    _ ≤ 1/2+5*s^2/34 := by
      linarith only [small_h s1,quadratic (s:=s) (c:=5/34+67/750) (by norm_num)]
    _ ≤ 1-1/(2+5*s^2/6) := pay
    _ ≤ avail (1+h s) s := by
      unfold avail base
      exact sub_le_sub_left (one_div_le_one_div_of_le p0 (by nlinarith only [small_h s1,pow_nonneg (le_max_right (s-203/500) 0) 3])) _

theorem small_all {l s : ℝ} (s0 : 0≤s) (s1 : s≤1) (sl : s≤l) : need l s≤avail l s := by
  by_cases l1 : l≤1
  · rw [low_formula l1 s1 s0]
    unfold avail
    have L := diag_small s0 s1
    have R := one_small s0 s1
    rw [low_formula s1 s1 s0] at L
    rw [low_formula le_rfl s1 s0] at R
    have cmp := segment (ap s0) sl l1 (b:=411/1000) (a:=(289/1000)*(s-2*h s)) (by norm_num)
      (by simpa [avail,add_comm] using L) (by simpa [avail,add_comm] using R)
    linarith only [cmp]
  · have el : 1≤l := le_of_not_ge l1
    by_cases lh : l≤1+h s
    · have hp := h_nonneg s0
      have r1 : 1≤1+h s := by linarith
      have L := one_small s0 s1
      have R := top_small s0 s1
      rw [mid_formula le_rfl r1] at L
      rw [mid_formula r1 le_rfl] at R
      rw [mid_formula el lh]
      unfold avail at L R ⊢
      let A := (411/1000)+(67/500)*g (max (s-1) 0) s+(31/200)*(min s 1-2*h s-2)
      have ll : A+(31/100)*1≤1-1/(base s+1) := by dsimp [A]; linarith only [L]
      have rr : A+(31/100)*(1+h s)≤1-1/(base s+(1+h s)) := by dsimp [A]; linarith only [R]
      have cmp := segment (ap (show (0:ℝ)≤1 by norm_num)) el lh (b:=31/100) (by norm_num) ll rr
      dsimp [A] at cmp
      linarith only [cmp]
    · have lb : 1+h s≤l := le_of_not_ge lh
      rw [top_formula lb s0,←top_formula (l:=1+h s) le_rfl s0]
      exact (top_small s0 s1).trans (avail_mono (by linarith only [h_nonneg s0]) lb)

private theorem h_large {s : ℝ} (s1 : 1≤s) : h s=1/3 := by
  norm_num [h,min_eq_right s1]

private theorem g_large {s : ℝ} (s1 : 1≤s) (s4 : s≤4/3) :
    g (max (s-1) 0) s=2*s-5/3 := by
  unfold g
  rw [min_eq_right s1,h_large s1,max_eq_left (sub_nonneg.mpr s1),
    max_eq_left (show 0≤1/3-(s-1) by linarith)]
  ring

private theorem large_all {l s : ℝ} (s4 : 4/3≤s) (sl : s≤l) :
    need l s≤avail l s := by
  have l1 : 1≤l := by linarith
  have n : need l s≤7/10 := by
    unfold need g
    rw [min_eq_right l1,min_eq_right (show 1≤s by linarith)]
    linarith only [le_max_right (h s-max (s-1) 0) 0,le_max_right (h s-max (l-1) 0) 0]
  have p : 10/3 ≤ base s+l := by
    have sq : (4/3:ℝ)^2≤s^2 := pow_le_pow_left₀ (by norm_num) s4 2
    have cube : (9/10:ℝ)^3≤(max (s-203/500) 0)^3 :=
      pow_le_pow_left₀ (by norm_num) ((show (9/10:ℝ)≤s-203/500 by linarith).trans (le_max_left ..)) 3
    unfold base
    linarith only [sq,cube,s4,sl]
  exact n.trans (by
    unfold avail
    have j := one_div_le_one_div_of_le (show (0:ℝ)<10/3 by norm_num) p
    linarith only [j])

private theorem base_diff {s : ℝ} (s1 : 1≤s) (s4 : s≤4/3) :
    base (4/3)-base s≤(11/6)*(4/3-s) := by
  have sx : 0≤s-203/500 := by linarith
  have tx : (0:ℝ)≤4/3-203/500 := by norm_num
  have su : s-203/500≤1 := by linarith
  have tu : (4/3:ℝ)-203/500≤1 := by norm_num
  have mul (a b : ℝ) (an : 0≤a) (am : a≤1) (bn : 0≤b) (bm : b≤1) :
      a*b≤1 := (mul_le_mul am bm bn (by norm_num : (0:ℝ)≤1)).trans (by norm_num)
  have cross : ((4/3:ℝ)-203/500)^2+((4/3:ℝ)-203/500)*(s-203/500)+(s-203/500)^2≤3 := by
    nlinarith only [mul _ _ tx tu tx tu,mul _ _ tx tu sx su,mul _ _ sx su sx su]
  unfold base
  rw [max_eq_left sx,max_eq_left tx]
  nlinarith only
    [mul_nonneg (sub_nonneg.mpr s4) (show (0:ℝ)≤8/3-(4/3+s) by linarith),
      mul_nonneg (sub_nonneg.mpr s4) (sub_nonneg.mpr cross)]

private theorem secant {x y m a d r : ℝ}
    (mp : 0<m) (mx : m≤x) (my : m≤y) (dn : 0≤d) (rn : 0≤r)
    (gap : y-x≤a*d) (scale : a≤r*m^2) :
    (1-1/y)-(1-1/x)≤r*d := by
  have xp : 0<x := mp.trans_le mx
  have yp : 0<y := mp.trans_le my
  have xy : m^2≤x*y := by
    simpa [sq] using mul_le_mul mx my mp.le xp.le
  have id : (1-1/y)-(1-1/x)=(y-x)/(x*y) := by
    field_simp
    ring
  rw [id]
  apply (div_le_iff₀ (mul_pos xp yp)).mpr
  calc
    _ ≤ a*d := gap
    _ ≤ r*m^2*d := mul_le_mul_of_nonneg_right scale dn
    _ ≤ _ := by
      have hh := mul_le_mul_of_nonneg_left xy (mul_nonneg rn dn)
      simpa only [mul_assoc,mul_left_comm,mul_comm] using hh

private theorem antidiag_large {s : ℝ} (s1 : 1≤s) (s4 : s≤4/3) :
    need (4/3) s≤avail (4/3) s := by
  have eq (t : ℝ) (t1 : 1≤t) (t4 : t≤4/3) :
      need (4/3) t=411/1000+(67/500)*(2*t-5/3)+31/200 := by
    rw [top_formula (show 1+h t≤4/3 by rw [h_large t1]; norm_num) (by linarith),g_large t1 t4,min_eq_right t1]
    ring
  have L : 17/6≤base s+4/3 := by
    have ss : 1≤s^2 := by nlinarith only [mul_nonneg (sub_nonneg.mpr s1) (show 0≤s+1 by linarith)]
    unfold base
    linarith only [ss,pow_nonneg (le_max_right (s-203/500) 0) 3]
  have R : (17/6:ℝ)≤base (4/3)+4/3 := by
    unfold base
    nlinarith only [pow_nonneg (le_max_right ((4/3:ℝ)-203/500) 0) 3]
  have bd : (base (4/3)+4/3)-(base s+4/3)≤(11/6)*(4/3-s) := by
    linarith only [base_diff s1 s4]
  have rise := secant (m:=17/6) (r:=67/250) (by norm_num) L R (sub_nonneg.mpr s4) (by norm_num) bd (by norm_num)
  change avail (4/3) (4/3)-avail (4/3) s≤(67/250)*(4/3-s) at rise
  have finish := large_all (s:=4/3) (l:=4/3) le_rfl le_rfl
  rw [eq s s1 s4,eq _ (by norm_num) le_rfl] at *
  linarith only [rise,finish]

private theorem diag_large {s : ℝ} (s1 : 1≤s) (s4 : s≤4/3) :
    need s s≤avail s s := by
  have eq (t : ℝ) (t1 : 1≤t) (t4 : t≤4/3) :
      need t t=411/1000+(289/1000)*(2*t-5/3) := by
    unfold need
    rw [min_eq_right t1,g_large t1 t4]
    ring
  have L : 5/2≤base s+s := by
    have ss : 1≤s^2 := by nlinarith only [mul_nonneg (sub_nonneg.mpr s1) (show 0≤s+1 by linarith)]
    unfold base
    linarith only [ss,s1,pow_nonneg (le_max_right (s-203/500) 0) 3]
  have R : (5/2:ℝ)≤base (4/3)+4/3 := by
    unfold base
    nlinarith only [pow_nonneg (le_max_right ((4/3:ℝ)-203/500) 0) 3]
  have bd : (base (4/3)+4/3)-(base s+s)≤(17/6)*(4/3-s) := by
    linarith only [base_diff s1 s4]
  have rise := secant (m:=5/2) (r:=289/500) (by norm_num) L R (sub_nonneg.mpr s4) (by norm_num) bd (by norm_num)
  change avail (4/3) (4/3)-avail s s≤(289/500)*(4/3-s) at rise
  have finish := large_all (s:=4/3) (l:=4/3) le_rfl le_rfl
  rw [eq s s1 s4,eq _ (by norm_num) le_rfl] at *
  linarith only [rise,finish]

/-- The one-spare comparison with a uniform reserve of min(lambda,1)/200. -/
theorem one_spare_with_reserve {l s : ℝ} (s0 : 0≤s) (sl : s≤l) : need l s≤avail l s := by
  by_cases s1 : s≤1
  · exact small_all s0 s1 sl
  have ss : 1≤s := le_of_not_ge s1
  by_cases s4 : 4/3≤s
  · exact large_all s4 sl
  have sr : s≤4/3 := le_of_not_ge s4
  have endEq : 1+h s=4/3 := by rw [h_large ss]; norm_num
  by_cases lr : l≤4/3
  · have L := diag_large ss sr
    have R := antidiag_large ss sr
    have ss' : s≤1+h s := endEq.symm ▸ sr
    have lr' : l≤1+h s := endEq.symm ▸ lr
    have endBound : (4/3:ℝ)≤1+h s := endEq.symm ▸ le_rfl
    have el := ss.trans sl
    rw [mid_formula ss ss'] at L
    rw [mid_formula (by norm_num) endBound] at R
    rw [mid_formula el lr']
    unfold avail at L R ⊢
    let A := (411/1000)+(67/500)*g (max (s-1) 0) s+(31/200)*(min s 1-2*h s-2)
    have ll : A+(31/100)*s≤1-1/(base s+s) := by dsimp [A]; linarith only [L]
    have rr : A+(31/100)*(4/3)≤1-1/(base s+(4/3)) := by dsimp [A]; linarith only [R]
    have cmp := segment (ap s0) sl lr (b:=31/100) (by norm_num) ll rr
    dsimp [A] at cmp
    linarith only [cmp]
  · have lb : (4/3:ℝ)≤l := le_of_not_ge lr
    rw [top_formula (endEq ▸ lb) s0,←top_formula (l:=4/3) endEq.le s0]
    exact (antidiag_large ss sr).trans (avail_mono (by norm_num) lb)

#print axioms one_spare_with_reserve

end
end Erdos708.OneSpareScalar
