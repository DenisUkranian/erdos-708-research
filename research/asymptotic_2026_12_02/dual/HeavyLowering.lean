import Std
import Lean

namespace Erdos708.HeavyLowering

def positive (x : Rat) : Rat := max 0 x
def clip (d e l : Rat) : Rat := min e (positive (l-d))

theorem hinge_increment {x y e : Rat} (he : 0 ≤ e) (hxy : x ≤ y) :
    positive x - positive (x-e) ≤ min e (positive y) := by
  unfold positive
  grind

theorem clip_bound {d e l : Rat} (hd : 0 ≤ d) (he : 0 ≤ e) (hl : 0 ≤ l) :
    (d+e)*clip d e l ≤ e*l := by
  have sum_nonneg : 0 ≤ d+e := by grind
  by_cases p : l ≤ d
  · have z : clip d e l = 0 := by unfold clip positive; grind
    rw [z]
    simpa using Rat.mul_nonneg he hl
  · by_cases q : d+e ≤ l
    · have c : clip d e l ≤ e := by unfold clip; grind
      have a := Rat.mul_le_mul_of_nonneg_left c sum_nonneg
      have b := Rat.mul_le_mul_of_nonneg_left q he
      grind
    · have c : clip d e l = l-d := by unfold clip positive; grind
      rw [c]
      have prod := Rat.mul_nonneg hd (show 0 ≤ d+e-l by grind)
      grind

theorem single_heavy {w l : Rat} (hw : 1/2 ≤ w) (hw' : w ≤ 1) :
    clip (2-w) (w-1/2) l ≤ 2*(w-1/2)*positive (l-1) := by
  by_cases b : l ≤ 1
  · have zl : positive (l-(2-w))=0 := by
      unfold positive
      have : l-(2-w) ≤ 0 := by grind
      grind
    have zr : positive (l-1)=0 := by unfold positive; grind
    unfold clip
    rw [zl,zr]
    grind
  · have c := clip_bound (d:=1-w) (e:=w-1/2) (l:=l-1)
      (by grind) (by grind) (by grind)
    have eq : clip (1-w) (w-1/2) (l-1) = clip (2-w) (w-1/2) l := by
      have r : l-1-(1-w)=l-(2-w) := by grind
      unfold clip
      rw [r]
    rw [eq] at c
    have coef : 1-w+(w-1/2)=(1:Rat)/2 := by grind
    rw [coef] at c
    have bound := Rat.mul_le_mul_of_nonneg_left c (show 0 ≤ (2:Rat) by decide)
    have zr : positive (l-1)=l-1 := by unfold positive; grind
    rw [zr]
    grind

theorem two_heavy {w v l : Rat} (hw : 1/2 ≤ w) (hw' : w ≤ 1)
    (hv : v ≤ 1) (hl : 0 ≤ l) :
    clip (2-w-v) (w-1/2) l ≤ (2*(w-1/2))*l := by
  have a : 0 ≤ 2-w-v := by grind
  have b : 0 ≤ w-1/2 := by grind
  have bound := clip_bound a b hl
  have c : 0 ≤ clip (2-w-v) (w-1/2) l := by unfold clip positive; grind
  have p := Rat.mul_nonneg (show 0 ≤ 1-v by grind) c
  grind

theorem pair_denominator {w v l : Rat} (hw : 1/2 ≤ w) (hw' : w ≤ 1)
    (hv : v ≤ 1) (hl : 0 ≤ l) :
    (3/2-v)*clip (2-w-v) (w-1/2) l ≤ (w-1/2)*l := by
  have bound := clip_bound (d:=2-w-v) (e:=w-1/2) (l:=l)
    (by grind) (by grind) hl
  grind

theorem one_cheap_of_two {h j k : Rat} (hs : h+j+k ≤ 1) :
    h+2*min j k ≤ 1 := by
  grind

def fenchel (x u : Rat) : Rat := positive (x-1)-u*(x-1)

theorem raised_penalty (l u : Rat) (hl : 0 ≤ l) :
    fenchel (1+l) u = (1-u)*l := by unfold fenchel positive; grind

theorem lowered_penalty {w l u : Rat} (hw : 1/2 < w)
    (choice : 1 < w+l → u=1) :
    fenchel (1/2+l) u = u*positive (1/2-l) := by
  by_cases small : l ≤ 1/2
  · unfold fenchel positive
    grind
  · have go : 1 < w+l := by grind
    obtain rfl := choice go
    unfold fenchel positive
    grind

theorem endpoint_room {d e n s : Rat}
    (hs : 0 ≤ s) (hn : s ≤ n) (hde : d+e=1/2) :
    (2*n)*min (d*(n-s)) (e*s) ≤ s*(n-s) := by
  have a : min (d*(n-s)) (e*s) ≤ d*(n-s) := by grind
  have b : min (d*(n-s)) (e*s) ≤ e*s := by grind
  have pa := Rat.mul_le_mul_of_nonneg_left a hs
  have pb := Rat.mul_le_mul_of_nonneg_left b (show 0 ≤ n-s by grind)
  have pi := congrArg (fun t : Rat => t*s*(n-s)) hde
  grind

theorem coarse_credit {b k l : Rat} (hb : 0 ≤ b) (hbk : b ≤ k) (hk : k ≤ 1/3)
    (enough : 4*k*l+(8/3)*l^3 ≤ b) :
    2*k*l+(4/3)*l^3 ≤ b*(1-k-b/2) := by
  have p := Rat.mul_nonneg hb (show 0 ≤ 1/2-k-b/2 by grind)
  grind

theorem target_uplift {w z : Rat} (hw : 1/2 ≤ w) :
    positive (z+w-1)-positive (z+1/2-1) =
      min (w-1/2) (positive (z-(1-w))) := by
  unfold positive
  grind

theorem target_light_rate {w l : Rat} (hw : 1/2 ≤ w) (hw' : w ≤ 1)
    (hl : 0 ≤ l) (hl' : l ≤ 1/2) :
    positive (l-(1-w)) ≤ 2*l*(w-1/2) := by
  have p := Rat.mul_nonneg (show 0 ≤ 1-w by grind) (show 0 ≤ 1-2*l by grind)
  have q := Rat.mul_nonneg hl (show 0 ≤ w-1/2 by grind)
  unfold positive
  grind

theorem positive_sub_superadd {x y d : Rat} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hd : 0 ≤ d) :
    positive (x-d)+positive (y-d) ≤ positive (x+y-d) := by
  unfold positive
  grind

theorem rat_list_sum_nonneg {xs : List Rat} (h : ∀ x ∈ xs, 0 ≤ x) : 0 ≤ xs.sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx := h x (by simp)
    have hs := ih (fun y hy => h y (by simp [hy]))
    simp only [List.sum_cons]
    grind

theorem deduction_once (xs : List Rat) {d : Rat} (hd : 0 ≤ d)
    (h : ∀ x ∈ xs, 0 ≤ x) :
    (xs.map (fun x => positive (x-d))).sum ≤ positive (xs.sum-d) := by
  induction xs with
  | nil => simp [positive]; grind
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht : ∀ y ∈ xs, 0 ≤ y := fun y hy => h y (by simp [hy])
    have sum_nonneg : 0 ≤ xs.sum := rat_list_sum_nonneg ht
    have a := positive_sub_superadd hx sum_nonneg hd
    have b := ih ht
    simp only [List.map_cons, List.sum_cons]
    grind

theorem common_mass_credit {b k m : Rat}
    (hb : 0 ≤ b) (hb' : b ≤ 2*m) (hk : k ≤ 2*m) :
    b*(1-3*m) ≤ b*(1-k-b/2) := by
  have p := Rat.mul_nonneg hb (show 0 ≤ 3*m-k-b/2 by grind)
  grind

theorem total_mass_bound {h l m : Rat} (hh : 0 ≤ h) (hl : 0 ≤ l)
    (hm : h+l=m) :
    4*h*l+(4/3)*l^3 ≤ m^2+(4/3)*m^3 := by
  have a : 0 ≤ (h-l)*(h-l) := by
    by_cases pos : 0 ≤ h-l
    · exact Rat.mul_nonneg pos pos
    · have p := Rat.mul_nonneg (show 0 ≤ -(h-l) by grind) (show 0 ≤ -(h-l) by grind)
      grind
  have p : 0 ≤ m*l := Rat.mul_nonneg (show 0 ≤ m by grind) hl
  have p₂ := Rat.mul_nonneg hl hl
  have p₃ := Rat.mul_nonneg (show 0 ≤ m by grind) (show 0 ≤ m by grind)
  have e := Rat.mul_nonneg hh (show 0 ≤ m*m+m*l+l*l by grind)
  have eqh : h = m-l := by grind
  rw [eqh] at e
  have id : (m-l)*(m*m+m*l+l*l) = m*m*m-l*l*l := by grind
  rw [id] at e
  have b : l*l*l ≤ m*m*m := by grind
  have coeff : 0 ≤ (4:Rat)/3 := by cbv
  have f := Rat.mul_le_mul_of_nonneg_left b coeff
  have ba : 4*h*l ≤ m*m := by
    rw [← hm]
    have eq : (h-l)*(h-l)=(h+l)*(h+l)-4*h*l := by grind
    rw [eq] at a
    grind
  simp [Rat.pow_succ]
  grind

theorem elementary_mass_cutoff {m : Rat} (hm : 0 ≤ m) (hmax : m ≤ 1/6) :
    m^2+(4/3)*m^3 ≤ (m/2)*(1-3*m) := by
  have p := Rat.mul_nonneg hm (show 0 ≤ 1/6-m by grind)
  have q := Rat.mul_nonneg (Rat.mul_nonneg hm hm) (show 0 ≤ 1/6-m by grind)
  grind

#print axioms single_heavy
#print axioms pair_denominator
#print axioms one_cheap_of_two
#print axioms lowered_penalty
#print axioms endpoint_room
#print axioms coarse_credit
#print axioms target_uplift
#print axioms target_light_rate
#print axioms deduction_once
#print axioms total_mass_bound
#print axioms elementary_mass_cutoff

end Erdos708.HeavyLowering
