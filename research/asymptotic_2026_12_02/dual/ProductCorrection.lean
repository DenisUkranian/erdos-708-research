import Std
import Lean

namespace Erdos708.ProductCorrection

def pairs : List Rat → Rat
  | [] => 0
  | x :: xs => x * xs.sum + pairs xs

theorem sum_nonneg {v : List Rat} (h : ∀ x ∈ v, 0 ≤ x) : 0 ≤ v.sum := by
  induction v with
  | nil => simp
  | cons x xs ih =>
    have hx := h x (by simp)
    have hs := ih (fun y hy => h y (by simp [hy]))
    simp only [List.sum_cons]
    grind

theorem pairs_nonneg {v : List Rat} (h : ∀ x ∈ v, 0 ≤ x) : 0 ≤ pairs v := by
  induction v with
  | nil => simp [pairs]
  | cons x xs ih =>
    have hx := h x (by simp)
    have hs : ∀ y ∈ xs, 0 ≤ y := fun y hy => h y (by simp [hy])
    have hp := Rat.mul_nonneg hx (sum_nonneg hs)
    have hn := ih hs
    simp only [pairs]
    grind

/-- Two-term Bonferroni holds pointwise for arbitrary probabilities. -/
theorem bonferroni {v : List Rat} (h : ∀ x ∈ v, 0 ≤ x ∧ x ≤ 1) :
    v.sum - pairs v ≤ 1 := by
  induction v with
  | nil => simp [pairs]; grind
  | cons x xs ih =>
    have hx := h x (by simp)
    have hs : ∀ y ∈ xs, 0 ≤ y ∧ y ≤ 1 := fun y hy => h y (by simp [hy])
    have hpre := ih hs
    have hp := pairs_nonneg (fun y hy => (hs y hy).1)
    simp only [List.sum_cons, pairs]
    by_cases small : xs.sum ≤ 1
    · have prod := Rat.mul_nonneg (show 0 ≤ 1-x by grind) (show 0 ≤ 1-xs.sum by grind)
      grind
    · have prod := Rat.mul_nonneg hx.1 (show 0 ≤ xs.sum-1 by grind)
      grind

theorem two_target {u v : Rat} (hu : u ≤ 1) (hv : v ≤ 1) : u+v-1 ≤ u*v := by
  have p := Rat.mul_nonneg (show 0 ≤ 1-u by grind) (show 0 ≤ 1-v by grind)
  grind

theorem mul_lower {x y v : Rat} (hv : 0 ≤ v) (hx : v ≤ x) (hy : v ≤ y) :
    v*v ≤ x*y := by
  have h1 := Rat.mul_le_mul_of_nonneg_left hx hv
  have h2 := Rat.mul_le_mul_of_nonneg_left hy (show 0 ≤ x by grind)
  grind

/-- If at least three predecessors occur, the feasible pair contributions
    less the target hinge are made nonnegative by one feasible triple. -/
theorem three_source {v a b c δ : Rat} (hv : 0 ≤ v) (ha : v ≤ a)
    (hb : v ≤ b) (hc : v ≤ c) (hd : 1 ≤ 3*v*v+δ) :
    1 ≤ a*b+a*c+b*c+δ := by
  have h₁ := mul_lower hv ha hb
  have h₂ := mul_lower hv ha hc
  have h₃ := mul_lower hv hb hc
  grind

/-- Pair and triple terms from additional labels are nonnegative, so this
    certificate suffices for every number of predecessors. -/
theorem list_source {v a b c δ : Rat} (xs : List Rat) (hv : 0 ≤ v)
    (ha : v ≤ a) (hb : v ≤ b) (hc : v ≤ c)
    (hxs : ∀ x ∈ xs, 0 ≤ x) (hd : 1 ≤ 3*v*v+δ) :
    1 ≤ pairs (a :: b :: c :: xs) + δ := by
  have base := three_source hv ha hb hc hd
  have hp := pairs_nonneg hxs
  have hs := sum_nonneg hxs
  have as' := Rat.mul_nonneg (show 0 ≤ a by grind) hs
  have bs' := Rat.mul_nonneg (show 0 ≤ b by grind) hs
  have cs' := Rat.mul_nonneg (show 0 ≤ c by grind) hs
  simp only [pairs, List.sum_cons]
  grind

/-- Uniform source pair coefficient. The target can keep the plain
    product u*t, since its own bound is the Bonferroni inequality above. -/
def widened (u t : Rat) : Rat := max (u*t) (1/3)

theorem widened_upper {u t v h : Rat} (hv : 0 ≤ v) (hu : v ≤ u)
    (ht : v ≤ t) (hlo : 0 < h) (hhi : h ≤ 1) (hs : h ≤ 3*v*v) :
    widened u t ≤ (u*t)/h := by
  have prod := mul_lower hv hu ht
  have pos := Rat.mul_nonneg (show 0 ≤ u by grind) (show 0 ≤ t by grind)
  have cmp := Rat.mul_le_mul_of_nonneg_left hhi pos
  have id := Rat.div_mul_cancel (a:=u*t) (Rat.ne_of_gt hlo)
  apply Classical.byContradiction
  intro bad
  have lt : (u*t)/h < widened u t := by grind
  have mul := Rat.mul_lt_mul_of_pos_right lt hlo
  unfold widened at *
  cases (Rat.le_total (a:=u*t) (b:=(1/3:Rat))) with
  | inl ha =>
    have eq : max (u*t) (1/3) = (1/3:Rat) := by grind
    rw [eq] at mul
    grind
  | inr ha =>
    have eq : max (u*t) (1/3) = u*t := by grind
    rw [eq] at mul
    grind

theorem widened_plain (u t : Rat) : u*t ≤ widened u t := by unfold widened; grind

theorem widened_three (a b c : Rat) :
    1 ≤ widened a b + widened a c + widened b c := by
  have f (x y : Rat) : (1/3:Rat) ≤ widened x y := by unfold widened; grind
  have h₁ := f a b
  have h₂ := f a c
  have h₃ := f b c
  grind

/-- The adjusted predecessor price at a current price q. -/
def adjusted (p q : Rat) : Rat := (q+p-1)/q

theorem adjusted_properties {a p q : Rat} (ha : 1 ≤ 2*a)
    (hap : a ≤ p) (haq : a ≤ q) (hp : p ≤ 1) (hq : q ≤ 1) :
    0 ≤ adjusted p q ∧ adjusted p q ≤ p ∧ 2*a-1 ≤ a * adjusted p q := by
  have pos : 0 < q := by grind
  have id : adjusted p q * q = q+p-1 := Rat.div_mul_cancel (Rat.ne_of_gt pos)
  have pr₁ := Rat.mul_nonneg (show 0 ≤ 1-q by grind) (show 0 ≤ 1-p by grind)
  have pr₂ := Rat.mul_nonneg (show 0 ≤ 1-a by grind) (show 0 ≤ q-a by grind)
  have pr₃ := Rat.mul_nonneg (show 0 ≤ a by grind) (show 0 ≤ p-a by grind)
  refine ⟨?_, ?_, ?_⟩
  · apply Classical.byContradiction
    intro bad
    have pr := Rat.mul_lt_mul_of_pos_right (show adjusted p q < 0 by grind) pos
    grind
  · apply Classical.byContradiction
    intro bad
    have pr := Rat.mul_lt_mul_of_pos_right (show p < adjusted p q by grind) pos
    grind
  · apply Classical.byContradiction
    intro bad
    have pr := Rat.mul_lt_mul_of_pos_right (show a * adjusted p q < 2*a-1 by grind) pos
    have rewr : (a * adjusted p q)*q = a*(q+p-1) := by rw [Rat.mul_assoc, id]
    grind

/-- Source pair enlargement is bounded in either orientation by one
    adjusted predecessor, one original predecessor, and the reciprocal
    of the same h for all triples. -/
theorem asymmetric_pair_ratio {a p t q h : Rat}
    (ha : 1 ≤ 2*a) (hp : a ≤ p) (ht : a ≤ t) (hq : a ≤ q)
    (hp' : p ≤ 1) (ht' : t ≤ 1) (hq' : q ≤ 1)
    (hpos : 0 < h) (hmax : h ≤ 1) (hfloor : h ≤ 3*(2*a-1)) :
    widened (adjusted p q) (adjusted t q) ≤ adjusted p q * t / h := by
  let u := adjusted p q
  let v := adjusted t q
  have hu := adjusted_properties ha hp hq hp' hq'
  have hv := adjusted_properties ha ht hq ht' hq'
  have pairBound := Rat.mul_le_mul_of_nonneg_left hv.2.1 hu.1
  have ma := Rat.mul_le_mul_of_nonneg_left ht hu.1
  have nut := Rat.mul_nonneg hu.1 (show 0 ≤ t by grind)
  have mh := Rat.mul_le_mul_of_nonneg_left hmax nut
  have id : (u*t/h)*h=u*t := Rat.div_mul_cancel (Rat.ne_of_gt hpos)
  change widened u v ≤ u*t/h
  apply Classical.byContradiction
  intro bad
  have lv : u*t/h < widened u v := by grind
  have mul := Rat.mul_lt_mul_of_pos_right lv hpos
  change u*v ≤ u*t at pairBound
  change u*a ≤ u*t at ma
  have lower : 2*a-1 ≤ a*u := hu.2.2
  unfold widened at mul
  by_cases branch : u*v ≤ (1/3:Rat)
  · have eq : max (u*v) (1/3) = (1/3:Rat) := by grind
    rw [eq] at mul
    grind
  · have eq : max (u*v) (1/3) = u*v := by grind
    rw [eq] at mul
    have cmp := Rat.mul_le_mul_of_nonneg_right pairBound (show 0 ≤ h by grind)
    grind

theorem widened_nonnegative (a b : Rat) : 0 ≤ widened a b := by
  have positive : (0:Rat) ≤ 1/3 := by decide +kernel
  have bound : (1/3:Rat) ≤ widened a b := by unfold widened; grind
  exact Rat.le_trans positive bound

/-- One step in the increasing-prime order, at cap c. -/
def increment (q s c : Rat) : Rat := max (s+q-c) 0 - max (s-c) 0

def widenRow (q p : Rat) (xs : List Rat) : Rat :=
  (xs.map fun t => widened (adjusted p q) (adjusted t q)).sum

def sourceKernel (q : Rat) : List Rat → Rat
  | [] => 0
  | p :: ps => widenRow q p ps + sourceKernel q ps

theorem widenRow_nonneg (q p : Rat) (xs : List Rat) : 0 ≤ widenRow q p xs := by
  apply sum_nonneg
  intro z hz
  have hm : ∃ t ∈ xs, widened (adjusted p q) (adjusted t q) = z := by
    simpa [widenRow] using (List.mem_map.mp hz)
  obtain ⟨t, _, rfl⟩ := hm
  exact widened_nonnegative _ _

theorem sourceKernel_nonneg (q : Rat) (xs : List Rat) : 0 ≤ sourceKernel q xs := by
  induction xs with
  | nil => simp [sourceKernel]
  | cons p xs ih =>
    have h := widenRow_nonneg q p xs
    simp only [sourceKernel]
    grind

theorem source_local {a q : Rat} (xs : List Rat) (ha : 1 ≤ 2*a)
    (hq : a ≤ q) (hq' : q ≤ 1) (hp : ∀ p ∈ xs, a ≤ p ∧ p ≤ 1) :
    increment q xs.sum 2 ≤ q * sourceKernel q xs := by
  have qp : 0 ≤ q := by grind
  cases xs with
  | nil => simp [increment, sourceKernel]; grind
  | cons p xs =>
    have ap := hp p (by simp)
    cases xs with
    | nil => simp [increment, sourceKernel, widenRow]; grind
    | cons t xs =>
      have at' := hp t (by simp)
      cases xs with
      | nil =>
        have hv : q ≠ 0 := by grind
        have pu := Rat.div_mul_cancel (a:=q+p-1) hv
        have tu := Rat.div_mul_cancel (a:=q+t-1) hv
        change adjusted p q*q = q+p-1 at pu
        change adjusted t q*q = q+t-1 at tu
        have bp := (adjusted_properties ha ap.1 hq ap.2 hq').2.1
        have bt := (adjusted_properties ha at'.1 hq at'.2 hq').2.1
        have W := widened_plain (adjusted p q) (adjusted t q)
        have R := two_target (Rat.le_trans bp ap.2) (Rat.le_trans bt at'.2)
        have Wp := widened_nonnegative (adjusted p q) (adjusted t q)
        have pW := Rat.mul_nonneg qp Wp
        have cW := Rat.mul_le_mul_of_nonneg_left (Rat.le_trans R W) qp
        simp [increment, sourceKernel, widenRow]
        grind
      | cons e rest =>
        have a1 := widenRow_nonneg q p rest
        have a2 := widenRow_nonneg q t rest
        have a3 := widenRow_nonneg q e rest
        have ar := sourceKernel_nonneg q rest
        have tri := widened_three (adjusted p q) (adjusted t q) (adjusted e q)
        have sk : 1 ≤ sourceKernel q (p::t::e::rest) := by
          simp only [sourceKernel, widenRow, List.map_cons, List.sum_cons] at *
          grind
        have ww := Rat.mul_le_mul_of_nonneg_left sk qp
        unfold increment
        grind

theorem target_local {a q z : Rat} (xs : List Rat) (ha : 1 ≤ 2*a)
    (hq : a ≤ q) (hq' : q ≤ 1) (hz : 0 ≤ z)
    (hp : ∀ p ∈ xs, a ≤ p ∧ p ≤ 1) :
    q*((xs.map (fun p => adjusted p q)).sum - pairs (xs.map (fun p => adjusted p q)))
      ≤ increment q (xs.sum+z) 1 := by
  have qp : 0 ≤ q := by grind
  have prob : ∀ p ∈ xs.map (fun p => adjusted p q), 0 ≤ p ∧ p ≤ 1 := by
    intro v hv
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hv
    have st := hp t ht
    have adj := adjusted_properties ha st.1 hq st.2 hq'
    exact ⟨adj.1, Rat.le_trans adj.2.1 st.2⟩
  have cap := bonferroni prob
  have bound := Rat.mul_le_mul_of_nonneg_left cap qp
  cases xs with
  | nil =>
    simp [increment,pairs]
    grind
  | cons p xs =>
    have pp := hp p (by simp)
    cases xs with
    | nil =>
      have qn : q ≠ 0 := by grind
      have id := Rat.div_mul_cancel (a:=q+p-1) qn
      change adjusted p q*q = q+p-1 at id
      simp [increment,pairs]
      grind
    | cons t rest =>
      have tt := hp t (by simp)
      have hp₀ : ∀ x ∈ rest, 0 ≤ x := by
        intro x hx
        have h := hp x (by simp [hx])
        grind
      have sr := sum_nonneg hp₀
      have saturated : 1 ≤ (p::t::rest).sum+z := by simp only [List.sum_cons]; grind
      unfold increment
      grind

#print axioms source_local
#print axioms target_local

#print axioms adjusted_properties
#print axioms asymmetric_pair_ratio
#print axioms widened_upper
#print axioms widened_three
#print axioms bonferroni
#print axioms two_target
#print axioms list_source
end Erdos708.ProductCorrection
