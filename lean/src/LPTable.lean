import StrictBound

/-!
# Rational separation, rank and the optimal vertex
-/

/-! ## Rational Vertex -/

/-! A bounded program with rational coefficients attains its minimum at
a rational vertex. Only the finitely many possible sets of tight rows
are used, so no compactness argument over the reals is needed. -/
namespace Erdos708.IntegralBound
namespace VertexProof
open Finset

variable {ι κ : Type} [Fintype ι] [Fintype κ]

def value (r x : κ → ℚ) : ℚ := ∑ j, r j * x j

def active (A : ι → κ → ℚ) (b : ι → ℚ) (x : κ → ℚ) : Finset ι :=
  univ.filter fun i => b i = value (A i) x

def feasible (A : ι → κ → ℚ) (b : ι → ℚ) (x : κ → ℚ) :=
  ∀ i, b i ≤ value (A i) x

def uniqueDir (A : ι → κ → ℚ) (b : ι → ℚ) (x : κ → ℚ) :=
  ∀ y : κ → ℚ, (∀ i, b i = value (A i) x → value (A i) y = 0) → y = 0

theorem active_iff (A : ι → κ → ℚ) (b : ι → ℚ) (x : κ → ℚ) (i : ι) :
    i ∈ active A b x ↔ b i = value (A i) x := by
  simp [active]

theorem value_move (r x y : κ → ℚ) (t : ℚ) :
    value r (fun j => x j + t*y j) = value r x + t*value r y := by
  unfold value
  rw [mul_sum, ← sum_add_distrib]
  exact sum_congr rfl (fun j _ => by ring)

theorem value_neg (r y : κ → ℚ) : value r (-y) = -value r y := by
  simp [value, sum_neg_distrib]

theorem value_sub (r x y : κ → ℚ) : value r (x-y) = value r x - value r y := by
  simp [value, mul_sub, sum_sub_distrib]

/-- Every nonzero ray eventually exits the unit box. -/
theorem declining_row (A : ι → κ → ℚ) (b : ι → ℚ)
    (box : ∀ x, feasible A b x → ∀ j, 0 ≤ x j ∧ x j ≤ 1)
    (x y : κ → ℚ) (hx : feasible A b x) (hy : y ≠ 0) :
    ∃ i, value (A i) y < 0 := by
  by_contra! h
  have along (t : ℚ) (ht : 0 ≤ t) : feasible A b (fun j => x j + t*y j) := by
    intro i
    rw [value_move]
    exact (hx i).trans (le_add_of_nonneg_right (mul_nonneg ht (h i)))
  have hne : ∃ j, y j ≠ 0 := by
    by_contra! hall
    exact hy (funext hall)
  obtain ⟨j,hj⟩ := hne
  have h0 := box x hx j
  rcases lt_or_gt_of_ne hj with hn | hp
  · have h' := (box _ (along (-2 / y j) (div_nonneg_of_nonpos (by norm_num) hn.le)) j).1
    rw [div_mul_cancel₀ _ hj] at h'
    linarith
  · have h' := (box _ (along (2 / y j) (div_nonneg (by norm_num) hp.le)) j).2
    rw [div_mul_cancel₀ _ hj] at h'
    linarith

/-- A direction compatible with the tight rows reaches a new constraint
after a strictly positive rational step. -/
theorem boundary_step (A : ι → κ → ℚ) (b : ι → ℚ)
    (box : ∀ x, feasible A b x → ∀ j, 0 ≤ x j ∧ x j ≤ 1)
    (x y : κ → ℚ) (hx : feasible A b x) (hy : y ≠ 0)
    (ok : ∀ i, b i = value (A i) x → 0 ≤ value (A i) y) :
    ∃ t : ℚ, 0 < t ∧ feasible A b (fun j => x j + t*y j) ∧
      ∃ i, b i = value (A i) (fun j => x j + t*y j) ∧ b i ≠ value (A i) x := by
  let rows := univ.filter (fun i => value (A i) y < 0)
  have ne : rows.Nonempty := by
    obtain ⟨i, hi⟩ := declining_row A b box x y hx hy
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  let step := fun i => (value (A i) x - b i) / (-value (A i) y)
  obtain ⟨r,hr,hmin⟩ := exists_min_image rows step ne
  have neg := (mem_filter.mp hr).2
  have gap : b r < value (A r) x := lt_of_le_of_ne (hx r)
    (fun eq => (not_le.mpr neg) (ok r eq))
  have pos : 0 < step r := div_pos (sub_pos.mpr gap) (neg_pos.mpr neg)
  refine ⟨step r,pos,?_,r,?_,gap.ne⟩
  · intro i
    rw [value_move]
    by_cases hn : value (A i) y < 0
    · have le := hmin i (mem_filter.mpr ⟨mem_univ _, hn⟩)
      have hmul : step r * (-value (A i) y) ≤ value (A i) x - b i :=
        (le_div_iff₀ (neg_pos.mpr hn)).mp le
      linarith
    · exact (hx i).trans (le_add_of_nonneg_right (mul_nonneg pos.le (le_of_not_gt hn)))
  · rw [value_move]
    have eq : step r * (-value (A r) y) = value (A r) x - b r :=
      div_mul_cancel₀ _ (neg_pos.mpr neg).ne'
    linarith

/-- Every feasible point admits a vertex at no greater cost.
We maximize the number of tight constraints among such points. -/
theorem dominate (A : ι → κ → ℚ) (b : ι → ℚ) (c : κ → ℚ)
    (box : ∀ x, feasible A b x → ∀ j, 0 ≤ x j ∧ x j ≤ 1)
    (u : κ → ℚ) (hu : feasible A b u) :
    ∃ x, feasible A b x ∧ uniqueDir A b x ∧ value c x ≤ value c u := by
  classical
  let options := (univ : Finset (Finset ι)).filter
    (fun s => ∃ x, feasible A b x ∧ value c x ≤ value c u ∧ active A b x = s)
  have ne : options.Nonempty :=
    ⟨active A b u, mem_filter.mpr ⟨mem_univ _,u,hu,le_rfl,rfl⟩⟩
  obtain ⟨s,hs,hmax⟩ := exists_max_image options Finset.card ne
  obtain ⟨x,hx,cx,rfl⟩ := (mem_filter.mp hs).2
  refine ⟨x,hx,?_,cx⟩
  have impossible (v : κ → ℚ) (hv : v ≠ 0)
      (flat : ∀ i, b i = value (A i) x → value (A i) v = 0)
      (cost : value c v ≤ 0) : False := by
    obtain ⟨t,ht,feas,r,tight,loose⟩ := boundary_step A b box x v hx hv
      (fun i hi => (flat i hi).ge)
    let z := fun j => x j + t*v j
    have better : active A b z ∈ options := by
      have hcost : value c z ≤ value c u := by
        unfold z
        rw [value_move]
        exact (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos ht.le cost)).trans cx
      exact mem_filter.mpr ⟨mem_univ _, z, feas, hcost, rfl⟩
    have sub : active A b x ⊆ active A b z := by
      intro i hi
      rw [active_iff] at hi ⊢
      unfold z
      rw [value_move, flat i hi, mul_zero, add_zero, hi]
    have proper : active A b x ⊂ active A b z :=
      (ssubset_iff_of_subset sub).mpr
        ⟨r, (active_iff A b z r).mpr tight, fun h => loose ((active_iff _ _ _ _).mp h)⟩
    exact (not_lt.mpr (hmax _ better)) (card_lt_card proper)
  intro y hy
  by_contra hne
  rcases le_total (value c y) 0 with h | h
  · exact impossible y hne hy h
  · exact impossible (-y) (neg_ne_zero.mpr hne)
      (fun i hi => by rw [value_neg, hy i hi, neg_zero]) (by rw [value_neg]; exact neg_nonpos.mpr h)

/-- A vertex is uniquely determined by the set of its tight row labels. -/
theorem vertex_eq (A : ι → κ → ℚ) (b : ι → ℚ) {x x' : κ → ℚ}
    (vertex : uniqueDir A b x) (same : active A b x = active A b x') : x = x' := by
  refine sub_eq_zero.mp (vertex (x-x') ?_)
  intro i hi
  have hm : i ∈ active A b x' := same ▸ (active_iff _ _ _ _).mpr hi
  have hi' := (active_iff _ _ _ _).mp hm
  rw [value_sub, ← hi, ← hi', sub_self]

end VertexProof

open Finset VertexProof

/-- A rational minimum on a nonempty bounded feasible polytope, with
trivial nullspace for the tight rows and no descending feasible direction. -/
theorem rational_vertex {ι κ : Type} [Fintype ι] [Fintype κ]
    (A : ι → κ → ℚ) (b : ι → ℚ) (c : κ → ℚ)
    (feas : ∃ x : κ → ℚ, ∀ i, b i ≤ ∑ j, A i j * x j)
    (box : ∀ x : κ → ℚ, (∀ i, b i ≤ ∑ j, A i j * x j) → ∀ j, 0 ≤ x j ∧ x j ≤ 1) :
    ∃ x : κ → ℚ, (∀ i, b i ≤ ∑ j, A i j * x j) ∧
      (∀ y : κ → ℚ, (∀ i, b i = ∑ j, A i j * x j → (∑ j, A i j * y j) = 0) → y = 0) ∧
      (∀ y : κ → ℚ, (∀ i, b i = ∑ j, A i j * x j → 0 ≤ ∑ j, A i j * y j) →
        0 ≤ ∑ j, c j * y j) := by
  classical
  let V := {x : κ → ℚ // feasible A b x ∧ uniqueDir A b x}
  let label := fun x : V => active A b x.val
  have inj : Function.Injective label :=
    fun x _ same => Subtype.ext (vertex_eq A b x.property.2 same)
  letI : Fintype V := Fintype.ofInjective label inj
  obtain ⟨u,hu⟩ := feas
  obtain ⟨x,hx,vx,_⟩ := dominate A b c box u hu
  have ne : (univ : Finset V).Nonempty := ⟨⟨x,hx,vx⟩, mem_univ _⟩
  obtain ⟨v,_,best⟩ := exists_min_image univ (fun w : V => value c w.val) ne
  refine ⟨v.val, v.property.1, v.property.2, ?_⟩
  intro y hy
  change 0 ≤ value c y
  by_contra! h
  have nonzero : y ≠ 0 := by
    intro hz
    simp [value, hz] at h
  obtain ⟨t,ht,step,_⟩ := boundary_step A b box v.val y v.property.1 nonzero hy
  obtain ⟨z,hz,vz,cost⟩ := dominate A b c box _ step
  have cmp : value c v.val ≤ value c z := best ⟨z,hz,vz⟩ (mem_univ _)
  rw [value_move] at cost
  exact (not_lt.mpr (cmp.trans cost)) (add_lt_of_neg_right _ (mul_neg_of_pos_of_neg ht h))

#print axioms rational_vertex
end Erdos708.IntegralBound

/-! ## Rational Farkas -/

/-!
Rational Farkas lemma by finite Fourier–Motzkin elimination. A row
stores its nonnegative multipliers on the original inequalities.
Eliminating a column replaces each pair of opposite signs by a row
with zero there. The marked row is required to have value at least one.
-/
namespace Erdos708.IntegralBound
open Finset

namespace RationalFarkas

/-- Restore an eliminated coordinate by choosing an endpoint of its interval. -/
private theorem endpoint {α : Type} (T : Finset α) (a s : α → ℚ)
    (zero : ∀ w ∈ T, a w = 0 → 0 ≤ s w)
    (pair : ∀ u ∈ T, ∀ v ∈ T, 0 < a u → a v < 0 →
      0 ≤ -a v * s u + a u * s v) :
    ∃ x : ℚ, ∀ w ∈ T, 0 ≤ s w + x * a w := by
  let f := fun w => -s w / a w
  by_cases low : (T.filter (fun u => 0 < a u)).Nonempty
  · obtain ⟨u,hu,largest⟩ := exists_max_image _ f low
    obtain ⟨ut,up⟩ := mem_filter.mp hu
    refine ⟨f u, ?_⟩
    intro w wt
    rcases lt_trichotomy (a w) 0 with neg | eq | pos
    · have cancel : f u * a u = -s u := div_mul_cancel₀ _ up.ne'
      apply le_of_mul_le_mul_left _ up
      rw [mul_zero, mul_add, ← mul_assoc, mul_comm (a u) (f u), cancel]
      linarith only [pair u ut w wt up neg]
    · simpa [eq] using zero w wt eq
    · have bound := (div_le_iff₀ pos).mp (largest w (mem_filter.mpr ⟨wt,pos⟩))
      linarith
  have no_pos : ∀ w ∈ T, a w ≤ 0 := fun w hw =>
    le_of_not_gt (fun hp => low ⟨w, mem_filter.mpr ⟨hw,hp⟩⟩)
  by_cases upper : (T.filter (fun v => a v < 0)).Nonempty
  · obtain ⟨v,_,smallest⟩ := exists_min_image _ f upper
    refine ⟨f v, ?_⟩
    intro w wt
    rcases (no_pos w wt).lt_or_eq with neg | eq
    · have bound := (le_div_iff_of_neg neg).mp (smallest w (mem_filter.mpr ⟨wt,neg⟩))
      linarith
    · simpa [eq] using zero w wt eq
  refine ⟨0, ?_⟩
  intro w wt
  have eq := (no_pos w wt).antisymm (le_of_not_gt (fun hn =>
    upper ⟨w,mem_filter.mpr ⟨wt,hn⟩⟩))
  simpa using zero w wt eq

variable {ι κ : Type} [Fintype ι]

private def col (A : ι → κ → ℚ) (j : κ) (w : ι → ℚ) :=
  ∑ i, w i * A i j

private def combine (a : (ι → ℚ) → ℚ) (u v : ι → ℚ) (i : ι) :=
  -a v * u i + a u * v i

private theorem col_combine (A : ι → κ → ℚ) (j : κ)
    (a : (ι → ℚ) → ℚ) (u v : ι → ℚ) :
    col A j (combine a u v) = -a v * col A j u + a u * col A j v := by
  simp only [col, combine, add_mul, mul_assoc, sum_add_distrib, mul_sum]

private def slack (A : ι → κ → ℚ) (k : ι) (S : Finset κ) (y : κ → ℚ) (w : ι → ℚ) :=
  (∑ j ∈ S, y j * col A j w) - w k

private theorem slack_combine (A : ι → κ → ℚ) (k : ι) (S : Finset κ)
    (y : κ → ℚ) (a : (ι → ℚ) → ℚ) (u v : ι → ℚ) :
    slack A k S y (combine a u v) =
      -a v * slack A k S y u + a u * slack A k S y v := by
  unfold slack
  simp only [col_combine, mul_add, mul_left_comm (y _) (-a v),
    mul_left_comm (y _) (a u), sum_add_distrib, ← mul_sum]
  unfold combine
  ring

/-- If no nonnegative combination annihilating the whole matrix
uses the marked row, any finite collection of rows supported on S
admits a common solution on S. -/
private theorem eliminate (A : ι → κ → ℚ) (k : ι)
    (avoid : ∀ w : ι → ℚ, (∀ i, 0 ≤ w i) → (∀ j, col A j w = 0) → w k ≤ 0)
    (S : Finset κ) (T : Finset (ι → ℚ))
    (nonneg : ∀ w ∈ T, ∀ i, 0 ≤ w i)
    (support : ∀ w ∈ T, ∀ j ∉ S, col A j w = 0) :
    ∃ y : κ → ℚ, ∀ w ∈ T, 0 ≤ slack A k S y w := by
  classical
  induction S using Finset.induction_on generalizing T with
  | empty =>
    refine ⟨0, ?_⟩
    intro w hw
    have h := avoid w (nonneg w hw) (fun j => support w hw j (notMem_empty _))
    simpa [slack] using h
  | @insert j S hj ih =>
    let a := col A j
    let Z := T.filter (fun w => a w = 0)
    let P := T.filter (fun w => 0 < a w)
    let N := T.filter (fun w => a w < 0)
    let U := Z ∪ (P ×ˢ N).image (fun uv => combine a uv.1 uv.2)
    have ok : ∀ w ∈ U, (∀ i, 0 ≤ w i) ∧ ∀ l ∉ S, col A l w = 0 := by
      intro w hw
      rcases mem_union.mp hw with hz | hc
      · obtain ⟨wt,eq⟩ := mem_filter.mp hz
        refine ⟨nonneg w wt, ?_⟩
        intro l hl
        by_cases h : l = j
        · subst l
          exact eq
        exact support w wt l (by simp [h,hl])
      obtain ⟨⟨u,v⟩,huv,rfl⟩ := mem_image.mp hc
      obtain ⟨hu,hv⟩ := mem_product.mp huv
      obtain ⟨ut,up⟩ := mem_filter.mp hu
      obtain ⟨vt,vn⟩ := mem_filter.mp hv
      constructor
      · intro i
        exact add_nonneg (mul_nonneg (neg_nonneg.mpr vn.le) (nonneg u ut i))
          (mul_nonneg up.le (nonneg v vt i))
      · intro l hl
        rw [col_combine]
        by_cases h : l = j
        · subst l
          unfold a
          ring
        have miss : l ∉ insert j S := by simp [h,hl]
        rw [support u ut l miss, support v vt l miss, mul_zero, mul_zero, add_zero]
    obtain ⟨y,hy⟩ := ih U (fun w hw => (ok w hw).1) (fun w hw => (ok w hw).2)
    have compatible : ∀ u ∈ T, ∀ v ∈ T, 0 < a u → a v < 0 →
        0 ≤ -a v * slack A k S y u + a u * slack A k S y v := by
      intro u hu v hv up vn
      rw [← slack_combine]
      apply hy
      apply mem_union_right
      exact mem_image.mpr ⟨(u,v),mem_product.mpr
        ⟨mem_filter.mpr ⟨hu,up⟩,mem_filter.mpr ⟨hv,vn⟩⟩,rfl⟩
    obtain ⟨x,hx⟩ := endpoint T a (slack A k S y)
      (fun w hw hz => hy w (mem_union_left _ (mem_filter.mpr ⟨hw,hz⟩))) compatible
    refine ⟨Function.update y j x, ?_⟩
    intro w hw
    have rest : (∑ l ∈ S, Function.update y j x l * col A l w) =
        ∑ l ∈ S, y l * col A l w := by
      apply sum_congr rfl
      intro l hl
      rw [Function.update_of_ne (show l ≠ j from fun h => hj (h ▸ hl))]
    unfold slack
    rw [sum_insert hj, Function.update_self, rest]
    have h := hx w hw
    unfold slack a at h
    linarith only [h]

/-- The alternative with one distinguished strict inequality. -/
private theorem marked [Fintype κ] (A : ι → κ → ℚ) (k : ι)
    (bad : ∀ y : κ → ℚ, (∀ i, 0 ≤ ∑ j, A i j * y j) → (∑ j, A k j * y j) ≤ 0) :
    ∃ w : ι → ℚ, (∀ i, 0 ≤ w i) ∧ (∀ j, col A j w = 0) ∧ 0 < w k := by
  classical
  by_contra fail
  have avoid : ∀ w : ι → ℚ, (∀ i, 0 ≤ w i) → (∀ j, col A j w = 0) → w k ≤ 0 :=
    fun w hw hzero => le_of_not_gt (fun pos => fail ⟨w,hw,hzero,pos⟩)
  let unitRow : ι → ι → ℚ := fun i l => if l = i then 1 else 0
  let T := univ.image unitRow
  have nn : ∀ w ∈ T, ∀ i, 0 ≤ w i := by
    intro w hw i
    obtain ⟨l,_,rfl⟩ := mem_image.mp hw
    unfold unitRow
    split <;> norm_num
  obtain ⟨y,hy⟩ := eliminate A k avoid univ T nn (by simp)
  have bound (i : ι) : unitRow i k ≤ ∑ j, A i j * y j := by
    have h := hy (unitRow i) (mem_image_of_mem _ (mem_univ i))
    have row (j : κ) : col A j (unitRow i) = A i j := by
      simp [col,unitRow,ite_mul]
    unfold slack at h
    simp only [row, mul_comm (y _), sub_nonneg] at h
    exact h
  have nonpos := bad y (fun i => (nn (unitRow i) (mem_image_of_mem _ (mem_univ i)) k).trans
    (bound i))
  have h := (bound k).trans nonpos
  norm_num [unitRow] at h

end RationalFarkas

/-- Rational Farkas lemma in row form. A linear price which is
nonnegative on the feasible cone has nonnegative rational multipliers. -/
theorem rational_farkas {ι κ : Type} [Fintype ι] [Fintype κ]
    (A : ι → κ → ℚ) (c : κ → ℚ)
    (h : ∀ y : κ → ℚ, (∀ i, 0 ≤ ∑ j, A i j * y j) → 0 ≤ ∑ j, c j * y j) :
    ∃ w : ι → ℚ, (∀ i, 0 ≤ w i) ∧ ∀ j, ∑ i, w i * A i j = c j := by
  let B : Option ι → κ → ℚ := fun i => match i with
    | none => fun j => -c j
    | some r => A r
  have bad : ∀ y : κ → ℚ, (∀ i, 0 ≤ ∑ j, B i j * y j) → (∑ j, B none j * y j) ≤ 0 := by
    intro y hy
    have good := h y (fun i => hy (some i))
    simpa only [B, neg_mul, sum_neg_distrib, neg_nonpos] using good
  obtain ⟨w,nn,zero,pos⟩ := RationalFarkas.marked B none bad
  refine ⟨fun i => w (some i) / w none, fun i => div_nonneg (nn _) pos.le, ?_⟩
  intro j
  have hz := zero j
  unfold RationalFarkas.col at hz
  rw [Fintype.sum_option] at hz
  simp only [B] at hz
  simp only [div_mul_eq_mul_div, ← sum_div]
  apply (div_eq_iff pos.ne').mpr
  linarith only [hz]

#print axioms rational_farkas
end Erdos708.IntegralBound

/-! ## Vertex Rank -/

/-! A rational LP vertex has sufficiently many tight valuation rows that
are nonzero on the strictly fractional coordinates. The rounding argument
needs only the cardinality and activity of the selected rows. -/
namespace Erdos708.IntegralBound

theorem vertex_basis (T : Nat) (I ps : List Nat) (ni : I.Nodup) (np : ps.Nodup)
    (x : Nat → ℚ) (null : ∀ y : Nat → ℚ,
      (∀ i, i ∉ I ∨ ¬ (0 < x i ∧ x i < 1) → y i = 0) →
      (∀ p ∈ ps, (I.map (fun i => x i * (valuation p i : ℚ))).sum =
        (T.factorization p : ℚ) →
        (I.map (fun i => y i * (valuation p i : ℚ))).sum = 0) → y = 0) :
    ∃ bs : List Nat, bs.Sublist ps ∧
      bs.length = (I.filter (fun i => decide (0 < x i ∧ x i < 1))).length ∧
      (∀ p ∈ bs, (I.map (fun i => x i * (valuation p i : ℚ))).sum =
        (T.factorization p : ℚ)) ∧
      (∀ p ∈ bs, ∃ i ∈ I, (0 < x i ∧ x i < 1) ∧ 0 < valuation p i) := by
  classical
  let goodRow : Nat → Prop := fun p =>
    (I.map (fun i => x i * (valuation p i : ℚ))).sum = (T.factorization p : ℚ) ∧
    ∃ i ∈ I, (0 < x i ∧ x i < 1) ∧ 0 < valuation p i
  let rows := ps.filter (fun p => decide (goodRow p))
  let frac := I.filter (fun i => decide (0 < x i ∧ x i < 1))
  let F := frac.toFinset
  let R := rows.toFinset
  let fill := fun (u : F → ℚ) (i : Nat) => if hi : i ∈ F then u ⟨i,hi⟩ else 0
  let mat : (F → ℚ) →ₗ[ℚ] (R → ℚ) :=
    { toFun := fun u p => ∑ i ∈ I.toFinset, fill u i * (valuation p.val i : ℚ)
      map_add' := by
        intro u v
        funext p
        simp only [Pi.add_apply, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _
        by_cases hi : i ∈ F <;> simp [fill, hi, add_mul]
      map_smul' := by
        intro c u
        funext p
        simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        by_cases hi : i ∈ F <;> simp [fill, hi, mul_assoc] }
  have support_fill (u : F → ℚ) (i : Nat)
      (hi : i ∉ I ∨ ¬ (0 < x i ∧ x i < 1)) : fill u i = 0 := by
    have h : i ∉ F := by
      simp only [F, frac, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
      tauto
    simp [fill,h]
  have inj : Function.Injective mat := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro u hu
    have zero : fill u = 0 := by
      refine null (fill u) (support_fill u) ?_
      intro p hp tight
      rw [← List.sum_toFinset _ ni]
      by_cases active : ∃ i ∈ I, (0 < x i ∧ x i < 1) ∧ 0 < valuation p i
      · have mem : p ∈ R := List.mem_toFinset.mpr
          (List.mem_filter.mpr ⟨hp, decide_eq_true (show goodRow p from ⟨tight,active⟩)⟩)
        exact congrFun hu ⟨p,mem⟩
      · apply Finset.sum_eq_zero
        intro i hi
        by_cases h : 0 < x i ∧ x i < 1
        · have hv : valuation p i = 0 := Nat.eq_zero_of_not_pos
            (fun hpos => active ⟨i, List.mem_toFinset.mp hi, h, hpos⟩)
          simp [hv]
        · rw [support_fill u i (.inr h), zero_mul]
    funext i
    simpa [fill,i.property] using congrFun zero i.val
  have count := LinearMap.finrank_le_finrank_of_injective inj
  rw [Module.finrank_pi, Module.finrank_pi, Fintype.card_coe, Fintype.card_coe] at count
  have le : frac.length ≤ rows.length := by
    rw [← List.toFinset_card_of_nodup (show frac.Nodup from ni.filter _),
        ← List.toFinset_card_of_nodup (show rows.Nodup from np.filter _)]
    exact count
  have members (p : Nat) (hp : p ∈ rows.take frac.length) : goodRow p :=
    of_decide_eq_true (List.mem_filter.mp ((List.take_sublist _ rows).subset hp)).2
  exact ⟨rows.take frac.length, (List.take_sublist _ rows).trans List.filter_sublist,
    (List.length_take.trans (min_eq_left le)), fun p h => (members p h).1,
    fun p h => (members p h).2⟩

#print axioms vertex_basis
end Erdos708.IntegralBound

/-! ## Rational Scale -/

/-! Simultaneous denominator clearing for the primal and dual data of a rational
vertex. The same scale preserves the fractional set, tight rows and dual value. -/
namespace Erdos708.IntegralBound

def rationalPrice (ps : List Nat) (z : Nat → ℚ) (i : Nat) : ℚ :=
  (ps.map (fun p => (valuation p i : ℚ) * z p)).sum

private theorem clear_prices (qs : List ℚ) :
    ∃ d : ℤ, 0 < d ∧ ∀ q ∈ qs, ∃ k : ℤ, (k : ℚ) = (d : ℚ) * q := by
  induction qs with
  | nil => exact ⟨1, by decide, by simp⟩
  | cons q qs ih =>
    obtain ⟨d,hd,h⟩ := ih
    refine ⟨d * q.den, mul_pos hd (by exact_mod_cast q.den_pos), ?_⟩
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · refine ⟨d * a.num, ?_⟩
      simp only [Int.cast_mul, Int.cast_natCast, mul_assoc, Rat.den_mul_eq_num]
    · obtain ⟨k,hk⟩ := h a ha
      refine ⟨k * q.den, ?_⟩
      rw [Int.cast_mul, Int.cast_mul, hk]
      ring

private theorem rational_scaled_sum (I : List Nat) (d : ℤ) (f : Nat → ℚ) (g : Nat → ℤ)
    (eq : ∀ i ∈ I, (g i : ℚ) = d * f i) :
    (((I.map g).sum : ℤ) : ℚ) = d * (I.map f).sum := by
  induction I with
  | nil => simp
  | cons i I ih =>
    have hi := eq i (by simp)
    have ht := ih fun j hj => eq j (by simp [hj])
    simp only [List.map_cons, List.sum_cons, Int.cast_add, hi, ht, mul_add]

/-- Pass from an arbitrary rational LP certificate to the integer-valued
certificate used by the rounding and residual estimates. -/
theorem rational_scale (T : Nat) (I ps : List Nat) (x z : Nat → ℚ) (bs : List Nat)
    (box : ∀ i ∈ I, 0 ≤ x i ∧ x i ≤ 1)
    (zp : ∀ p ∈ ps, 0 ≤ z p ∧ z p ≤ 1)
    (primal : ∀ p ∈ ps, (T.factorization p : ℚ) ≤
      (I.map (fun i => x i * (valuation p i : ℚ))).sum)
    (sub : bs.Sublist ps)
    (rank : bs.length = (I.filter (fun i => decide (0 < x i ∧ x i < 1))).length)
    (tight : ∀ p ∈ bs, (I.map (fun i => x i * (valuation p i : ℚ))).sum =
      (T.factorization p : ℚ))
    (active : ∀ p ∈ bs, ∃ i ∈ I, (0 < x i ∧ x i < 1) ∧ 0 < valuation p i)
    (slack : ∀ i ∈ I, (0 < x i ∧ x i < 1) → rationalPrice ps z i ≤ 1)
    (dual : (I.map x).sum = rationalPrice ps z T -
      (I.map (fun i => max (rationalPrice ps z i - 1) 0)).sum) :
    Nonempty (ScaledVertex T I ps) := by
  obtain ⟨D,pos,cleared⟩ := clear_prices (I.map x ++ ps.map z)
  choose! num eq using cleared
  have hd : 0 < (D : ℚ) := by exact_mod_cast pos
  let X := fun i => num (x i)
  let Z := fun p => (num (z p)).toNat
  have hx : ∀ i ∈ I, (X i : ℚ) = (D : ℚ) * x i :=
    fun _ hi => eq _ (List.mem_append.mpr (Or.inl (List.mem_map_of_mem hi)))
  have hz : ∀ p ∈ ps, (Z p : ℚ) = (D : ℚ) * z p := by
    intro p hp
    have et := eq (z p) (List.mem_append.mpr (Or.inr (List.mem_map_of_mem hp)))
    have hpos : 0 ≤ (num (z p) : ℚ) := et.symm ▸ mul_nonneg hd.le (zp p hp).1
    have hn : 0 ≤ num (z p) := by exact_mod_cast hpos
    rw [← et, ← Int.toNat_of_nonneg hn, Int.cast_natCast]
  have val (p : Nat) :
      (↑(I.map (fun i => X i * (valuation p i : ℤ))).sum : ℚ) =
        D * (I.map (fun i => x i * (valuation p i : ℚ))).sum := by
    apply rational_scaled_sum
    intro i hi
    simp only [Int.cast_mul, Int.cast_natCast, hx i hi, mul_assoc]
  have price (i : Nat) : (totalPrice ps Z i : ℚ) = (D : ℚ) * rationalPrice ps z i := by
    unfold totalPrice rationalPrice
    apply rational_scaled_sum
    intro p hp
    simp only [Int.cast_mul, Int.cast_natCast, hz p hp, valuation]
    ring
  have frac : fractional D I X = I.filter (fun i => decide (0 < x i ∧ x i < 1)) := by
    apply List.filter_congr
    intro i hi
    rw [Bool.eq_iff_iff, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq,
      decide_eq_true_eq, ← Int.cast_lt (R := ℚ), ← Int.cast_lt (R := ℚ)]
    simp only [Int.cast_zero, hx i hi, mul_pos_iff_of_pos_left hd, mul_lt_iff_lt_one_right hd]
  refine ⟨⟨D, pos, Z, ?_, X, ?_, ?_, bs, sub, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro p hp
    rw [← Int.cast_le (R := ℚ), Int.cast_natCast, hz p hp]
    exact mul_le_of_le_one_right hd.le (zp p hp).2
  · intro i hi
    rw [← Int.cast_le (R := ℚ), ← Int.cast_le (R := ℚ), Int.cast_zero, hx i hi]
    exact ⟨mul_nonneg hd.le (box i hi).1, mul_le_of_le_one_right hd.le (box i hi).2⟩
  · intro p hp
    rw [← Int.cast_le (R := ℚ), val, Int.cast_mul, Int.cast_natCast]
    exact mul_le_mul_of_nonneg_left (primal p hp) hd.le
  · rw [frac, rank]
  · intro p hp
    apply Int.cast_injective (α := ℚ)
    rw [val, tight p hp, Int.cast_mul, Int.cast_natCast]
  · intro p hp
    obtain ⟨i,hi,hf,hv⟩ := active p hp
    rw [frac]
    exact ⟨i,List.mem_filter.mpr ⟨hi,decide_eq_true hf⟩,hv⟩
  · rw [frac]
    intro i hi
    obtain ⟨hi,hf⟩ := List.mem_filter.mp hi
    rw [← Int.cast_le (R := ℚ), price]
    exact mul_le_of_le_one_right hd.le (slack i hi (of_decide_eq_true hf))
  · apply Int.cast_injective (α := ℚ)
    rw [rational_scaled_sum I D x X hx, dual, mul_sub, Int.cast_sub, price]
    congr 1
    symm
    apply rational_scaled_sum
    intro i _
    rw [hinge, Int.cast_max, Int.cast_sub, price, Int.cast_zero,
        mul_max_of_nonneg _ _ hd.le, mul_sub, mul_one, mul_zero]

#print axioms rational_scale
end Erdos708.IntegralBound

/-! ## Vertex Lists -/

/-! A bounded rational solution for the valuation table produces every
field of the scaled vertex used by the integral estimate. -/
namespace Erdos708.IntegralBound

/-- Finite covering LP in table form. The null-direction condition expresses
that the primal point is a vertex after fixing all integral coordinates. -/
def TableSolution : Prop :=
  ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (V : ι → κ → ℕ) (d : ι → ℕ),
    (∀ p, d p ≤ ∑ i, V p i) →
    ∃ x : κ → ℚ, ∃ z : ι → ℚ,
    (∀ i, 0 ≤ x i ∧ x i ≤ 1) ∧
    (∀ p, 0 ≤ z p ∧ z p ≤ 1) ∧
    (∀ p, (d p : ℚ) ≤ ∑ i, x i * (V p i : ℚ)) ∧
    (∀ y : κ → ℚ, (∀ i, ¬ (0 < x i ∧ x i < 1) → y i = 0) →
      (∀ p, (∑ i, x i * (V p i : ℚ)) = (d p : ℚ) →
        (∑ i, y i * (V p i : ℚ)) = 0) → y = 0) ∧
    (∀ i, 0 < x i ∧ x i < 1 → (∑ p, (V p i : ℚ) * z p) ≤ 1) ∧
    (∑ i, x i) = (∑ p, (d p : ℚ) * z p) - ∑ i, max ((∑ p, (V p i : ℚ)*z p) - 1) 0

private theorem table_sum {xs : List Nat} (nd : xs.Nodup)
    (f : xs.toFinset → ℚ) (g : Nat → ℚ) (eq : ∀ i, g i.val = f i) :
    (xs.map g).sum = ∑ i, f i := by
  rw [← List.sum_toFinset _ nd, ← Finset.sum_coe_sort]
  exact Finset.sum_congr rfl (fun i _ => eq i)

/-- Divisibility by the interval product is precisely the required supply
inequality for each of the prime rows. -/
private theorem table_capacity (T : Nat) (I : List Nat) (ni : I.Nodup)
    (ip : ∀ i ∈ I, 0 < i) (tp : 0 < T) (hd : T ∣ product I) (p : Nat) :
    T.factorization p ≤ ∑ i : I.toFinset, valuation p i.val := by
  have nz : ∀ i ∈ I.toFinset, i ≠ 0 := fun i h => (ip i (List.mem_toFinset.mp h)).ne'
  rw [← list_product_eq I ni] at hd
  have hs := (Nat.factorization_le_iff_dvd tp.ne'
    ((Finset.prod_ne_zero_iff (f := fun i => i)).mpr nz)).mpr hd p
  rw [Nat.factorization_prod_apply (g := fun i => i) nz] at hs
  rw [Finset.sum_coe_sort]
  exact hs

private theorem scaled_vertex_of_table (h : TableSolution) (T : Nat) (I ps : List Nat)
    (ni : I.Nodup) (np : ps.Nodup) (ip : ∀ i ∈ I, 0 < i) (tp : 0 < T)
    (hd : T ∣ product I) : Nonempty (ScaledVertex T I ps) := by
  let V : ps.toFinset → I.toFinset → ℕ := fun p i => valuation p.val i.val
  let d : ps.toFinset → ℕ := fun p => T.factorization p.val
  obtain ⟨X,Z,bx,bz,pr,nu,sl,du⟩ := h V d (fun p => table_capacity T I ni ip tp hd p.val)
  let x := fun i => if hi : i ∈ I.toFinset then X ⟨i,hi⟩ else 0
  let z := fun p => if hp : p ∈ ps.toFinset then Z ⟨p,hp⟩ else 0
  have hx (i : I.toFinset) : x i.val = X i := dif_pos i.property
  have hz (p : ps.toFinset) : z p.val = Z p := dif_pos p.property
  have sumX (p : ps.toFinset) :
      (I.map (fun i => x i * (valuation p.val i : ℚ))).sum =
        ∑ i, X i * (V p i : ℚ) :=
    table_sum ni _ _ (fun i => by rw [hx])
  have sumZ (i : Nat) :
      rationalPrice ps z i = ∑ p : ps.toFinset, (valuation p.val i : ℚ) * Z p :=
    table_sum np _ _ (fun p => by rw [hz])
  obtain ⟨bs,sub,rank,tight,active⟩ := vertex_basis T I ps ni np x (by
    intro y supp ker
    have eq : (fun i : I.toFinset => y i.val) = 0 := by
      apply nu
      · intro i hi
        exact supp i.val (Or.inr (by rw [hx]; exact hi))
      · intro p ht
        rw [← table_sum ni _ (fun i => y i * (valuation p.val i : ℚ)) (fun _ => rfl)]
        exact ker p.val (List.mem_toFinset.mp p.property) (by rw [sumX]; exact ht)
    funext i
    by_cases hi : i ∈ I
    · exact congrFun eq ⟨i, List.mem_toFinset.mpr hi⟩
    · exact supp i (Or.inl hi))
  refine rational_scale T I ps x z bs ?_ ?_ ?_ sub rank tight active ?_ ?_
  · intro i hi
    simpa only [x, dif_pos (List.mem_toFinset.mpr hi)] using bx ⟨i,List.mem_toFinset.mpr hi⟩
  · intro p hp
    simpa only [z, dif_pos (List.mem_toFinset.mpr hp)] using bz ⟨p,List.mem_toFinset.mpr hp⟩
  · intro p hp
    let q : ps.toFinset := ⟨p,List.mem_toFinset.mpr hp⟩
    exact le_trans (pr q) (sumX q).symm.le
  · intro i hi hf
    let j : I.toFinset := ⟨i,List.mem_toFinset.mpr hi⟩
    rw [sumZ]
    exact sl j (by rw [← hx]; exact hf)
  · rw [table_sum ni X x hx, sumZ, table_sum ni
      (fun i => max ((∑ p, (V p i : ℚ) * Z p) - 1) 0) _ (fun i => by rw [sumZ])]
    exact du

theorem vertex_from_table (h : TableSolution) : ScaledVertexExistence := by
  intro M start T _ tp hd
  refine scaled_vertex_of_table h T _ _ (List.nodup_range' 1) (Finset.nodup_toList _) ?_ tp hd
  intro i hi
  have := List.mem_range'_1.mp hi
  omega

#print axioms vertex_from_table
end Erdos708.IntegralBound

/-! ## LPTable -/

/-! Finite rational duality for the valuation program with box constraints. -/
namespace Erdos708.IntegralBound
open Finset

private theorem supported_prices {R C : Type} [Fintype R] [Fintype C]
    (A : R → C → ℚ) (b : R → ℚ) (x : C → ℚ)
    (h : ∀ y : C → ℚ, (∀ i, b i = ∑ j, A i j * x j → 0 ≤ ∑ j, A i j * y j) →
      0 ≤ ∑ j, (1 : ℚ) * y j) :
    ∃ w : R → ℚ, (∀ i, 0 ≤ w i) ∧
      (∀ i, w i ≠ 0 → b i = ∑ j, A i j * x j) ∧ (∀ j, ∑ i, w i * A i j = 1) := by
  let act := fun i => b i = ∑ j, A i j * x j
  let B := fun i j => if act i then A i j else 0
  have ray : ∀ y : C → ℚ, (∀ i, 0 ≤ ∑ j, B i j * y j) → 0 ≤ ∑ j, (1 : ℚ) * y j := by
    intro y hy
    apply h
    intro i hi
    have on : act i := hi
    simpa only [B, if_pos on] using hy i
  obtain ⟨w, hw, eq⟩ := rational_farkas B (fun _ => 1) ray
  refine ⟨fun i => if act i then w i else 0, ?_, ?_, ?_⟩
  · intro i
    dsimp only
    split
    · exact hw i
    · exact le_rfl
  · intro i hi
    exact of_not_not (fun off : ¬ act i => hi (if_neg off))
  · intro j
    rw [← eq j]
    refine sum_congr rfl ?_
    intro i _
    by_cases ha : act i <;> simp [B, ha]

variable {P I : Type} [Fintype P] [Fintype I]

private def columnPrice (V : P → I → ℕ) (w : P → ℚ) (i : I) : ℚ :=
  ∑ p, (V p i : ℚ) * w p

omit [Fintype I] in
private theorem cap_column (V : P → I → ℕ) (w : P → ℚ) (hw : ∀ p, 0 ≤ w p) (i : I) :
    min 1 (columnPrice V w i) ≤ columnPrice V (fun p => min 1 (w p)) i ∧
      columnPrice V (fun p => min 1 (w p)) i ≤ columnPrice V w i := by
  constructor
  · by_cases heavy : ∃ p, 0 < V p i ∧ 1 < w p
    · obtain ⟨p, hp, high⟩ := heavy
      apply le_trans (min_le_left _ _)
      have hc := single_le_sum (f := fun q => (V q i : ℚ) * min 1 (w q))
        (fun q _ => mul_nonneg (Nat.cast_nonneg _) (le_min zero_le_one (hw q))) (mem_univ p)
      apply le_trans _ hc
      dsimp only
      rw [min_eq_left high.le, mul_one]
      exact_mod_cast (show 1 ≤ V p i from hp)
    · have eq : columnPrice V (fun p => min 1 (w p)) i = columnPrice V w i := by
        apply sum_congr rfl
        intro p _
        by_cases h : V p i = 0
        · simp [h]
        · dsimp only
          rw [min_eq_right (le_of_not_gt (fun h' => heavy ⟨p,Nat.pos_of_ne_zero h,h'⟩))]
      rw [eq]
      exact min_le_right _ _
  · apply sum_le_sum
    intro p _
    exact mul_le_mul_of_nonneg_left (min_le_right _ _) (Nat.cast_nonneg _)

private theorem dual_value (V : P → I → ℕ) (d : P → ℕ) (x : I → ℚ) (z : P → ℚ)
    (box : ∀ i, 0 ≤ x i ∧ x i ≤ 1)
    (tight : ∀ p, z p ≠ 0 → (d p : ℚ) = ∑ i, x i * (V p i : ℚ))
    (lo : ∀ i, 0 < x i → 1 ≤ columnPrice V z i)
    (hi : ∀ i, x i < 1 → columnPrice V z i ≤ 1) :
    (∑ i, x i) = (∑ p, (d p : ℚ) * z p) - ∑ i, max (columnPrice V z i - 1) 0 := by
  have eq : (∑ p, (d p : ℚ) * z p) = ∑ i, x i * columnPrice V z i := by
    simp only [columnPrice, mul_sum, ← mul_assoc]
    rw [sum_comm (s := (univ : Finset I))]
    apply sum_congr rfl
    intro p _
    rw [← sum_mul]
    by_cases hp : z p = 0
    · simp [hp]
    rw [tight p hp]
  rw [eq, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  obtain ⟨h0,h1⟩ := box i
  rcases h0.eq_or_lt with h|h
  · rw [max_eq_right (sub_nonpos.mpr (hi i (by linarith))), ← h]
    ring
  rcases h1.eq_or_lt with h'|h'
  · rw [max_eq_left (sub_nonneg.mpr (lo i h)), h']
    ring
  · rw [le_antisymm (hi i h') (lo i h)]
    simp

private def boxRow [DecidableEq I] (V : P → I → ℕ) : P ⊕ I ⊕ I → I → ℚ
  | .inl p, j => V p j
  | .inr (.inl i), j => if i = j then 1 else 0
  | .inr (.inr i), j => if i = j then -1 else 0

private def boxBound (d : P → ℕ) : P ⊕ I ⊕ I → ℚ
  | .inl p => d p
  | .inr (.inl _) => 0
  | .inr (.inr _) => -1

/-- A rational optimal vertex, with dual prices capped at one. -/
theorem solve_table : TableSolution := by
  classical
  intro P I _ _ V d supply
  let A := boxRow V
  let b : P ⊕ I ⊕ I → ℚ := boxBound d
  have val (p : P) (y : I → ℚ) :
      (∑ j, A (.inl p) j * y j) = ∑ j, y j * (V p j : ℚ) := by
    apply sum_congr rfl
    intro j _
    exact mul_comm _ _
  have low (i : I) (y : I → ℚ) : (∑ j, A (.inr (.inl i)) j * y j) = y i := by
    simp [A, boxRow, ite_mul]
  have up (i : I) (y : I → ℚ) : (∑ j, A (.inr (.inr i)) j * y j) = -y i := by
    simp [A, boxRow, ite_mul]
  have feas : ∃ x : I → ℚ, ∀ i, b i ≤ ∑ j, A i j * x j := by
    refine ⟨fun _ => 1, ?_⟩
    rintro (p|i|i)
    · rw [val]
      simp only [b, boxBound, one_mul]
      exact_mod_cast supply p
    · rw [low]
      exact zero_le_one
    · rw [up]
      exact le_rfl
  have box : ∀ x : I → ℚ, (∀ i, b i ≤ ∑ j, A i j * x j) → ∀ j, 0 ≤ x j ∧ x j ≤ 1 := by
    intro x h i
    have hl := h (.inr (.inl i))
    have hu := h (.inr (.inr i))
    rw [low] at hl
    rw [up] at hu
    exact ⟨hl, neg_le_neg_iff.mp hu⟩
  obtain ⟨x, hx, null, opt⟩ := rational_vertex A b (fun _ => 1) feas box
  obtain ⟨w, wn, support, eq⟩ := supported_prices A b x opt
  let u : P → ℚ := fun p => w (.inl p)
  let z : P → ℚ := fun p => min 1 (u p)
  have station (i : I) :
      columnPrice V u i + (w (.inr (.inl i)) + -w (.inr (.inr i))) = 1 := by
    have hi := eq i
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type] at hi
    simp only [A, boxRow, mul_ite, mul_one, mul_zero, mul_neg, sum_ite_eq', mem_univ,
      if_true] at hi
    simpa only [columnPrice, u, mul_comm] using hi
  have lower (i : I) (hi : 0 < x i) : 1 ≤ columnPrice V z i := by
    apply le_trans _ (cap_column V u (fun p => wn (.inl p)) i).1
    apply le_min le_rfl
    have hzero : w (.inr (.inl i)) = 0 := by
      by_contra h
      have h' := support _ h
      rw [low] at h'
      exact hi.ne h'
    linarith [station i, wn (.inr (.inr i))]
  have upper (i : I) (hi : x i < 1) : columnPrice V z i ≤ 1 := by
    apply le_trans (cap_column V u (fun p => wn (.inl p)) i).2
    have hzero : w (.inr (.inr i)) = 0 := by
      by_contra h
      have h' := support _ h
      rw [up] at h'
      exact hi.ne (neg_injective h').symm
    linarith [station i, wn (.inr (.inl i))]
  refine ⟨x,z,box x hx,fun p => ⟨le_min zero_le_one (wn (.inl p)),min_le_left _ _⟩,
    ?_, ?_, fun i hi => upper i hi.2, dual_value V d x z (box x hx) ?_ lower upper⟩
  · intro p
    rw [← val]
    exact hx (.inl p)
  · intro y fixed tight
    apply null y
    rintro (p|i|i) h
    · rw [val] at h ⊢
      exact tight p h.symm
    · rw [low] at h ⊢
      exact fixed i (fun hi => hi.1.ne h)
    · rw [up] at h ⊢
      rw [fixed i (fun hi => hi.2.ne (neg_injective h).symm), neg_zero]
  · intro p hp
    have hp' : w (.inl p) ≠ 0 := by
      intro zero
      exact hp (by simp [z,u,zero])
    rw [← val]
    exact support _ hp'

theorem scaled_vertex_existence : ScaledVertexExistence :=
  vertex_from_table solve_table

#print axioms solve_table
#print axioms scaled_vertex_existence

end Erdos708.IntegralBound
