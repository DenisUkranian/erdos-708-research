import Mathlib.Tactic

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
