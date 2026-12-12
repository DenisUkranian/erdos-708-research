import RationalVertex
import RationalFarkas
import VertexLists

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
