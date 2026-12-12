import ScaledVertex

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
