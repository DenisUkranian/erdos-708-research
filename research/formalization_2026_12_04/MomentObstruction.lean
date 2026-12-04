import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Rat.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-!
# Finite moment obstruction

The laws from the moment-sharpness note are written as expectation operators on
finite masks. The Bernoulli component is a finite sum over the powerset.
-/
namespace Erdos708.MomentObstruction

open Finset
open scoped BigOperators
variable {α : Type*} [DecidableEq α]

def hit (S B : Finset α) : ℚ := if S ⊆ B then 1 else 0

def bernWeight (r : α → ℚ) (U B : Finset α) : ℚ :=
  (∏ i ∈ B, r i) * ∏ i ∈ U \ B, (1 - r i)

def bern (r : α → ℚ) (U : Finset α) (f : Finset α → ℚ) : ℚ :=
  ∑ B ∈ U.powerset, bernWeight r U B * f B

theorem bern_nonneg {r : α → ℚ} {U : Finset α} {f : Finset α → ℚ}
    (hr : ∀ i ∈ U, 0 ≤ r i ∧ r i ≤ 1) (hf : ∀ B ⊆ U, 0 ≤ f B) :
    0 ≤ bern r U f := by
  apply sum_nonneg
  intro B hB
  simp only [mem_powerset] at hB
  apply mul_nonneg _ (hf B hB)
  apply mul_nonneg
  · exact prod_nonneg fun i hi => (hr i (hB hi)).1
  · exact prod_nonneg fun i hi => sub_nonneg.mpr (hr i (mem_sdiff.mp hi).1).2

theorem bern_one (r : α → ℚ) (U : Finset α) :
    bern r U (fun _ => 1) = 1 := by
  simp only [bern, mul_one, bernWeight, ← prod_add, add_sub_cancel]
  simp

theorem sdiff_insert_both (U B : Finset α) (i : α) :
    insert i U \ insert i B = U \ insert i B := by
  ext x
  simp only [mem_sdiff, mem_insert]
  tauto

theorem bern_insert {r : α → ℚ} {U : Finset α} {i : α} (hi : i ∉ U)
    (f : Finset α → ℚ) :
    bern r (insert i U) f =
      (1 - r i) * bern r U f + r i * bern r U (fun B => f (insert i B)) := by
  rw [bern, sum_powerset_insert hi]
  unfold bern
  simp only [mul_sum]
  congr 1
  · apply sum_congr rfl
    intro B hB
    have hiB := notMem_mono (mem_powerset.mp hB) hi
    have hdiff : insert i U \ B = insert i (U \ B) := by
      ext x
      simp only [mem_sdiff, mem_insert]
      by_cases h : x = i <;> simp_all
    have hid : i ∉ U \ B := fun h => hi (mem_sdiff.mp h).1
    simp [bernWeight, hdiff, prod_insert hid]
    ring
  · apply sum_congr rfl
    intro B hB
    have hiB := notMem_mono (mem_powerset.mp hB) hi
    have hdiff : insert i U \ insert i B = U \ B := by
      rw [sdiff_insert_both]
      ext x
      simp only [mem_sdiff, mem_insert]
      by_cases h : x = i <;> simp_all
    simp [bernWeight, hdiff, hiB, prod_insert]
    ring

theorem hit_insert (S B : Finset α) (i : α) :
    hit S (insert i B) = hit (S.erase i) B := by
  simp only [hit, subset_insert_iff]

theorem bern_hit {r : α → ℚ} {U S : Finset α} (hS : S ⊆ U) :
    bern r U (hit S) = ∏ i ∈ S, r i := by
  induction U using Finset.induction_on generalizing S with
  | empty =>
      have : S = ∅ := subset_empty.mp hS
      subst S
      simp [bern, bernWeight, hit]
  | @insert i U hi ih =>
      rw [bern_insert hi]
      by_cases his : i ∈ S
      · have hs : S.erase i ⊆ U := by
          intro a ha
          rcases mem_erase.mp ha with ⟨hai, haS⟩
          exact (mem_insert.mp (hS haS)).resolve_left hai
        have hzero : bern r U (hit S) = 0 := by
          apply sum_eq_zero
          intro B hB
          have hnot : ¬ S ⊆ B := fun h => hi (mem_powerset.mp hB (h his))
          simp [hit, hnot]
        simp_rw [hit_insert]
        rw [hzero, ih hs, ← insert_erase his, prod_insert]
        · simp
        · exact notMem_erase i S
      · have hs : S ⊆ U := by
          intro a ha
          exact (mem_insert.mp (hS ha)).resolve_left (fun e => his (e ▸ ha))
        simp_rw [hit_insert, erase_eq_of_notMem his, ih hs]
        ring

def lambda (r : α → ℚ) (U : Finset α) : ℚ := ∑ i ∈ U, r i

def e₂ (r : α → ℚ) (U : Finset α) : ℚ :=
  (∑ ij ∈ U.offDiag, r ij.1 * r ij.2) / 2

def source (r : α → ℚ) (U : Finset α) (f : Finset α → ℚ) : ℚ :=
  (1 - lambda r U + e₂ r U) * f ∅ +
    (∑ i ∈ U, r i * (1 - lambda r U + r i) * f {i}) +
    (∑ ij ∈ U.offDiag, r ij.1 * r ij.2 * f {ij.1, ij.2}) / 2

def target (r : α → ℚ) (U : Finset α) (δ : ℚ) (f : Finset α → ℚ) : ℚ :=
  (1 - δ^2 - lambda r U * (1 - δ)) * f ∅ +
    (∑ i ∈ U, r i * (1 - δ) * f {i}) +
    δ^2 * bern (fun i => r i / δ) U f


private theorem sum_pair_incidence (U : Finset α) (r : α → ℚ) :
    (∑ ij ∈ U.offDiag, r ij.1 * r ij.2) =
      ∑ i ∈ U, r i * (lambda r U - r i) := by
  have hs : U.offDiag = (U ×ˢ U).filter fun ij => ij.1 ≠ ij.2 := by
    ext ij
    simp only [mem_filter, mem_product, mem_offDiag]
    tauto
  rw [hs, sum_filter, sum_product]
  apply sum_congr rfl
  intro i hi
  rw [← sum_filter]
  have hf : U.filter (fun j => i ≠ j) = U.erase i := by
    ext j
    simp [ne_comm, and_comm]
  rw [hf]
  change (∑ a ∈ U.erase i, r i * r a) = _
  rw [← mul_sum]
  have h := U.sum_erase_add r hi
  unfold lambda
  have he : (∑ j ∈ U.erase i, r j) = (∑ j ∈ U, r j) - r i := by linarith
  rw [he]

omit [DecidableEq α] in
theorem e₂_nonneg {r : α → ℚ} {U : Finset α} (hr : ∀ i ∈ U, 0 ≤ r i) :
    0 ≤ e₂ r U := by
  apply div_nonneg _ (by norm_num)
  apply sum_nonneg
  intro ij h
  exact mul_nonneg (hr _ (mem_offDiag.mp h).1) (hr _ (mem_offDiag.mp h).2.1)

theorem source_nonneg {r : α → ℚ} {U : Finset α}
    (hr : ∀ i ∈ U, 0 ≤ r i) (hl : lambda r U ≤ 1)
    {f : Finset α → ℚ} (hf : ∀ B ⊆ U, 0 ≤ f B) :
    0 ≤ source r U f := by
  unfold source
  have he := e₂_nonneg hr
  apply add_nonneg (add_nonneg _ _) _
  · exact mul_nonneg (by linarith) (hf _ (empty_subset _))
  · apply sum_nonneg
    intro i hi
    refine mul_nonneg (mul_nonneg (hr i hi) (by have := hr i hi; linarith)) ?_
    exact hf _ (singleton_subset_iff.mpr hi)
  · apply div_nonneg _ (by norm_num)
    apply sum_nonneg
    intro ij h
    rcases mem_offDiag.mp h with ⟨hi, hj, _⟩
    refine mul_nonneg (mul_nonneg (hr _ hi) (hr _ hj)) ?_
    exact hf _ (insert_subset hi (singleton_subset_iff.mpr hj))

theorem target_nonneg {r : α → ℚ} {U : Finset α} {δ : ℚ}
    (hr : ∀ i ∈ U, 0 ≤ r i ∧ r i ≤ δ) (hδ : 0 < δ) (hδ₁ : δ ≤ 1)
    (hl : lambda r U ≤ 1) {f : Finset α → ℚ} (hf : ∀ B ⊆ U, 0 ≤ f B) :
    0 ≤ target r U δ f := by
  unfold target
  apply add_nonneg (add_nonneg _ _) _
  · have he : 0 ≤ (1 - δ) * (1 + δ - lambda r U) := by
      exact mul_nonneg (by linarith) (by linarith)
    exact mul_nonneg (by linarith) (hf _ (empty_subset _))
  · apply sum_nonneg
    intro i hi
    exact mul_nonneg (mul_nonneg (hr i hi).1 (by linarith)) (hf _ (singleton_subset_iff.mpr hi))
  · apply mul_nonneg (sq_nonneg δ)
    apply bern_nonneg _ hf
    intro i hi
    exact ⟨div_nonneg (hr i hi).1 hδ.le, (div_le_one hδ).2 (hr i hi).2⟩

theorem source_one (r : α → ℚ) (U : Finset α) :
    source r U (fun _ => 1) = 1 := by
  have hf : (∑ i ∈ U, r i * (1 - lambda r U + r i)) +
      (∑ i ∈ U, r i * (lambda r U - r i)) = lambda r U := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    ring
  simp only [source, mul_one]
  unfold e₂
  rw [sum_pair_incidence]
  linarith

theorem target_one (r : α → ℚ) (U : Finset α) (δ : ℚ) :
    target r U δ (fun _ => 1) = 1 := by
  simp only [target, mul_one, bern_one, ← sum_mul, lambda]
  ring


private theorem sum_offDiag_first (r : α → ℚ) (U : Finset α)
    {i : α} (hi : i ∈ U) :
    (∑ ij ∈ U.offDiag, if ij.1 = i then r ij.1 * r ij.2 else 0) =
      r i * (lambda r U - r i) := by
  have hs : U.offDiag.filter (fun ij => ij.1 = i) = {i} ×ˢ U.erase i := by
    ext ij
    simp only [mem_filter, mem_offDiag, mem_product, mem_singleton, mem_erase]
    grind
  rw [← sum_filter, hs, sum_product, sum_singleton]
  change (∑ j ∈ U.erase i, r i * r j) = _
  rw [← mul_sum]
  have h := U.sum_erase_add r hi
  unfold lambda
  have he : (∑ j ∈ U.erase i, r j) = (∑ j ∈ U, r j) - r i := by linarith
  rw [he]

private theorem sum_offDiag_second (r : α → ℚ) (U : Finset α)
    {i : α} (hi : i ∈ U) :
    (∑ ij ∈ U.offDiag, if ij.2 = i then r ij.1 * r ij.2 else 0) =
      r i * (lambda r U - r i) := by
  have hs : U.offDiag.filter (fun ij => ij.2 = i) = U.erase i ×ˢ {i} := by
    ext ij
    simp only [mem_filter, mem_offDiag, mem_product, mem_singleton, mem_erase]
    grind
  rw [← sum_filter, hs, sum_product]
  simp only [sum_singleton, ← sum_mul]
  have h := U.sum_erase_add r hi
  unfold lambda
  have he : (∑ j ∈ U.erase i, r j) = (∑ j ∈ U, r j) - r i := by linarith
  rw [he, mul_comm]

theorem source_single (r : α → ℚ) (U : Finset α) {i : α} (hi : i ∈ U) :
    source r U (hit {i}) = r i := by
  have hs : (∑ j ∈ U, r j * (1 - lambda r U + r j) * hit {i} {j}) =
      r i * (1 - lambda r U + r i) := by
    simp [hit, hi, mul_ite]
  have hp : (∑ ij ∈ U.offDiag, r ij.1 * r ij.2 * hit {i} {ij.1, ij.2}) =
      r i * (lambda r U - r i) + r i * (lambda r U - r i) := by
    have hsum :
        (∑ ij ∈ U.offDiag, r ij.1 * r ij.2 * hit {i} {ij.1, ij.2}) =
          (∑ ij ∈ U.offDiag, if ij.1 = i then r ij.1 * r ij.2 else 0) +
            (∑ ij ∈ U.offDiag, if ij.2 = i then r ij.1 * r ij.2 else 0) := by
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro ij hij
      have hne := (mem_offDiag.mp hij).2.2
      by_cases ha : ij.1 = i <;> by_cases hb : ij.2 = i
      · exact (hne (ha.trans hb.symm)).elim
      · simp [hit, ha, hb]
      · simp [hit, ha, hb]
      · simp [hit, ha, hb, Ne.symm ha, Ne.symm hb]
    rw [hsum, sum_offDiag_first r U hi, sum_offDiag_second r U hi]
  have hz : hit {i} ∅ = 0 := by simp [hit]
  rw [source, hs, hp, hz]
  ring

theorem target_single (r : α → ℚ) (U : Finset α) {δ : ℚ} (_hδ : δ ≠ 0)
    {i : α} (hi : i ∈ U) :
    target r U δ (hit {i}) = r i := by
  have hs : (∑ j ∈ U, r j * (1 - δ) * hit {i} {j}) = r i * (1 - δ) := by
    simp [hit, hi, mul_ite]
  have hz : hit {i} ∅ = 0 := by simp [hit]
  rw [target, hs, hz, bern_hit (singleton_subset_iff.mpr hi), prod_singleton]
  field_simp
  ring

private theorem pair_hit_pair_iff {i j a b : α} (hij : i ≠ j) :
    ({i, j} : Finset α) ⊆ {a, b} ↔ (i = a ∧ j = b) ∨ (i = b ∧ j = a) := by
  simp only [insert_subset_iff, singleton_subset_iff, mem_insert, mem_singleton]
  grind

theorem source_pair (r : α → ℚ) (U : Finset α) {i j : α}
    (hi : i ∈ U) (hj : j ∈ U) (hij : i ≠ j) :
    source r U (hit {i, j}) = r i * r j := by
  have hzero (a : α) : hit {i, j} {a} = 0 := by
    have h : ¬ ({i, j} : Finset α) ⊆ {a} := by
      simp only [insert_subset_iff, singleton_subset_iff, mem_singleton]
      grind
    simp [hit, h]
  have hs : (∑ ij ∈ U.offDiag, r ij.1 * r ij.2 * hit {i, j} {ij.1, ij.2}) =
      (∑ ij ∈ U.offDiag, ((if ij = (i,j) then r i * r j else 0) +
          (if ij = (j,i) then r j * r i else 0))) := by
    apply sum_congr rfl
    intro ij hij'
    rcases ij with ⟨a,b⟩
    by_cases h₁ : (a,b) = (i,j) <;> by_cases h₂ : (a,b) = (j,i)
    · exact (hij (congrArg Prod.fst (h₁.symm.trans h₂))).elim
    · rw [h₁]
      simp [hit, hij, Ne.symm hij]
    · rw [h₂]
      simp [hit, hij, Ne.symm hij, pair_hit_pair_iff hij]
    · have hab : ¬ ({i,j} : Finset α) ⊆ {a,b} := by
        rw [pair_hit_pair_iff hij]
        grind
      simp [hit, hab, h₁, h₂]
  have hz : hit {i,j} ∅ = 0 := by simp [hit]
  rw [source, hz, hs, sum_add_distrib]
  simp [hzero, mem_offDiag, hi, hj, hij, Ne.symm hij]
  ring

theorem target_pair (r : α → ℚ) (U : Finset α) {δ : ℚ} (hδ : δ ≠ 0)
    {i j : α} (hi : i ∈ U) (hj : j ∈ U) (hij : i ≠ j) :
    target r U δ (hit {i, j}) = r i * r j := by
  have hzero (a : α) : hit {i, j} {a} = 0 := by
    have h : ¬ ({i, j} : Finset α) ⊆ {a} := by
      simp only [insert_subset_iff, singleton_subset_iff, mem_singleton]
      grind
    simp [hit, h]
  have hz : hit {i,j} ∅ = 0 := by simp [hit]
  have hsub : ({i,j} : Finset α) ⊆ U := insert_subset hi (singleton_subset_iff.mpr hj)
  rw [target, hz, bern_hit hsub, prod_pair hij]
  simp [hzero]
  field_simp

/-- All compatible (rank at most two) moments of both laws factor. -/
theorem compatible_moments (r : α → ℚ) (U S : Finset α) (hS : S ⊆ U)
    (hk : S.card ≤ 2) {δ : ℚ} (hδ : δ ≠ 0) :
    (source r U (hit S) = ∏ i ∈ S, r i) ∧
      (target r U δ (hit S) = ∏ i ∈ S, r i) := by
  have ht : S.card = 0 ∨ S.card = 1 ∨ S.card = 2 := by omega
  rcases ht with h | h | h
  · have he := card_eq_zero.mp h
    subst S
    have he : hit (∅ : Finset α) = fun _ => 1 := by funext B; simp [hit]
    simp [he, source_one, target_one]
  · obtain ⟨i, rfl⟩ := card_eq_one.mp h
    have hi := hS (mem_singleton_self i)
    simp [source_single r U hi, target_single r U hδ hi]
  · obtain ⟨i, j, hij, rfl⟩ := card_eq_two.mp h
    have hi := hS (mem_insert_self i _)
    have hj := hS (mem_insert_of_mem (mem_singleton_self j))
    simp [source_pair r U hi hj hij, target_pair r U hδ hi hj hij, prod_pair hij]


theorem source_eq_zero_above_rank_two (r : α → ℚ) (U : Finset α)
    (f : Finset α → ℚ) (hf : ∀ B, B.card ≤ 2 → f B = 0) :
    source r U f = 0 := by
  unfold source
  have hsum : (∑ ij ∈ U.offDiag, r ij.1 * r ij.2 * f {ij.1, ij.2}) = 0 := by
    apply sum_eq_zero
    intro ij hij
    have hc : ({ij.1, ij.2} : Finset α).card = 2 := card_pair (mem_offDiag.mp hij).2.2
    rw [hf _ hc.le, mul_zero]
  simp [hf ∅ (by simp), hf {_} (by simp), hsum]

private theorem card_eq_sum_hit {U B : Finset α} (hB : B ⊆ U) :
    (B.card : ℚ) = ∑ i ∈ U, hit {i} B := by
  have hf : U.filter (fun i => i ∈ B) = B := by
    ext i
    simp only [mem_filter]
    exact ⟨And.right, fun hi => ⟨hB hi, hi⟩⟩
  simp only [hit, singleton_subset_iff, ← sum_filter]
  rw [hf]
  simp

theorem bern_card (r : α → ℚ) (U : Finset α) :
    bern r U (fun B => (B.card : ℚ)) = lambda r U := by
  calc
    _ = ∑ B ∈ U.powerset, ∑ i ∈ U, bernWeight r U B * hit {i} B := by
      unfold bern
      apply sum_congr rfl
      intro B hB
      change bernWeight r U B * (B.card : ℚ) = _
      rw [card_eq_sum_hit (mem_powerset.mp hB), mul_sum]
    _ = _ := by
      rw [sum_comm]
      unfold lambda
      apply sum_congr rfl
      intro i hi
      simpa only [bern, prod_singleton] using
        (bern_hit (r := r) (singleton_subset_iff.mpr hi))

def hinge (d c : ℚ) (B : Finset α) : ℚ := max (d * ((B.card : ℚ) - c)) 0

theorem source_hinge (r : α → ℚ) (U : Finset α)
    {d ε : ℚ} (hd : 0 ≤ d) (hε : 0 ≤ ε) (hε₁ : ε ≤ 1) :
    source r U (hinge d (2 - ε)) = ε * d * e₂ r U := by
  have he : hinge d (2 - ε) (∅ : Finset α) = 0 := by
    unfold hinge
    simp only [card_empty, Nat.cast_zero]
    exact max_eq_right (mul_nonpos_of_nonneg_of_nonpos hd (by linarith))
  have hs (i : α) : hinge d (2 - ε) ({i} : Finset α) = 0 := by
    unfold hinge
    simp only [card_singleton, Nat.cast_one]
    exact max_eq_right (mul_nonpos_of_nonneg_of_nonpos hd (by linarith))
  have hp : (∑ ij ∈ U.offDiag, r ij.1 * r ij.2 * hinge d (2 - ε) {ij.1, ij.2}) =
      (∑ ij ∈ U.offDiag, r ij.1 * r ij.2) * (ε*d) := by
    rw [sum_mul]
    apply sum_congr rfl
    intro ij hij
    have hc : ({ij.1, ij.2} : Finset α).card = 2 := card_pair (mem_offDiag.mp hij).2.2
    simp only [hinge, hc, Nat.cast_ofNat]
    have hpos : 0 ≤ d * (2 - (2-ε)) := mul_nonneg hd (by linarith)
    rw [max_eq_left hpos]
    ring
  simp only [source, he, mul_zero, hs, sum_const_zero, add_zero, zero_add, hp, e₂]
  ring

theorem target_hinge_le (r : α → ℚ) (U : Finset α) {δ d : ℚ}
    (hδ : 0 < δ) (hd : 0 ≤ d) (hr : ∀ i ∈ U, 0 ≤ r i ∧ r i ≤ δ) :
    target r U δ (hinge d 1) ≤ d * δ * lambda r U := by
  have he : hinge d 1 (∅ : Finset α) = 0 := by
    simp [hinge, max_eq_right (neg_nonpos.mpr hd)]
  have hs (i : α) : hinge d 1 ({i} : Finset α) = 0 := by simp [hinge]
  simp only [target, he, mul_zero, hs, sum_const_zero, add_zero, zero_add]
  have hbc :
      bern (fun i => r i / δ) U (hinge d 1) ≤
        d * bern (fun i => r i / δ) U (fun B => (B.card : ℚ)) := by
    simp only [bern, mul_sum]
    apply sum_le_sum
    intro B hB
    have hw : 0 ≤ bernWeight (fun i => r i / δ) U B := by
      apply mul_nonneg
      · apply prod_nonneg
        intro i hi
        exact div_nonneg (hr i (mem_powerset.mp hB hi)).1 hδ.le
      · apply prod_nonneg
        intro i hi
        exact sub_nonneg.mpr ((div_le_one hδ).2 (hr i (mem_sdiff.mp hi).1).2)
    rw [mul_left_comm d]
    apply mul_le_mul_of_nonneg_left _ hw
    apply max_le
    · exact mul_le_mul_of_nonneg_left (by linarith) hd
    · positivity
  calc
    _ ≤ δ^2 * (d * bern (fun i => r i / δ) U (fun B => (B.card : ℚ))) :=
      mul_le_mul_of_nonneg_left hbc (sq_nonneg δ)
    _ = _ := by
      rw [bern_card]
      simp only [lambda, div_eq_mul_inv, ← sum_mul]
      field_simp

/-- A strict violation of a proposed improved factor, with equal compatible moments. -/
theorem sharpened_hinge_fails (r : α → ℚ) (U : Finset α) {δ d ε : ℚ}
    (hδ : 0 < δ) (hd : 0 < d) (hr : ∀ i ∈ U, 0 ≤ r i ∧ r i ≤ δ)
    (hε : 0 ≤ ε) (hε₁ : ε ≤ 1)
    (hgap : δ * lambda r U < ε * e₂ r U) :
    target r U δ (hinge d 1) < source r U (hinge d (2 - ε)) := by
  apply lt_of_le_of_lt (target_hinge_le r U hδ hd.le hr)
  rw [source_hinge r U hd.le hε hε₁]
  have hh := mul_lt_mul_of_pos_left hgap hd
  calc
    _ = d * (δ * lambda r U) := by ring
    _ < d * (ε * e₂ r U) := hh
    _ = _ := by ring


private def uniformPrice (N : ℕ) (_ : Fin N) : ℚ := 1/(N : ℚ)

private theorem lambda_uniform {N : ℕ} (hN : 0 < N) :
    lambda (uniformPrice N) (univ : Finset (Fin N)) = 1 := by
  unfold lambda uniformPrice
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h : (N : ℚ) ≠ 0 := by exact_mod_cast hN.ne'
  field_simp

private theorem e₂_uniform {N : ℕ} (hN : 0 < N) :
    e₂ (uniformPrice N) (univ : Finset (Fin N)) = ((N : ℚ) - 1)/(2 * (N : ℚ)) := by
  unfold e₂ uniformPrice
  simp only [sum_const, offDiag_card, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hsub : N ≤ N * N := by nlinarith
  have hn : (N : ℚ) ≠ 0 := by exact_mod_cast hN.ne'
  rw [Nat.cast_sub hsub, Nat.cast_mul]
  field_simp

/-- No constant improvement on factor two follows from compatible moments alone. -/
theorem no_improvement {ε d : ℚ} (hε : 0 < ε) (hε₁ : ε ≤ 1) (hd : 0 < d) :
    ∃ (N : ℕ) (r : Fin N → ℚ) (δ : ℚ),
      0 < δ ∧ δ ≤ 1 ∧ (∀ i, 0 ≤ r i ∧ r i ≤ δ) ∧ lambda r univ ≤ 1 ∧
      source r univ (fun _ => 1) = 1 ∧ target r univ δ (fun _ => 1) = 1 ∧
      (∀ S : Finset (Fin N), S.card ≤ 2 →
        source r univ (hit S) = ∏ i ∈ S, r i ∧
        target r univ δ (hit S) = ∏ i ∈ S, r i) ∧
      target r univ δ (hinge d 1) < source r univ (hinge d (2 - ε)) := by
  obtain ⟨N, hN⟩ := exists_nat_gt (1 + 2 / ε : ℚ)
  have ha : (1 : ℚ) < (N : ℚ) := by linarith [show (0 : ℚ) < 2 / ε by positivity]
  have hNnat : 0 < N := by
    have hp : (0 : ℚ) < (N : ℚ) := by linarith
    exact_mod_cast hp
  have hp : 0 < 1/(N : ℚ) := by positivity
  have hb : 1/(N : ℚ) ≤ 1 := (div_le_one (by positivity)).mpr ha.le
  refine ⟨N, uniformPrice N, 1/(N : ℚ), hp, hb, (fun _ => ⟨hp.le, le_rfl⟩),
    (lambda_uniform hNnat).le, source_one _ _, target_one _ _ _, ?_, ?_⟩
  · intro S hS
    exact compatible_moments _ _ _ (subset_univ S) hS hp.ne'
  · apply sharpened_hinge_fails _ _ hp hd (fun _ _ => ⟨hp.le, le_rfl⟩) hε.le hε₁
    change 1/(N : ℚ) * lambda (uniformPrice N) univ < ε * e₂ (uniformPrice N) univ
    rw [lambda_uniform hNnat, e₂_uniform hNnat, mul_one]
    have hsub : (2 : ℚ) / ε < (N : ℚ) - 1 := by linarith only [hN]
    have hmul : (2 : ℚ) < ((N : ℚ) - 1) * ε := (div_lt_iff₀ hε).mp hsub
    have hpos : 0 < (N : ℚ) := by positivity
    rw [← mul_div_assoc]
    apply (lt_div_iff₀ (mul_pos (by norm_num : (0 : ℚ) < 2) hpos)).mpr ?_
    field_simp
    linarith

private theorem source_congr_rank (r : α → ℚ) (U : Finset α) {f g : Finset α → ℚ}
    (hfg : ∀ B, B.card ≤ 2 → f B = g B) :
    source r U f = source r U g := by
  unfold source
  congr 2
  · rw [hfg ∅ (by simp)]
  · apply sum_congr rfl
    intro i hi
    rw [hfg {i} (by simp)]
  · apply sum_congr rfl
    intro ij hij
    have hc : ({ij.1, ij.2} : Finset α).card = 2 := card_pair (mem_offDiag.mp hij).2.2
    rw [hfg _ hc.le]

private theorem source_rank_order {r : α → ℚ} {U : Finset α}
    (hr : ∀ i ∈ U, 0 ≤ r i) (hl : lambda r U ≤ 1)
    {f g : Finset α → ℚ} (hfg : ∀ B, B.card ≤ 2 → f B ≤ g B) :
    source r U f ≤ source r U g := by
  have hp : 0 ≤ source r U (fun B => max (g B - f B) 0) :=
    source_nonneg hr hl (fun _ _ => le_max_right _ _)
  have he := source_congr_rank r U
    (f := fun B => max (g B - f B) 0) (g := fun B => g B - f B)
    (fun B h => max_eq_left (sub_nonneg.mpr (hfg B h)))
  rw [he] at hp
  simp only [source, mul_sub, sum_sub_distrib] at hp ⊢
  linarith

private theorem target_order {r : α → ℚ} {U : Finset α} {δ : ℚ}
    (hr : ∀ i ∈ U, 0 ≤ r i ∧ r i ≤ δ) (hδ : 0 < δ) (hδ₁ : δ ≤ 1)
    (hl : lambda r U ≤ 1) {f g : Finset α → ℚ} (hfg : ∀ B ⊆ U, f B ≤ g B) :
    target r U δ f ≤ target r U δ g := by
  have hp : 0 ≤ target r U δ (fun B => g B - f B) :=
    target_nonneg hr hδ hδ₁ hl (fun B h => sub_nonneg.mpr (hfg B h))
  simp only [target, bern, mul_sub, sum_sub_distrib] at hp ⊢
  linarith

def momentPolynomial (terms : Finset (Finset α)) (c : Finset α → ℚ) (B : Finset α) : ℚ :=
  ∑ S ∈ terms, c S * hit S B

private theorem source_add (r : α → ℚ) (U : Finset α) (f g : Finset α → ℚ) :
    source r U (fun B => f B + g B) = source r U f + source r U g := by
  simp only [source, mul_add, sum_add_distrib]
  ring

private theorem target_add (r : α → ℚ) (U : Finset α) (δ : ℚ) (f g : Finset α → ℚ) :
    target r U δ (fun B => f B + g B) = target r U δ f + target r U δ g := by
  simp only [target, bern, mul_add, sum_add_distrib]
  ring

private theorem source_scale (r : α → ℚ) (U : Finset α) (c : ℚ) (f : Finset α → ℚ) :
    source r U (fun B => c * f B) = c * source r U f := by
  have he (a b : ℚ) : a * (c * b) = c * (a * b) := by ring
  simp only [source, he, ← mul_sum]
  ring

private theorem target_scale (r : α → ℚ) (U : Finset α) (δ c : ℚ) (f : Finset α → ℚ) :
    target r U δ (fun B => c * f B) = c * target r U δ f := by
  have he (a b : ℚ) : a * (c * b) = c * (a * b) := by ring
  simp only [target, bern, he, ← mul_sum]
  ring

private theorem source_poly_eval (r : α → ℚ) (U : Finset α) (terms : Finset (Finset α))
    (c : Finset α → ℚ) :
    source r U (momentPolynomial terms c) = ∑ S ∈ terms, c S * source r U (hit S) := by
  induction terms using Finset.induction_on with
  | empty => simp [momentPolynomial, source]
  | @insert S terms hS ih =>
      have hsum : momentPolynomial (insert S terms) c =
          fun B => c S * hit S B + momentPolynomial terms c B := by
        funext B
        simp [momentPolynomial, sum_insert hS]
      rw [hsum, source_add, source_scale, ih, sum_insert hS]

private theorem target_poly_eval (r : α → ℚ) (U : Finset α) (δ : ℚ)
    (terms : Finset (Finset α)) (c : Finset α → ℚ) :
    target r U δ (momentPolynomial terms c) = ∑ S ∈ terms, c S * target r U δ (hit S) := by
  induction terms using Finset.induction_on with
  | empty => simp [momentPolynomial, target, bern]
  | @insert S terms hS ih =>
      have hsum : momentPolynomial (insert S terms) c =
          fun B => c S * hit S B + momentPolynomial terms c B := by
        funext B
        simp [momentPolynomial, sum_insert hS]
      rw [hsum, target_add, target_scale, ih, sum_insert hS]

/-- For any positive rational improvement, some rank-two instance rules out a
comparison polynomial using only rank-two inclusion monomials. -/
theorem no_compatible_sandwich {ε d : ℚ} (hε : 0 < ε) (hε₁ : ε ≤ 1) (hd : 0 < d) :
    ∃ N : ℕ, ∀ (terms : Finset (Finset (Fin N))) (c : Finset (Fin N) → ℚ),
      (∀ S ∈ terms, S.card ≤ 2) →
      ¬ ((∀ B, B.card ≤ 2 → hinge d (2 - ε) B ≤ momentPolynomial terms c B) ∧
         (∀ B, momentPolynomial terms c B ≤ hinge d 1 B)) := by
  obtain ⟨N, r, δ, hδ, hδ₁, hr, hl, _, _, hmoment, hgap⟩ := no_improvement hε hε₁ hd
  refine ⟨N, fun terms c hterm hbounds => ?_⟩
  have he : source r univ (momentPolynomial terms c) =
      target r univ δ (momentPolynomial terms c) := by
    rw [source_poly_eval, target_poly_eval]
    apply sum_congr rfl
    intro S hS
    obtain ⟨hX, hY⟩ := hmoment S (hterm S hS)
    rw [hX, hY]
  have hsource := source_rank_order (fun i _ => (hr i).1) hl hbounds.1
  have htarget := target_order (fun i _ => hr i) hδ hδ₁ hl (fun B _ => hbounds.2 B)
  exact not_le_of_gt hgap ((hsource.trans_eq he).trans htarget)

section SyntheticTarget

variable {β : Type*} [DecidableEq β]

/-- Target positions are indexed separately from their valuation coordinates. -/
def supplies (P : Finset α) (w : β → α → ℕ) (S : Finset β) (d : α → ℕ) : Prop :=
  ∀ p ∈ P, d p ≤ ∑ b ∈ S, w b p

def totalDemand (P : Finset α) (d : α → ℕ) : ℕ := ∑ p ∈ P, d p

def rowLoad (P : Finset α) (w : β → α → ℕ) (b : β) : ℕ :=
  ∑ p ∈ P, w b p

def totalExcess (P : Finset α) (w : β → α → ℕ) (T : Finset β) : ℕ :=
  ∑ b ∈ T, (rowLoad P w b - 1)

/-- The total amount by which the column counts exceed their prescribed caps. -/
def columnOverage (P : Finset α) (w : β → α → ℕ) (T : Finset β)
    (cap : α → ℕ) : ℕ := ∑ p ∈ P, ((∑ b ∈ T, w b p) - cap p)

omit [DecidableEq α] in
/-- Remove at most one row per unit of overage to enforce all column caps.
The columns can, in particular, record occurrences of pairs of labels. -/
theorem prune_column_overage (P : Finset α) (w : β → α → ℕ)
    (T : Finset β) (cap : α → ℕ) :
    ∃ S ⊆ T, (∀ p ∈ P, (∑ b ∈ S, w b p) ≤ cap p) ∧
      T.card ≤ S.card + columnOverage P w T cap := by
  suffices h : ∀ n (T : Finset β), columnOverage P w T cap = n →
      ∃ S ⊆ T, (∀ p ∈ P, (∑ b ∈ S, w b p) ≤ cap p) ∧ T.card ≤ S.card + n by
    exact h _ T rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro T hn
    by_cases hz : columnOverage P w T cap = 0
    · have hz' : ∀ p ∈ P, (∑ b ∈ T, w b p) - cap p = 0 :=
        (sum_eq_zero_iff_of_nonneg (by simp)).mp hz
      exact ⟨T, Subset.rfl, fun p hp => by have := hz' p hp; omega, by omega⟩
    · obtain ⟨p, hp, hexcess⟩ := exists_ne_zero_of_sum_ne_zero hz
      have hmass : (∑ b ∈ T, w b p) ≠ 0 := by omega
      obtain ⟨b, hb, hwp⟩ := exists_ne_zero_of_sum_ne_zero hmass
      have hdec : columnOverage P w (T.erase b) cap < n := by
        rw [← hn]
        unfold columnOverage
        apply sum_lt_sum
        · intro q _
          have hq := T.sum_erase_add (fun a => w a q) hb
          omega
        · refine ⟨p, hp, ?_⟩
          have hq := T.sum_erase_add (fun a => w a p) hb
          omega
      obtain ⟨S, hS, hcap, hcard⟩ :=
        ih (columnOverage P w (T.erase b) cap) hdec (T.erase b) rfl
      refine ⟨S, hS.trans (erase_subset _ _), hcap, ?_⟩
      have hcard' := card_erase_add_one hb
      omega

omit [DecidableEq α] in
/-- If each deleted row carries at most `C` incidences, at most `C` times
the number of deletions is lost. -/
theorem incidences_lost_by_pruning {P : Finset α} {w : β → α → ℕ}
    {S T : Finset β} {C : ℕ} (hS : S ⊆ T)
    (hC : ∀ b ∈ T, rowLoad P w b ≤ C) :
    (∑ b ∈ T, rowLoad P w b) ≤
      (∑ b ∈ S, rowLoad P w b) + C * (T.card - S.card) := by
  have hc := card_sdiff_of_subset hS
  have hi : (∑ b ∈ T \ S, rowLoad P w b) ≤ ∑ _b ∈ T \ S, C :=
    sum_le_sum (fun b hb => hC b (mem_sdiff.mp hb).1)
  rw [sum_const, nsmul_eq_mul, hc, mul_comm] at hi
  have hsum := sum_sdiff hS (f := rowLoad P w)
  calc
    (∑ b ∈ T, rowLoad P w b) =
        (∑ b ∈ S, rowLoad P w b) + (∑ b ∈ T \ S, rowLoad P w b) := by
      rw [← hsum, add_comm]
    _ ≤ _ := Nat.add_le_add_left hi _

omit [DecidableEq α] [DecidableEq β] in
/-- At most the full target's total excess can save positions in any cover. -/
theorem cover_lower_bound {P : Finset α} {T S : Finset β} {w : β → α → ℕ}
    {d : α → ℕ} (hS : S ⊆ T) (h : supplies P w S d) :
    totalDemand P d ≤ S.card + totalExcess P w T := by
  have hload : totalDemand P d ≤ ∑ b ∈ S, rowLoad P w b := by
    unfold totalDemand rowLoad
    rw [sum_comm]
    exact sum_le_sum h
  refine hload.trans ?_
  calc
    _ ≤ ∑ b ∈ S, (1 + (rowLoad P w b - 1)) := by
      apply sum_le_sum
      intro b _
      omega
    _ = S.card + totalExcess P w S := by simp [totalExcess, sum_add_distrib]
    _ ≤ S.card + totalExcess P w T := by
      unfold totalExcess
      exact Nat.add_le_add_left (sum_le_sum_of_subset_of_nonneg hS (by simp)) _

omit [DecidableEq α] in
/-- The elementary unit-demand greedy algorithm in the synthetic target. -/
theorem greedy_cover (P : Finset α) (w : β → α → ℕ) (T : Finset β)
    (d : α → ℕ) (hT : supplies P w T d) :
    ∃ S ⊆ T, supplies P w S d ∧ S.card ≤ totalDemand P d := by
  suffices h : ∀ n (d : α → ℕ) (T : Finset β), totalDemand P d = n →
      supplies P w T d → ∃ S ⊆ T, supplies P w S d ∧ S.card ≤ n by
    exact h _ _ _ rfl hT
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro d T hn hT
    by_cases hz : totalDemand P d = 0
    · have hz' : ∀ p ∈ P, d p = 0 :=
        (sum_eq_zero_iff_of_nonneg (by simp)).mp hz
      refine ⟨∅, empty_subset _, fun p hp => ?_, by simp⟩
      simp [hz' p hp]
    · obtain ⟨p, hp, hdp⟩ := exists_ne_zero_of_sum_ne_zero hz
      have hmass : (∑ b ∈ T, w b p) ≠ 0 := by
        have h := hT p hp
        omega
      obtain ⟨b, hb, hwp⟩ := exists_ne_zero_of_sum_ne_zero hmass
      let e : α → ℕ := fun q => d q - w b q
      have hn' : totalDemand P e < n := by
        rw [← hn]
        unfold totalDemand
        apply sum_lt_sum
        · intro q _
          exact Nat.sub_le ..
        · exact ⟨p, hp, by dsimp [e]; omega⟩
      have ht : supplies P w (T.erase b) e := by
        intro q hq
        have hsum := T.sum_erase_add (fun a => w a q) hb
        have hpart := hT q hq
        dsimp [e]
        omega
      obtain ⟨S, hS, hdS, hcard⟩ := ih (totalDemand P e) hn' e (T.erase b) rfl ht
      have hab : b ∉ S := fun hc => (mem_erase.mp (hS hc)).1 rfl
      refine ⟨insert b S, insert_subset hb (hS.trans (erase_subset _ _)), ?_, ?_⟩
      · intro q hq
        rw [sum_insert hab]
        have hv := hdS q hq
        dsimp [e] at hv
        omega
      · rw [card_insert_of_notMem hab]
        omega

omit [DecidableEq α] in
/-- An actual least size exists, with the two finite bounds used in the synthetic example. -/
theorem least_cover_size_between (P : Finset α) (w : β → α → ℕ) (T : Finset β)
    (d : α → ℕ) (hT : supplies P w T d) :
    ∃ S ⊆ T, supplies P w S d ∧
      (∀ R ⊆ T, supplies P w R d → S.card ≤ R.card) ∧
      totalDemand P d - totalExcess P w T ≤ S.card ∧
      S.card ≤ totalDemand P d := by
  classical
  let fam := T.powerset.filter (fun S => supplies P w S d)
  have hf : fam.Nonempty := ⟨T, mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl, hT⟩⟩
  obtain ⟨S, hS, hmin⟩ := exists_min_image fam Finset.card hf
  rcases mem_filter.mp hS with ⟨hsT, hs⟩
  have hsub := mem_powerset.mp hsT
  have hmin' : ∀ R ⊆ T, supplies P w R d → S.card ≤ R.card := fun R hR hr =>
    hmin R (mem_filter.mpr ⟨mem_powerset.mpr hR, hr⟩)
  obtain ⟨R, hR, hr, hrc⟩ := greedy_cover P w T d hT
  refine ⟨S, hsub, hs, hmin', ?_, (hmin' R hR hr).trans hrc⟩
  exact Nat.sub_le_iff_le_add.mpr (cover_lower_bound hsub hs)

end SyntheticTarget

#print axioms compatible_moments
#print axioms no_improvement
#print axioms no_compatible_sandwich
#print axioms source_eq_zero_above_rank_two
#print axioms prune_column_overage
#print axioms incidences_lost_by_pruning
#print axioms least_cover_size_between

end Erdos708.MomentObstruction
