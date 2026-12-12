import SPGraph

/-! Edges with an unmarked smaller prime are bounded by the savings
from taking several distinct labels at a single site. -/
namespace Erdos708.IntegralBound.SPGraph
open Finset

variable (G : SPGraph)

private theorem first_count (B : Finset ℕ) (sub : B ⊆ G.A) (p : ℕ) :
    (B.filter (fun a => G.p a = p)).card ≤ G.demand p := by
  have nz : ∀ a ∈ G.A, a ≠ 0 := fun a ha => by have := (G.bound a ha).1; omega
  unfold demand
  rw [Nat.factorization_prod_apply nz,card_filter]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg sub
    (f := fun a => a.factorization p) (fun _ _ _ => Nat.zero_le _))
  apply sum_le_sum
  intro a ha
  split
  · next eq =>
    subst p
    apply ((G.P a (sub ha)).pow_dvd_iff_le_factorization (nz a (sub ha))).mp
    rw [pow_one]
    exact ⟨G.q a, G.row a (sub ha)⟩
  · exact Nat.zero_le _

private theorem only_label {p x : ℕ} (h : p ∈ G.labels x)
    (lo : (G.labels x).card ≤ 1) : p^2 ∈ G.A := by
  have row (a : ℕ) (ha : a ∈ G.rows x) : p^2 ∈ G.A := by
    have hp : G.p a = p := card_le_one.mp lo _ (mem_union_left _ (mem_image_of_mem _ ha)) _ h
    have hq : G.q a = p := card_le_one.mp lo _ (mem_union_right _ (mem_image_of_mem _ ha)) _ h
    have aa := (mem_filter.mp ha).1
    have eq := G.row a aa
    rw [hp,hq,← pow_two] at eq
    exact eq ▸ aa
  rcases mem_union.mp h with mem|mem
  · obtain ⟨a,ha,_⟩ := mem_image.mp mem
    exact row a ha
  · obtain ⟨a,ha,_⟩ := mem_image.mp mem
    exact row a ha

private theorem use_many (K : Finset ℕ) (no : ∀ p ∈ K, p^2 ∉ G.A) :
    (∑ p ∈ K, G.used p) ≤ 2 * G.S := by
  simp only [used,card_filter]
  rw [sum_comm,S,mul_sum]
  apply sum_le_sum
  intro x _
  rw [← card_filter]
  by_cases one : (G.labels x).card ≤ 1
  · have emp : K.filter (fun p => p ∈ G.labels x) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro p hp
      obtain ⟨pk,px⟩ := mem_filter.mp hp
      exact no p pk (G.only_label px one)
    rw [emp,card_empty]
    exact Nat.zero_le _
  · have sub : K.filter (fun p => p ∈ G.labels x) ⊆ G.labels x :=
      fun _ hp => (mem_filter.mp hp).2
    have := card_le_card sub
    omega


theorem bad_card :
    (G.A.filter (fun a => G.p a ≠ G.q a ∧ G.p a ∉ G.T)).card ≤ 4 * G.S := by
  let B := G.A.filter (fun a => G.p a ≠ G.q a ∧ G.p a ∉ G.T)
  let K := B.image G.p
  have unmarked (p : ℕ) (hp : p ∈ K) : p^2 ∉ G.A ∧ G.demand p ≤ 2 * G.used p := by
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hp
    obtain ⟨aa,_,miss⟩ := mem_filter.mp ha
    have prime : G.p a ∈ G.primes := mem_union_left _ (mem_image_of_mem _ aa)
    have sq : (G.p a)^2 ≤ G.M := by
      rw [pow_two]
      apply le_trans (Nat.mul_le_mul_left _ (G.ord a aa))
      rw [← G.row a aa]
      exact (G.bound a aa).2
    have pos : 0 < G.used (G.p a) := by
      have row : a ∈ G.rows (G.f a) := mem_filter.mpr ⟨aa,rfl⟩
      exact card_pos.mpr ⟨G.f a, mem_filter.mpr ⟨mem_image_of_mem _ aa,
        mem_union_left _ (mem_image_of_mem _ row)⟩⟩
    refine ⟨fun h => miss (mem_filter.mpr ⟨prime,.inl h⟩),?_⟩
    by_contra! high
    exact miss (mem_filter.mpr ⟨prime,.inr ⟨sq,by omega⟩⟩)
  have fiber : Set.MapsTo G.p (B : Set ℕ) (K : Set ℕ) :=
    fun _ ha => mem_image_of_mem _ ha
  calc
    B.card = ∑ p ∈ K, (B.filter (fun a => G.p a = p)).card :=
      card_eq_sum_card_fiberwise fiber
    _ ≤ ∑ p ∈ K, 2 * G.used p := sum_le_sum fun p hp =>
      (G.first_count B (filter_subset _ _) p).trans (unmarked p hp).2
    _ = 2 * ∑ p ∈ K, G.used p := (mul_sum _ _ _).symm
    _ ≤ 4 * G.S := by
      have := G.use_many K (fun p hp => (unmarked p hp).1)
      omega

#print axioms bad_card
end Erdos708.IntegralBound.SPGraph
