import RootRange

/-! Separate prime powers supported outside the rows with at least two prime bases. -/
namespace Erdos708.IntegralBound
open Finset

theorem power_split (A : Finset ℕ) (M : ℕ) (bound : ∀ a ∈ A, 2 ≤ a ∧ a ≤ M) :
    ∃ (L R B : Finset ℕ),
      L ⊆ A ∧ (∀ a ∈ L, a.primeFactors.card ≤ 1) ∧
      (∀ a ∈ L, ∀ b ∈ A \ L, Nat.Coprime a b) ∧
      R ⊆ A ∧ (∀ a ∈ R, 2 ≤ a.primeFactors.card) ∧
      B ⊆ A ∧ (∀ a ∈ B, a.primeFactors.card ≤ 2) ∧
      B.biUnion Nat.primeFactors ⊆ R.biUnion Nat.primeFactors ∧
      3*A.card ≤ (∑ a ∈ A, a.primeFactors.card) + 3*(L.card+B.card) := by
  classical
  let R := A.filter (fun a => 2 ≤ a.primeFactors.card)
  let P := R.biUnion Nat.primeFactors
  let L := A.filter (fun a => a.primeFactors.card ≤ 1 ∧ Disjoint a.primeFactors P)
  let B := A.filter (fun a => a ∉ L ∧ a.primeFactors.card ≤ 2)
  have ls : L ⊆ A := filter_subset _ _
  have bs : B ⊆ A := filter_subset _ _
  have nz (a : ℕ) (ha : a ∈ A) : a ≠ 0 := by have := (bound a ha).1; omega
  -- If a row outside L has only one prime base, membership of any
  -- one of its prime bases in P forces all of them into P.
  have supported (a : ℕ) (ha : a ∈ A) (outside : a ∉ L) : a.primeFactors ⊆ P := by
    intro p hp
    by_cases high : 2 ≤ a.primeFactors.card
    · exact mem_biUnion.mpr ⟨a,mem_filter.mpr ⟨ha,high⟩,hp⟩
    have low : a.primeFactors.card ≤ 1 := by omega
    have meet : ¬Disjoint a.primeFactors P :=
      fun h => outside (mem_filter.mpr ⟨ha,low,h⟩)
    obtain ⟨q,hq,mem⟩ := not_disjoint_iff.mp meet
    rwa [card_le_one.mp low p hp q hq]
  refine ⟨L,R,B,ls,fun _ h => (mem_filter.mp h).2.1,?_,filter_subset _ _,
    fun _ h => (mem_filter.mp h).2,bs,fun _ h => (mem_filter.mp h).2.2,?_,?_⟩
  · intro a ha b hb
    obtain ⟨hb,nb⟩ := mem_sdiff.mp hb
    apply Nat.coprime_of_dvd
    intro p prime pa pb
    exact disjoint_left.mp (mem_filter.mp ha).2.2
      ((Nat.mem_primeFactors_of_ne_zero (nz a (ls ha))).mpr ⟨prime,pa⟩)
      (supported b hb nb ((Nat.mem_primeFactors_of_ne_zero (nz b hb)).mpr ⟨prime,pb⟩))
  · intro p hp
    obtain ⟨a,ha,mem⟩ := mem_biUnion.mp hp
    exact supported a (bs ha) (mem_filter.mp ha).2.1 mem
  · have each (a : ℕ) (ha : a ∈ A) :
        3 ≤ a.primeFactors.card + 3*((if a ∈ L then 1 else 0) + (if a ∈ B then 1 else 0)) := by
      by_cases l : a ∈ L
      · simp only [if_pos l]; omega
      by_cases low : a.primeFactors.card ≤ 2
      · have b : a ∈ B := mem_filter.mpr ⟨ha,l,low⟩
        simp only [if_pos b]; omega
      omega
    have sum := sum_le_sum each
    have l : A.filter (fun a => a ∈ L) = L := by
      ext a
      exact mem_filter.trans ⟨And.right,fun h => ⟨ls h,h⟩⟩
    have b : A.filter (fun a => a ∈ B) = B := by
      ext a
      exact mem_filter.trans ⟨And.right,fun h => ⟨bs h,h⟩⟩
    rw [sum_const, smul_eq_mul, mul_comm A.card, sum_add_distrib, ← mul_sum,
      sum_add_distrib, sum_boole, sum_boole, l, b, Nat.cast_id, Nat.cast_id] at sum
    exact sum

#print axioms power_split
end Erdos708.IntegralBound
