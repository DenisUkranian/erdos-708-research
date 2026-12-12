import RootRange

/-! Each row in a family of prime powers costs at most one site on
average. When the prime bases of the family are disjoint from those
of all remaining rows, the two covers may overlap freely. -/
namespace Erdos708.IntegralBound
open Finset

theorem isolated_saving (A L : Finset ℕ) (M s : ℕ)
    (bound : ∀ a ∈ A, 2 ≤ a ∧ a ≤ M) (sub : L ⊆ A)
    (low : ∀ a ∈ L, a.primeFactors.card ≤ 1)
    (sep : ∀ a ∈ L, ∀ b ∈ A \ L, Nat.Coprime a b) :
    tau A M s + L.card ≤ 2*A.card := by
  have hL : L ⊆ Ioc 0 M := by
    intro a ha
    obtain ⟨lo,hi⟩ := bound a (sub ha)
    exact mem_Ioc.mpr ⟨by omega,hi⟩
  obtain ⟨C,csub,ccard,_,cdiv⟩ :=
    Erdos708.IntervalLevelCover.coverByDistinctPrimeFactors L s M hL
  have small : C.card ≤ L.card := by
    simpa using ccard.trans (sum_le_sum low)
  have rest : ∃ B ⊆ Ioc s (s+M), B.card ≤ 2*(A \ L).card ∧
      (∏ b ∈ A \ L, b) ∣ (∏ x ∈ B, x) := by
    by_cases empty : A \ L = ∅
    · exact ⟨∅,empty_subset _,by simp,by simp [empty]⟩
    obtain ⟨B,hB,sz,dv⟩ := strict_cover (A \ L) M s
      (card_pos.mpr (nonempty_iff_ne_empty.mpr empty))
      (fun b hb => bound b (mem_sdiff.mp hb).1)
    exact ⟨B,hB,sz.le,dv⟩
  obtain ⟨B,bsub,bcard,bdiv⟩ := rest
  have cop : Nat.Coprime (∏ a ∈ L, a) (∏ b ∈ A \ L, b) :=
    Nat.Coprime.prod_left fun a ha => Nat.Coprime.prod_right (sep a ha)
  have cover : (∏ a ∈ A, a) ∣ (∏ x ∈ B ∪ C, x) := by
    rw [← prod_sdiff sub]
    exact cop.symm.mul_dvd_of_dvd_of_dvd
      (bdiv.trans (prod_dvd_prod_of_subset _ _ _ subset_union_left))
      (cdiv.trans (prod_dvd_prod_of_subset _ _ _ subset_union_right))
  have pay : tau A M s ≤ (B ∪ C).card := Nat.sInf_le (s := coverSizes A M s)
    ⟨B ∪ C,union_subset bsub csub,rfl,cover⟩
  have := card_union_le B C
  have := card_sdiff_add_card_eq_card sub
  omega

#print axioms isolated_saving
end Erdos708.IntegralBound
