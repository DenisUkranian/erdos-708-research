import RootConclusion
import SupportCore

/- Standalone cross-check of the proof at 9726e364d0d1a15eb68c1f048c9fec614e08848c. -/
namespace Erdos708.IntegralBound

theorem verifyPrices : Root.PriceEstimates :=
  Root.priceEstimates_of_residual
    (Root.residual_of_sieves Root.short_intervals Root.rough_quotients)

theorem verifyLaw : SquareRootLaw :=
  Root.squareRootLaw_of_estimates verifyPrices

theorem verifyBoth : ∃ K : ℕ, 256 ≤ K ∧ CoreBound K ∧ ResidualBound K := by
  obtain ⟨K,hk,hr⟩ := squareRootLaw_iff_residual.mp verifyLaw
  exact ⟨K,hk,(core_iff_residual K hk).mpr hr,hr⟩

open Finset Erdos708.CoverBudget

/-- The literal exact-size reading already fails on positive intervals at n = 10. -/
theorem noExactTen :
    ¬ ∃ k : ℕ, ∀ A : Finset ℕ, A.card = 10 → (∀ a ∈ A, 2 ≤ a) →
      ∀ s : ℕ, 1 ≤ s → ∃ B : Finset ℕ, B ⊆ Ico s (s + A.sup id) ∧
        B.card = k ∧ (∏ a ∈ A, a) ∣ ∏ b ∈ B, b := by
  rintro ⟨k,h⟩
  have budget : PositiveSuffices 10 k := by
    intro A hc lo s hs
    obtain ⟨B,sub,sz,dv⟩ := h A hc lo s hs
    exact ⟨B,sub,sz.le,dv⟩
  have lower : g 10 ≤ k := (g_exact_budget (by decide)).mpr budget
  let A : Finset ℕ := Ioc 1 11
  have hc : A.card = 10 := by simp [A]
  have lo : ∀ a ∈ A, 2 ≤ a := by
    intro a ha
    exact (mem_Ioc.mp ha).1
  have top : A.sup id ≤ 11 := Finset.sup_le (fun _ ha => (mem_Ioc.mp ha).2)
  obtain ⟨B,sub,sz,_⟩ := h A hc lo 1 le_rfl
  have sz' := card_le_card sub
  rw [Nat.card_Ico] at sz'
  have big : 8 ≤ deficit 10 := by unfold deficit; omega
  have impossible : 8 * 9 ≤ deficit 10 * (deficit 10 + 1) := Nat.mul_le_mul big (by omega)
  have upper := deficit_product 10 (by decide)
  exact (by decide : ¬ (8 * 9 < 6 * 10)) (lt_of_le_of_lt impossible upper)

#check noExactTen
#print axioms noExactTen


#check Root.short_intervals
#check Root.rough_quotients
#check verifyPrices
#check verifyLaw
#check verifyBoth
#check Root.unrestricted
#check Root.uniform_saving
#check Root.eventual_saving
#print axioms Root.short_intervals
#print axioms Root.rough_quotients
#print axioms verifyPrices
#print axioms verifyLaw
#print axioms verifyBoth
#print axioms Root.unrestricted
#print axioms Root.uniform_saving
#print axioms Root.eventual_saving

end Erdos708.IntegralBound
