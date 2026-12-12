import RootCore
import SupportRange

/-! An equivalent residual family after removing the new ranges. -/
namespace Erdos708.IntegralBound
open Finset Filter

def ResidualInstance (A : Finset ℕ) (M s : ℕ) : Prop :=
  CoreInstance A M s ∧
  2*A.card + A.card.sqrt/256 < totalDistinct A ∧
  4*A.card + (mixedPrimes A).card < 2*totalDistinct A + 2*(A.card.sqrt/256)

def ResidualBound (K : ℕ) : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ (A : Finset ℕ) (M s : ℕ), A.card = n →
    ResidualInstance A M s → tau A M s + n.sqrt/K ≤ 2*n

theorem core_iff_residual (K : ℕ) (hk : 256 ≤ K) : CoreBound K ↔ ResidualBound K := by
  constructor
  · intro h
    filter_upwards [h] with n hn
    exact fun A M s c i => hn A M s c i.1
  · intro h
    filter_upwards [h,eventually_ge_atTop (2^128)] with n hn big
    rintro A M s rfl i
    by_cases ok : SupportRange A M
    · have u := tau_support A M s big i.2.1 ok
      have : A.card.sqrt/K ≤ A.card.sqrt/256 := Nat.div_le_div_left hk (by decide)
      omega
    unfold SupportRange at ok
    push Not at ok
    exact hn A M s rfl ⟨i,ok.2.2.1,ok.2.2.2⟩

theorem requested_iff_residual : RequestedBound ↔ ResidualBound 20000000 :=
  requested_iff_core.trans (core_iff_residual _ (by decide))

theorem squareRootLaw_iff_residual : SquareRootLaw ↔ ∃ K : ℕ, 256 ≤ K ∧ ResidualBound K := by
  rw [squareRootLaw_iff_core]
  constructor
  · rintro ⟨K,hK,h⟩
    refine ⟨max K 256, le_max_right _ _, (core_iff_residual _ (le_max_right _ _)).mp ?_⟩
    filter_upwards [h] with n hn
    intro A M s c i
    have hsmall : n.sqrt / max K 256 ≤ n.sqrt / K :=
      Nat.div_le_div_left (le_max_left _ _) (by omega)
    exact (Nat.add_le_add_left hsmall _).trans (hn A M s c i)
  · rintro ⟨K,hk,h⟩
    exact ⟨K,by omega,(core_iff_residual K hk).mpr h⟩

#print axioms requested_iff_residual
#print axioms squareRootLaw_iff_residual
end Erdos708.IntegralBound
