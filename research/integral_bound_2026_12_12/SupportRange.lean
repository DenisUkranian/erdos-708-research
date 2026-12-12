import SupportSaving
import SPTransfer

/-! Combine the distinct-prime budget and the earlier ranges. -/
namespace Erdos708.IntegralBound
open Finset

def SupportRange (A : Finset ℕ) (M : ℕ) : Prop :=
  KnownRange A M ∨ totalOmega A ≤ 2*A.card + 2*A.card.sqrt ∨
  totalDistinct A ≤ 2*A.card + A.card.sqrt/256 ∨
  2*totalDistinct A + 2*(A.card.sqrt/256) ≤ 4*A.card + (mixedPrimes A).card

theorem tau_support (A : Finset ℕ) (M s : ℕ) (hn : 2^128 ≤ A.card)
    (bound : ∀ a ∈ A, 2 ≤ a ∧ a ≤ M) (ok : SupportRange A M) :
    tau A M s + A.card.sqrt/256 ≤ 2*A.card := by
  have h := saving256 A.card (by omega)
  rcases ok with a | b | c | d
  · have := tau_known A M s (by omega) bound a
    omega
  · have := sqrt_omega_extended A M s (by omega) bound b
    omega
  · exact sqrt_distinct A M s hn bound c
  · have := mixed_credit A M s bound
    omega

theorem requested_support (A : Finset ℕ) (M s : ℕ) (hn : 2^128 ≤ A.card)
    (bound : ∀ a ∈ A, 2 ≤ a ∧ a ≤ M) (ok : SupportRange A M) :
    tau A M s + requestedSaving A.card ≤ 2*A.card := by
  have := tau_support A M s hn bound ok
  have : 512 ≤ A.card.sqrt := Nat.le_sqrt.mpr (by omega)
  unfold requestedSaving
  omega

theorem sqrt_two_bases (A : Finset ℕ) (M s : ℕ) (hn : 2^128 ≤ A.card)
    (bound : ∀ a ∈ A, 2 ≤ a ∧ a ≤ M) (rank : ∀ a ∈ A, a.primeFactors.card ≤ 2) :
    tau A M s + A.card.sqrt/256 ≤ 2*A.card := by
  apply sqrt_distinct A M s hn bound
  have h : totalDistinct A ≤ ∑ _a ∈ A, 2 := sum_le_sum rank
  rw [sum_const, smul_eq_mul, Nat.mul_comm] at h
  omega

#print axioms tau_support
#print axioms requested_support
#print axioms sqrt_two_bases
end Erdos708.IntegralBound
