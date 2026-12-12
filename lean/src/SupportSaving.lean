import PowerBound
import PowerSplit
import IsolatedPowers
import AtomLift
import AtomSites

/-! A square-root saving that counts only distinct prime bases per source.
Large exponents cost no additional sites in this estimate. -/
namespace Erdos708.IntegralBound
open Finset Erdos708.IntervalLevelCover

def totalDistinct (A : Finset ℕ) := ∑ a ∈ A, a.primeFactors.card

def mixedPrimes (A : Finset ℕ) :=
  (A.filter fun a => 2 ≤ a.primeFactors.card).biUnion Nat.primeFactors

theorem support_credits (A R : Finset ℕ) (M s : ℕ)
    (bound : ∀ a ∈ A, 2 ≤ a ∧ a ≤ M) (sub : R ⊆ A)
    (rank : ∀ a ∈ R, 2 ≤ a.primeFactors.card) :
    2*tau A M s + (R.biUnion Nat.primeFactors).card ≤ 2*totalDistinct A := by
  obtain ⟨T,f,t,w,i,k⟩ := atom_sites A R M s bound sub rank
  obtain ⟨B,hB,c,d⟩ := atom_lift A M s bound T t f w i
  have u : tau A M s ≤ B.card :=
    Nat.sInf_le (s := coverSizes A M s) (m := B.card) ⟨B,hB,rfl,d⟩
  rw [card_atoms] at c
  unfold totalDistinct
  omega

theorem mixed_credit (A : Finset ℕ) (M s : ℕ) (bound : ∀ a ∈ A, 2 ≤ a ∧ a ≤ M) :
    2*tau A M s + (mixedPrimes A).card ≤ 2*totalDistinct A :=
  support_credits A _ M s bound (filter_subset _ _) (fun _ ha => (mem_filter.mp ha).2)

theorem saving256 (n : ℕ) (hn : 0 < n) : n.sqrt/256 ≤ sqrtSaving n := by
  have h : n ≤ 64 * (sqrtSaving n)^2 := (sqrtSaving_spec n hn _).mp le_rfl
  have hl : n.sqrt ≤ 8 * sqrtSaving n := by
    by_contra! bad
    nlinarith [Nat.mul_self_lt_mul_self bad, Nat.sqrt_le n]
  omega

theorem sqrt_distinct (A : Finset ℕ) (M s : ℕ) (hn : 2^128 ≤ A.card)
    (bound : ∀ a ∈ A, 2 ≤ a ∧ a ≤ M)
    (budget : totalDistinct A ≤ 2*A.card + A.card.sqrt/256) :
    tau A M s + A.card.sqrt/256 ≤ 2*A.card := by
  by_cases wide : (2*A.card)^5 ≤ M
  · have u := tau_known A M s (by omega) bound (Or.inl wide)
    have := saving256 A.card (by omega)
    omega
  obtain ⟨L,R,B,l,lo,sep,r,hi,b,rank,sub,count⟩ := power_split A M bound
  have alone := isolated_saving A L M s bound l lo sep
  have gain := support_credits A R M s bound r hi
  by_contra! bad
  have few : (R.biUnion Nat.primeFactors).card ≤ 4*(A.card.sqrt/256) := by omega
  have sm := rank_two_few B _ M A.card (Nat.le_sqrt.mpr (by omega))
    (fun a ha => bound a (b ha)) (lt_of_not_ge wide)
    (power_log_small _ _ hn (lt_of_not_ge wide)) rank sub few
  have := Nat.sqrt_le_self A.card
  change 3*A.card ≤ totalDistinct A + 3*(L.card+B.card) at count
  omega

#print axioms mixed_credit
#print axioms sqrt_distinct
end Erdos708.IntegralBound
