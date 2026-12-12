import SmallPrimeSource
import SelectedValuation

/-!
Fully connected integer Lemma-2 fragment:
E_p >= 2 for p^2 <= M in a divisor-minimal failed cover.

Unlike SmallPrimeSource, there is NO axiom/hypothesis asserting that the
chosen sites have p-valuation E_p - 1: this exact valuation is derived
from D=p*product(allocated), the sitewise allocation, and the failure
of a covering for D.
-/
namespace Erdos708.MinimalSmallPrime
open Finset Erdos708.SmallPrimeSource Erdos708.SelectedValuation

theorem exponent_ge_two_from_failed_divisor
    (A B : Finset ℕ) (s M D p k : ℕ)
    (hp : p.Prime) (hsmall : p*p ≤ M)
    (hA : ∀ a ∈ A, 2 ≤ a ∧ a ≤ M)
    (hAcard : A.card = k + 1)
    (hDdiv : D ∣ ∏ a ∈ A, a)
    (hne : B.Nonempty) (hBcard : B.card = 2*k+1)
    (hBI : B ⊆ Ioc s (s+M))
    (allocated : ℕ → ℕ)
    (hallocpos : ∀ y ∈ B, 0 < allocated y)
    (halloc : ∀ y ∈ B, allocated y ∣ y)
    (hfact : D = p * ∏ y ∈ B, allocated y)
    (hfail : ∀ C : Finset ℕ, C ⊆ Ioc s (s+M) →
      C.card ≤ B.card → ¬ D ∣ ∏ y ∈ C, y) :
    2 ≤ D.factorization p := by
  have hBpos : ∀ y ∈ B, 0 < y := by
    intro y hy
    have h := mem_Ioc.mp (hBI hy)
    omega
  have hTpos : 0 < ∏ y ∈ B, allocated y :=
    Finset.prod_pos hallocpos
  have hDpos : 0 < D := by
    rw [hfact]
    exact Nat.mul_pos hp.pos hTpos
  have hpDiv : p ∣ D := by
    rw [hfact]
    exact ⟨∏ y ∈ B, allocated y, rfl⟩
  have hEp : 0 < D.factorization p := by
    have hpPow : p^1 ∣ D := by simpa using hpDiv
    exact (hp.pow_dvd_iff_le_factorization (Nat.ne_of_gt hDpos)).mp hpPow
  have hbadB : ¬ D ∣ ∏ y ∈ B, y :=
    hfail B hBI (le_refl _)
  have hexact :
      (∑ y ∈ B, y.factorization p) = D.factorization p - 1 :=
    exact_prime_deficit B p D hp allocated hBpos hallocpos
      halloc hfact hbadB
  exact small_prime_exponent_from_source A B s M D
    (D.factorization p) p k hp hEp hsmall hA hAcard hDdiv
    hne hBcard hBI allocated hallocpos halloc hfact hfail hexact

#print axioms exponent_ge_two_from_failed_divisor
end Erdos708.MinimalSmallPrime
