import SmallPrimeIntegrated
import MinimalSizeFromSource

/-!
Complete conditional Lemma 2 (weak integer form) from a minimal
D-failure plus a D/p-cover of cardinality <= 2n-1.  The hypotheses
do NOT include:
* an allocated factorization of D/p,
* the exact p-valuation of the selected B,
* B.card = 2n-1,
* forcing of every pd-multiple,
* a logarithmic inequality,
* a separate target capacity certificate.

Every one of these intermediate properties is now derived in Lean.
The only remaining existence input is the D/p-cover itself, which
the global strong induction on a divisor-minimal counterexample supplies.
-/
namespace Erdos708.SmallPrimeFinal
open Finset Erdos708.SmallPrimeIntegrated Erdos708.MinimalSizeFromSource

theorem forced_small_prime_multiplicity
    (A B : Finset ℕ) (M start D p k : ℕ)
    (hp : p.Prime) (hsmall : p*p ≤ M)
    (hA : ∀ a ∈ A, 2 ≤ a ∧ a ≤ M)
    (hAcard : A.card = k+1)
    (hDdiv : D ∣ ∏ a ∈ A, a)
    (hPdiv : p ∣ D)
    (hBI : B ⊆ Ioc start (start+M))
    (hBcard : B.card ≤ 2*k+1)
    (hTcover : D/p ∣ ∏ b ∈ B, b)
    (hFailure : ∀ C : Finset ℕ, C ⊆ Ioc start (start+M) →
      C.card ≤ 2*k+1 → ¬D ∣ ∏ c ∈ C, c) :
    2 ≤ D.factorization p := by
  have hBexact : B.card = 2*k+1 :=
    divisor_cover_has_exact_size A B M start D p (2*k+1)
      hp hA hDdiv hPdiv hBI hBcard hTcover hFailure
  have hBpositive : B.Nonempty := Finset.card_pos.mp (by omega)
  have hFailureB : ∀ C : Finset ℕ, C ⊆ Ioc start (start+M) →
      C.card ≤ B.card → ¬D ∣ ∏ c ∈ C, c := by
    intro C hCI hc
    apply hFailure C hCI
    omega
  exact small_prime_multiplicity_of_cover
    A B start M D p k hp hsmall hA hAcard hDdiv
    hBpositive hBexact hBI hPdiv hTcover hFailureB

#print axioms forced_small_prime_multiplicity
end Erdos708.SmallPrimeFinal
