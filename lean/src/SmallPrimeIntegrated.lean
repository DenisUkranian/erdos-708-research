import FactorAllocation
import MinimalSmallPrime

/-!
Strong integer fragment of minimal-divisor Lemma 2. No factor allocation
exists in the hypothesis: it is constructed by gcd from divisibility
of D/p by the selected product, and the exact p-deficit is deduced
automatically from failure to cover D.

The only retained cover hypothesis is the existence of a selected
cover for D/p of exactly 2n-1 sites; proving that count from minimality
is a separate step.
-/
namespace Erdos708.SmallPrimeIntegrated
open Finset Erdos708.FactorAllocation Erdos708.MinimalSmallPrime

theorem small_prime_multiplicity_of_cover
    (A B : Finset ℕ) (s M D p k : ℕ)
    (hp : p.Prime) (hsmall : p*p ≤ M)
    (hA : ∀ a ∈ A, 2 ≤ a ∧ a ≤ M)
    (hAcard : A.card = k + 1)
    (hDdiv : D ∣ ∏ a ∈ A, a)
    (hBnonempty : B.Nonempty)
    (hBcard : B.card = 2*k+1)
    (hBI : B ⊆ Ioc s (s+M))
    (hPdiv : p ∣ D)
    (hTcover : D / p ∣ ∏ b ∈ B, b)
    (hfailure : ∀ C : Finset ℕ, C ⊆ Ioc s (s+M) →
      C.card ≤ B.card → ¬ D ∣ ∏ b ∈ C, b) :
    2 ≤ D.factorization p := by
  have hApos : 0 < ∏ a ∈ A, a := by
    apply Finset.prod_pos
    intro a ha
    have h := hA a ha
    omega
  have hDpositive : 0 < D := by
    by_contra hz
    have hzero : D = 0 := by omega
    subst D
    have hproduct0 : (∏ a ∈ A, a) = 0 := by simpa using hDdiv
    omega
  have hTpos : 0 < D / p :=
    Nat.div_pos (Nat.le_of_dvd hDpositive hPdiv) hp.pos
  obtain ⟨allocated,halloc,hprod⟩ :=
    allocate_divisor_to_sites B (D/p) hTpos hTcover
  have hallocpos : ∀ b ∈ B, 0 < allocated b := by
    intro b hb
    exact (halloc b hb).1
  have halloc_dvd : ∀ b ∈ B, allocated b ∣ b := by
    intro b hb
    exact (halloc b hb).2
  have hDfact : D = p*(D/p) := by
    calc
      D = (D/p)*p := (Nat.div_mul_cancel hPdiv).symm
      _ = p*(D/p) := Nat.mul_comm _ _
  have hfact : D = p * ∏ b ∈ B, allocated b := by
    rw [hprod]
    exact hDfact
  exact exponent_ge_two_from_failed_divisor
    A B s M D p k hp hsmall hA hAcard hDdiv
    hBnonempty hBcard hBI allocated hallocpos halloc_dvd
    hfact hfailure

#print axioms small_prime_multiplicity_of_cover
end Erdos708.SmallPrimeIntegrated
