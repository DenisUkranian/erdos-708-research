import QuantitativeFromMinimal
import MinimalPrimeLemma

/-!
Quantitative arithmetic replacement for manuscript Lemma 2, in the
minimal-divisor application form.

For every prime p dividing a divisor-minimal uncovered D, the whole
integer power bound is a theorem:
    M^k < (p*p)^k * (v_p(D))^(2*k+1)
where the source cardinality is k+1 and the covering budget is 2k+1.

There is NO assumption of a chosen D/p-cover, allocations, full
interval supply, saturated cover size, or exact p-deficit: these all
follow from minimality and the supporting lemmas.

This is still a component of NarrowBuild, not its completion.
-/
namespace Erdos708.MinimalPrimePowerBound
open Finset Erdos708.MinimalPrimeLemma Erdos708.QuantitativeFromMinimal

theorem prime_exponent_power_bound_of_minimal_failure
    (A : Finset ℕ) (M start D p k : ℕ)
    (hp : p.Prime)
    (hA : ∀ a ∈ A, 2 ≤ a ∧ a ≤ M)
    (hAcard : A.card = k+1)
    (hDdiv : D ∣ ∏ a ∈ A, a)
    (hPdiv : p ∣ D)
    (hbad : ¬ CoveredBy (2*k+1) D (Ioc start (start+M)))
    (hminimal : ∀ u : ℕ, u < D → u ∣ D →
      CoveredBy (2*k+1) u (Ioc start (start+M))) :
    M^k < (p*p)^k * (D.factorization p)^(2*k+1) := by
  have hApositive : 0 < ∏ a ∈ A, a := by
    apply Finset.prod_pos
    intro a ha
    have h := hA a ha
    omega
  have hDpositive : 0 < D := by
    by_contra hz
    have hzero : D = 0 := by omega
    subst D
    have hzeroProd : (∏ a ∈ A, a) = 0 := by simpa using hDdiv
    omega
  have hless : D/p < D := Nat.div_lt_self hDpositive hp.one_lt
  have hdvd : D/p ∣ D := by
    refine ⟨p, ?_⟩
    exact (Nat.div_mul_cancel hPdiv).symm
  obtain ⟨B,hBI,hBcard,hTCover⟩ := hminimal (D/p) hless hdvd
  have hfailure : ∀ C : Finset ℕ, C ⊆ Ioc start (start+M) →
      C.card ≤ 2*k+1 → ¬D ∣ ∏ c ∈ C, c := by
    intro C hc hcsize hd
    exact hbad ⟨C,hc,hcsize,hd⟩
  exact integer_exponent_bound_of_minimal_failure A B M start D p k
    hp hA hAcard hDdiv hPdiv hBI hBcard hTCover hfailure

#print axioms prime_exponent_power_bound_of_minimal_failure
end Erdos708.MinimalPrimePowerBound
