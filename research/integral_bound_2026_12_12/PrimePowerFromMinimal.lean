import PrimePowerDomination
import SmallPrimeNumericsFromMinimal

/-!
Full log-free prime-power domination from divisor-minimal failure,
in the narrow range M>=2401, n>=11, for EVERY prime with E_p>=3.

The proof uses the kernel-checked explicit multiplicity estimates at
2,3,5,7 and an induction on E for primes >=11.  No analytic logarithms
or assumptions on the shift occur.

This is the p^E > M component of manuscript Lemma 3 (size).
-/
namespace Erdos708.PrimePowerFromMinimal
open Finset Erdos708.MinimalPrimeLemma
open Erdos708.MinimalPrimePowerBound
open Erdos708.SmallPrimeNumericsFromMinimal
open Erdos708.PrimePowerDomination

theorem all_large_primes_exceed_M
    (A : Finset ℕ) (M start D p k : ℕ)
    (hp : p.Prime) (hpLarge : 11 ≤ p) (hk : 10 ≤ k)
    (hA : ∀ a ∈ A, 2 ≤ a ∧ a ≤ M)
    (hcard : A.card = k+1)
    (hDdiv : D ∣ ∏ a ∈ A, a)
    (hpdiv : p ∣ D)
    (hbad : ¬ CoveredBy (2*k+1) D (Ioc start (start+M)))
    (hmin : ∀ u : ℕ, u < D → u ∣ D →
      CoveredBy (2*k+1) u (Ioc start (start+M)))
    (hE3 : 3 ≤ D.factorization p) :
    M < p^(D.factorization p) := by
  have hpwr := prime_exponent_power_bound_of_minimal_failure
    A M start D p k hp hA hcard hDdiv hpdiv hbad hmin
  have hker := kernel_of_large_prime p (D.factorization p) hpLarge hE3
  exact prime_power_exceeds_interval
    p (D.factorization p) M k hp.two_le hE3 hk hker hpwr

theorem two_three_five_seven_exceed_M
    (A : Finset ℕ) (M start D k : ℕ)
    (hM : 2401 ≤ M) (hk : 10 ≤ k)
    (hA : ∀ a ∈ A, 2 ≤ a ∧ a ≤ M)
    (hcard : A.card = k+1)
    (hDdiv : D ∣ ∏ a ∈ A, a)
    (hbad : ¬ CoveredBy (2*k+1) D (Ioc start (start+M)))
    (hmin : ∀ u : ℕ, u < D → u ∣ D →
      CoveredBy (2*k+1) u (Ioc start (start+M))) :
    (2 ∣ D → M < 2^(D.factorization 2)) ∧
    (3 ∣ D → M < 3^(D.factorization 3)) ∧
    (5 ∣ D → M < 5^(D.factorization 5)) ∧
    (7 ∣ D → M < 7^(D.factorization 7)) := by
  obtain ⟨h2,h3,h5,h7⟩ := two_three_five_seven_lower_bounds
    A M start D k hM hcard hk hA hDdiv hbad hmin
  constructor
  · intro hdiv
    have hpwr := prime_exponent_power_bound_of_minimal_failure
      A M start D 2 k (by decide) hA hcard hDdiv hdiv hbad hmin
    have he := h2 hdiv
    have hker := exponent_growth 2 (D.factorization 2) 21
      (by decide) (by decide) (by norm_num) he
    exact prime_power_exceeds_interval
      2 (D.factorization 2) M k (by decide) (by omega) hk hker hpwr
  constructor
  · intro hdiv
    have hpwr := prime_exponent_power_bound_of_minimal_failure
      A M start D 3 k (by decide) hA hcard hDdiv hdiv hbad hmin
    have he := h3 hdiv
    have hker := exponent_growth 3 (D.factorization 3) 15
      (by decide) (by decide) (by norm_num) he
    exact prime_power_exceeds_interval
      3 (D.factorization 3) M k (by decide) (by omega) hk hker hpwr
  constructor
  · intro hdiv
    have hpwr := prime_exponent_power_bound_of_minimal_failure
      A M start D 5 k (by decide) hA hcard hDdiv hdiv hbad hmin
    have he := h5 hdiv
    have hker := exponent_growth 5 (D.factorization 5) 9
      (by decide) (by decide) (by norm_num) he
    exact prime_power_exceeds_interval
      5 (D.factorization 5) M k (by decide) (by omega) hk hker hpwr
  · intro hdiv
    have hpwr := prime_exponent_power_bound_of_minimal_failure
      A M start D 7 k (by decide) hA hcard hDdiv hdiv hbad hmin
    have he := h7 hdiv
    have hker := exponent_growth 7 (D.factorization 7) 7
      (by decide) (by decide) (by norm_num) he
    exact prime_power_exceeds_interval
      7 (D.factorization 7) M k (by decide) (by omega) hk hker hpwr

/-- The uniform prime-power theorem, with no small-prime case omitted. -/
theorem all_primes_of_exponent_ge_three_exceed_M
    (A : Finset ℕ) (M start D p k : ℕ)
    (hp : p.Prime) (hM : 2401 ≤ M) (hk : 10 ≤ k)
    (hA : ∀ a ∈ A, 2 ≤ a ∧ a ≤ M)
    (hcard : A.card = k+1)
    (hDdiv : D ∣ ∏ a ∈ A, a)
    (hpdiv : p ∣ D)
    (hbad : ¬ CoveredBy (2*k+1) D (Ioc start (start+M)))
    (hmin : ∀ u : ℕ, u < D → u ∣ D →
      CoveredBy (2*k+1) u (Ioc start (start+M)))
    (hE3 : 3 ≤ D.factorization p) :
    M < p^(D.factorization p) := by
  by_cases hlarge : 11 ≤ p
  · exact all_large_primes_exceed_M A M start D p k
      hp hlarge hk hA hcard hDdiv hpdiv hbad hmin hE3
  have hsmall : p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 := by
    have hlower : 2 ≤ p := hp.two_le
    have hupper : p ≤ 10 := by omega
    interval_cases p <;> (norm_num at hp <;> norm_num)
  obtain ⟨h2,h3,h5,h7⟩ :=
    two_three_five_seven_exceed_M A M start D k
      hM hk hA hcard hDdiv hbad hmin
  rcases hsmall with rfl | rfl | rfl | rfl
  · exact h2 hpdiv
  · exact h3 hpdiv
  · exact h5 hpdiv
  · exact h7 hpdiv

#print axioms all_large_primes_exceed_M
#print axioms two_three_five_seven_exceed_M
#print axioms all_primes_of_exponent_ge_three_exceed_M
end Erdos708.PrimePowerFromMinimal
