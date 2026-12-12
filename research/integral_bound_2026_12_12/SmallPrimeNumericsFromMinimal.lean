import MinimalPrimePowerBound
import SmallPrimeNumerics

/-!
Fully integrated *explicit small-prime lower bounds* from a
divisor-minimal failed covering in the strict 2n-1 problem.

The numeric bounds for 2,3,5,7 are conditional only on their dividing
the minimal failing divisor D.  No separate prime power inequalities,
cover of D/p, factor allocations or p-adic deficits are assumed.

All shifts are permitted and all inequalities use Nat arithmetic.
-/
namespace Erdos708.SmallPrimeNumericsFromMinimal
open Finset Erdos708.MinimalPrimeLemma
open Erdos708.MinimalPrimePowerBound Erdos708.SmallPrimeNumerics

theorem two_three_five_seven_lower_bounds
    (A : Finset ℕ) (M start D k : ℕ)
    (hM : 2401 ≤ M) (hcard : A.card = k + 1)
    (hn : 10 ≤ k)
    (hA : ∀ a ∈ A, 2 ≤ a ∧ a ≤ M)
    (hDdiv : D ∣ ∏ a ∈ A, a)
    (hbad : ¬ CoveredBy (2*k+1) D (Ioc start (start+M)))
    (hmin : ∀ u : ℕ, u < D → u ∣ D →
      CoveredBy (2*k+1) u (Ioc start (start+M))) :
    (2 ∣ D → 21 ≤ D.factorization 2) ∧
    (3 ∣ D → 15 ≤ D.factorization 3) ∧
    (5 ∣ D → 9 ≤ D.factorization 5) ∧
    (7 ∣ D → 7 ≤ D.factorization 7) := by
  constructor
  · intro h2
    exact two_minimum M (D.factorization 2) k hM hn
      (prime_exponent_power_bound_of_minimal_failure
        A M start D 2 k (by decide) hA hcard hDdiv h2 hbad hmin)
  constructor
  · intro h3
    exact three_minimum M (D.factorization 3) k hM hn
      (prime_exponent_power_bound_of_minimal_failure
        A M start D 3 k (by decide) hA hcard hDdiv h3 hbad hmin)
  constructor
  · intro h5
    exact five_minimum M (D.factorization 5) k hM hn
      (prime_exponent_power_bound_of_minimal_failure
        A M start D 5 k (by decide) hA hcard hDdiv h5 hbad hmin)
  · intro h7
    exact seven_minimum M (D.factorization 7) k hM hn
      (prime_exponent_power_bound_of_minimal_failure
        A M start D 7 k (by decide) hA hcard hDdiv h7 hbad hmin)

#print axioms two_three_five_seven_lower_bounds
end Erdos708.SmallPrimeNumericsFromMinimal
