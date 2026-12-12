import MinimalPrimePowerBound
import Mathlib.Tactic

/-!
Sharp integer form of the exceptional E_p = 2 clause in Lemma 2.

With k=n-1>=10, the minimal-divisor exponent-power estimate implies
  v_p(D) = 2 -> 625*M < 2704*p^2.
This is the manuscript's p > sqrt(M)/2.08, without real square roots,
floating point numbers, or logarithms. It is valid for all shifts.
-/
namespace Erdos708.DoublePrimeWindow
open Finset Erdos708.MinimalPrimePowerBound
open Erdos708.MinimalPrimeLemma

private theorem double_growth (k : ℕ) (hk : 10 ≤ k) :
    2 * 2500^k ≤ 2704^k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
      calc
        2 * 2500^(k+1) = (2 * 2500^k) * 2500 := by rw [pow_succ]; ring
        _ ≤ 2704^k * 2500 := Nat.mul_le_mul_right _ ih
        _ ≤ 2704^k * 2704 := Nat.mul_le_mul_left _ (by decide)
        _ = 2704^(k+1) := by rw [pow_succ]

private theorem double_transfer (k : ℕ) :
    625^k * 2^(2*k+1) = 2 * 2500^k := by
  have h : 2^(2*k+1) = (2^2)^k * 2 := by
    rw [pow_succ, pow_mul]
  calc
    625^k * 2^(2*k+1) = (625^k * 4^k) * 2 := by
      rw [h]
      norm_num
    _ = (625*4)^k * 2 := by rw [mul_pow]
    _ = 2 * 2500^k := by norm_num [Nat.mul_comm]

theorem double_exponent_window (M p k : ℕ)
    (hk : 10 ≤ k)
    (hpower : M^k < (p*p)^k * 2^(2*k+1)) :
    625*M < 2704*(p*p) := by
  have hgrowth := double_growth k hk
  have htransfer := double_transfer k
  have hcross : (625*M)^k < (2704*(p*p))^k := by
    calc
      (625*M)^k = 625^k * M^k := by rw [mul_pow]
      _ < 625^k * ((p*p)^k * 2^(2*k+1)) :=
        Nat.mul_lt_mul_of_pos_left hpower (pow_pos (by decide) k)
      _ = (p*p)^k * (625^k * 2^(2*k+1)) := by ring
      _ ≤ (p*p)^k * 2704^k := by
        exact Nat.mul_le_mul_left _ (by rw [htransfer]; exact hgrowth)
      _ = (2704*(p*p))^k := by rw [mul_pow]; ring
  by_contra hn
  have hrev : 2704*(p*p) ≤ 625*M := by omega
  have hrevpow := Nat.pow_le_pow_left hrev k
  omega

/-- The E_p = 2 conclusion with no independent power hypothesis. -/
theorem double_prime_window_of_minimal_failure
    (A : Finset ℕ) (M start D p k : ℕ)
    (hp : p.Prime) (hk : 10 ≤ k)
    (hA : ∀ a ∈ A, 2 ≤ a ∧ a ≤ M)
    (hcard : A.card = k+1)
    (hDdiv : D ∣ ∏ a ∈ A, a)
    (hpdiv : p ∣ D)
    (hbad : ¬ CoveredBy (2*k+1) D (Ioc start (start+M)))
    (hminimal : ∀ u : ℕ, u < D → u ∣ D →
      CoveredBy (2*k+1) u (Ioc start (start+M)))
    (hE2 : D.factorization p = 2) :
    625*M < 2704*(p*p) := by
  have hpwr := prime_exponent_power_bound_of_minimal_failure
    A M start D p k hp hA hcard hDdiv hpdiv hbad hminimal
  rw [hE2] at hpwr
  exact double_exponent_window M p k hk hpwr

#print axioms double_exponent_window
#print axioms double_prime_window_of_minimal_failure
end Erdos708.DoublePrimeWindow
