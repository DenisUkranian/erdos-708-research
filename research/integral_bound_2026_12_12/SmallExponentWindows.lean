import MinimalPrimePowerBound
import Mathlib.Tactic

/-!
Uniform exceptional-prime windows at exponents E=3 and E=4.

For every minimal failed cover with n>=11, the integer exponent
inequality yields the sharp rational thresholds:

 E_p = 3 -> 10000*M < 319^2*p^2
 E_p = 4 -> 10000*M < 431^2*p^2

Together with the already checked E_p=2 -> 625*M<2704*p^2,
these are the manuscript's constants 2.08, 3.19, 4.31,
now stated *without any use of square roots, logarithms or floats*.
-/
namespace Erdos708.SmallExponentWindows
open Finset Erdos708.MinimalPrimeLemma
open Erdos708.MinimalPrimePowerBound

private theorem numerical_exponential_margin
    (E q k : ℕ) (hk : 10 ≤ k)
    (hstep : 10000*E*E ≤ q*q)
    (h10 : E*(10000*E*E)^10 ≤ (q*q)^10) :
    E*(10000*E*E)^k ≤ (q*q)^k := by
  induction k, hk using Nat.le_induction with
  | base => exact h10
  | succ k hk ih =>
      calc
        E*(10000*E*E)^(k+1) =
            (E*(10000*E*E)^k)*(10000*E*E) := by rw[pow_succ]; ring
        _ ≤ (q*q)^k*(10000*E*E) :=
          Nat.mul_le_mul_right _ ih
        _ ≤ (q*q)^k*(q*q) :=
          Nat.mul_le_mul_left _ hstep
        _ = (q*q)^(k+1) := by rw[pow_succ]

private theorem scaled_exponent_rewrite (E k : ℕ) :
    10000^k * E^(2*k+1) = E*(10000*E*E)^k := by
  have he : E^(2*k+1) = (E^2)^k*E := by rw [pow_succ,pow_mul]
  calc
    10000^k*E^(2*k+1) = (10000^k*(E^2)^k)*E := by rw[he]; ring
    _ = (10000*(E*E))^k*E := by rw [mul_pow,pow_two]; ring
    _ = E*(10000*E*E)^k := by ring

theorem exceptional_exponent_window
    (M p E q k : ℕ) (hk : 10 ≤ k)
    (hstep : 10000*E*E ≤ q*q)
    (h10 : E*(10000*E*E)^10 ≤ (q*q)^10)
    (hpower : M^k < (p*p)^k * E^(2*k+1)) :
    10000*M < (q*q)*(p*p) := by
  have hmargin := numerical_exponential_margin E q k hk hstep h10
  have hrearrange := scaled_exponent_rewrite E k
  have hcross : (10000*M)^k < ((q*q)*(p*p))^k := by
    calc
      (10000*M)^k = 10000^k*M^k := by rw [mul_pow]
      _ < 10000^k*((p*p)^k*E^(2*k+1)) :=
        Nat.mul_lt_mul_of_pos_left hpower (pow_pos (by norm_num) k)
      _ = (p*p)^k*(10000^k*E^(2*k+1)) := by ring
      _ ≤ (p*p)^k*(q*q)^k := by
        exact Nat.mul_le_mul_left _ (by rw[hrearrange]; exact hmargin)
      _ = ((q*q)*(p*p))^k := by rw [mul_pow]; ring
  by_contra hn
  have hrev : (q*q)*(p*p) ≤ 10000*M := by omega
  have hrevpow := Nat.pow_le_pow_left hrev k
  omega

theorem triple_prime_window_of_minimal_failure
    (A : Finset ℕ) (M start D p k : ℕ)
    (hp : p.Prime) (hk : 10 ≤ k)
    (hA : ∀ a ∈ A, 2 ≤ a ∧ a ≤ M)
    (hcard : A.card = k+1)
    (hDdiv : D ∣ ∏ a ∈ A, a)
    (hpdiv : p ∣ D)
    (hbad : ¬ CoveredBy (2*k+1) D (Ioc start (start+M)))
    (hmin : ∀ u : ℕ, u < D → u ∣ D →
      CoveredBy (2*k+1) u (Ioc start (start+M)))
    (hE3 : D.factorization p = 3) :
    10000*M < (319*319)*(p*p) := by
  have hpwr := prime_exponent_power_bound_of_minimal_failure
    A M start D p k hp hA hcard hDdiv hpdiv hbad hmin
  rw [hE3] at hpwr
  exact exceptional_exponent_window M p 3 319 k hk
    (by norm_num) (by norm_num) hpwr

theorem quadruple_prime_window_of_minimal_failure
    (A : Finset ℕ) (M start D p k : ℕ)
    (hp : p.Prime) (hk : 10 ≤ k)
    (hA : ∀ a ∈ A, 2 ≤ a ∧ a ≤ M)
    (hcard : A.card = k+1)
    (hDdiv : D ∣ ∏ a ∈ A, a)
    (hpdiv : p ∣ D)
    (hbad : ¬ CoveredBy (2*k+1) D (Ioc start (start+M)))
    (hmin : ∀ u : ℕ, u < D → u ∣ D →
      CoveredBy (2*k+1) u (Ioc start (start+M)))
    (hE4 : D.factorization p = 4) :
    10000*M < (431*431)*(p*p) := by
  have hpwr := prime_exponent_power_bound_of_minimal_failure
    A M start D p k hp hA hcard hDdiv hpdiv hbad hmin
  rw [hE4] at hpwr
  exact exceptional_exponent_window M p 4 431 k hk
    (by norm_num) (by norm_num) hpwr

#print axioms exceptional_exponent_window
#print axioms triple_prime_window_of_minimal_failure
#print axioms quadruple_prime_window_of_minimal_failure
end Erdos708.SmallExponentWindows
