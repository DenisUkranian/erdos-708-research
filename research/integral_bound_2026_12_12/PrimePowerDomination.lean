import MinimalPrimePowerBound
import Mathlib.Tactic

/-!
Log-free prime-power domination.

From the fully formalized minimal-divisor power bound
  M^k < (p*p)^k * E^(2*k+1)
with k >= 10, it suffices to have
  E^21 <= p^(10*(E-2))
to deduce M < p^E.  This is the exact integer analogue of
E*log(p) > log(M), which is a key ingredient in row Lemma 9.

The growth certificate is proved by induction on E and can later be
instantiated at the small primes using the previously verified
2,3,5,7 bounds.
-/
namespace Erdos708.PrimePowerDomination
open Finset Erdos708.MinimalPrimeLemma
open Erdos708.MinimalPrimePowerBound

private theorem next_exponent_growth (E : ℕ) (hE : 3 ≤ E) :
    (E+1)^21 ≤ 2^10 * E^21 := by
  have hlinear : 3*(E+1) ≤ 4*E := by omega
  have hpowers : (3*(E+1))^21 ≤ (4*E)^21 :=
    Nat.pow_le_pow_left hlinear 21
  have hnum : 4^21 ≤ (2:ℕ)^10 * 3^21 := by norm_num
  have hscaled : 3^21*(E+1)^21 ≤ 3^21*(2^10*E^21) := by
    calc
      3^21*(E+1)^21 = (3*(E+1))^21 := by rw [mul_pow]
      _ ≤ (4*E)^21 := hpowers
      _ = 4^21*E^21 := by rw [mul_pow]
      _ ≤ (2^10*3^21)*E^21 := Nat.mul_le_mul_right _ hnum
      _ = 3^21*(2^10*E^21) := by ring
  omega

theorem exponent_growth
    (p E e₀ : ℕ) (hp : 2 ≤ p) (he₀ : 3 ≤ e₀)
    (hbase : e₀^21 ≤ p^(10*(e₀-2))) (hE : e₀ ≤ E) :
    E^21 ≤ p^(10*(E-2)) := by
  induction E, hE using Nat.le_induction with
  | base => exact hbase
  | succ E hle ih =>
      have hlarge : 3 ≤ E := by omega
      have htwo : 2^10 ≤ p^10 := Nat.pow_le_pow_left hp 10
      calc
        (E+1)^21 ≤ 2^10*E^21 := next_exponent_growth E hlarge
        _ ≤ p^10*E^21 := Nat.mul_le_mul_right _ htwo
        _ = E^21*p^10 := by rw [Nat.mul_comm]
        _ ≤ p^(10*(E-2))*p^10 := Nat.mul_le_mul_right _ ih
        _ = p^(10*(E+1-2)) := by
          rw [←pow_add]
          congr 1
          omega

theorem prime_power_exceeds_interval
    (p E M k : ℕ) (hp : 2 ≤ p) (hE : 3 ≤ E)
    (hk : 10 ≤ k)
    (hkernel : E^21 ≤ p^(10*(E-2)))
    (hpower : M^k < (p*p)^k * E^(2*k+1)) :
    M < p^E := by
  have hexp : 10*(2*k+1) ≤ 21*k := by omega
  have hE1 : E^(10*(2*k+1)) ≤ E^(21*k) :=
    Nat.pow_le_pow_right (by omega : 0 < E) hexp
  have hE2 : E^(21*k) ≤ p^((10*(E-2))*k) := by
    calc
      E^(21*k) = (E^21)^k := by rw [pow_mul]
      _ ≤ (p^(10*(E-2)))^k := Nat.pow_le_pow_left hkernel k
      _ = p^((10*(E-2))*k) := (pow_mul p (10*(E-2)) k).symm
  have hEbound : E^(10*(2*k+1)) ≤ p^((10*(E-2))*k) :=
    hE1.trans hE2
  have htenth :
      (M^k)^10 < (((p*p)^k)*E^(2*k+1))^10 :=
    Nat.pow_lt_pow_left hpower (by decide : 10 ≠ 0)
  have hstep :
      M^(k*10) < (p*p)^(k*10)*E^((2*k+1)*10) := by
    calc
      M^(k*10) = (M^k)^10 := by rw [pow_mul]
      _ < (((p*p)^k)*E^(2*k+1))^10 := htenth
      _ = ((p*p)^k)^10*(E^(2*k+1))^10 := by rw [mul_pow]
      _ = (p*p)^(k*10)*E^((2*k+1)*10) := by rw [←pow_mul, ←pow_mul]
  have heq : (2*k+1)*10 = 10*(2*k+1) := by omega
  rw [heq] at hstep
  have hcombined :
      M^(k*10) < (p*p)^(k*10)*p^((10*(E-2))*k) :=
    lt_of_lt_of_le hstep (Nat.mul_le_mul_left _ hEbound)
  have hmult :
      (p*p)^(k*10)*p^((10*(E-2))*k) = (p^E)^(k*10) := by
    have hsplit : 2+(E-2)=E := by omega
    calc
      (p*p)^(k*10)*p^((10*(E-2))*k) =
          p^(2*(k*10))*p^((10*(E-2))*k) := by
        rw [←pow_two p, ←pow_mul]
      _ = p^(2*(k*10)+(10*(E-2))*k) := by rw [←pow_add]
      _ = p^((2+(E-2))*(k*10)) := by congr 1; ring
      _ = p^(E*(k*10)) := by rw [hsplit]
      _ = (p^E)^(k*10) := by rw [pow_mul]
  have hdominates : M^(k*10) < (p^E)^(k*10) := by
    calc
      M^(k*10) < (p*p)^(k*10)*p^((10*(E-2))*k) := hcombined
      _ = (p^E)^(k*10) := hmult
  by_contra hnot
  have hrev : p^E ≤ M := by omega
  have hrevpow : (p^E)^(k*10) ≤ M^(k*10) :=
    Nat.pow_le_pow_left hrev (k*10)
  omega

/-- A convenient certificate for every prime p >= 11 and E >= 3. -/
theorem kernel_of_large_prime (p E : ℕ)
    (hp : 11 ≤ p) (hE : 3 ≤ E) :
    E^21 ≤ p^(10*(E-2)) := by
  apply exponent_growth p E 3 (by omega) (by decide) ?_ hE
  have h : (3:ℕ)^21 ≤ 11^10 := by norm_num
  have hprime : 11^10 ≤ p^10 := Nat.pow_le_pow_left hp 10
  simpa using h.trans hprime

#print axioms exponent_growth
#print axioms prime_power_exceeds_interval
#print axioms kernel_of_large_prime
end Erdos708.PrimePowerDomination
