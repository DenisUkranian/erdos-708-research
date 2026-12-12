import Mathlib.Tactic

/-!
Entirely integer numerical consequences of the minimal divisor
prime-exponent power inequality for M >= 2401 and n >= 11.

No real logarithms.  These bounds are the explicit small-prime
multiplicities needed in manuscript Lemma 9.
-/
namespace Erdos708.SmallPrimeNumerics

private theorem exponential_margin
    (a N c k : ℕ) (hbase : a ≤ N)
    (h10 : c * a^10 ≤ N^10)
    (hk : 10 ≤ k) :
    c * a^k ≤ N^k := by
  induction k, hk using Nat.le_induction with
  | base => exact h10
  | succ k hk ih =>
      calc
        c * a^(k+1) = (c * a^k) * a := by rw [pow_succ]; ring
        _ ≤ N^k * a := Nat.mul_le_mul_right a ih
        _ ≤ N^k * N := Nat.mul_le_mul_left (N^k) hbase
        _ = N^(k+1) := by rw [pow_succ]

private theorem prime_power_cap (p E U k : ℕ) (hE : E ≤ U) :
    (p*p)^k * E^(2*k+1) ≤ U * ((p*p)*(U*U))^k := by
  calc
    (p*p)^k * E^(2*k+1) ≤ (p*p)^k * U^(2*k+1) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hE _)
    _ = U * ((p*p)*(U*U))^k := by
      rw [show 2*k+1 = k+k+1 by omega, pow_succ, pow_add]
      simp only [mul_pow]
      ring

theorem numeric_lower_from_power
    (M p E k U : ℕ)
    (hM : 2401 ≤ M) (hk : 10 ≤ k)
    (hbase : (p*p)*(U*U) ≤ 2401)
    (h10 : U * ((p*p)*(U*U))^10 ≤ 2401^10)
    (hpower : M^k < (p*p)^k * E^(2*k+1)) :
    U < E := by
  by_contra he
  have hE : E ≤ U := by omega
  have hcap := prime_power_cap p E U k hE
  have hmargin := exponential_margin ((p*p)*(U*U)) 2401 U k hbase h10 hk
  have hMpower : 2401^k ≤ M^k := Nat.pow_le_pow_left hM k
  omega

/-- With n >= 11 and M >= 2401, v_2(D) >= 21. -/
theorem two_minimum
    (M E k : ℕ) (hM : 2401 ≤ M) (hk : 10 ≤ k)
    (hpower : M^k < (2*2)^k * E^(2*k+1)) :
    21 ≤ E := by
  have h := numeric_lower_from_power M 2 E k 20 hM hk
    (by norm_num) (by decide) hpower
  omega

/-- With n >= 11 and M >= 2401, v_3(D) >= 15. -/
theorem three_minimum
    (M E k : ℕ) (hM : 2401 ≤ M) (hk : 10 ≤ k)
    (hpower : M^k < (3*3)^k * E^(2*k+1)) :
    15 ≤ E := by
  have h := numeric_lower_from_power M 3 E k 14 hM hk
    (by norm_num) (by decide) hpower
  omega

/-- With n >= 11 and M >= 2401, v_5(D) >= 9. -/
theorem five_minimum
    (M E k : ℕ) (hM : 2401 ≤ M) (hk : 10 ≤ k)
    (hpower : M^k < (5*5)^k * E^(2*k+1)) :
    9 ≤ E := by
  have h := numeric_lower_from_power M 5 E k 8 hM hk
    (by norm_num) (by decide) hpower
  omega

/-- With n >= 11 and M >= 2401, v_7(D) >= 7. -/
theorem seven_minimum
    (M E k : ℕ) (hM : 2401 ≤ M) (hk : 10 ≤ k)
    (hpower : M^k < (7*7)^k * E^(2*k+1)) :
    7 ≤ E := by
  have h := numeric_lower_from_power M 7 E k 6 hM hk
    (by norm_num) (by decide) hpower
  omega

#print axioms numeric_lower_from_power
#print axioms two_minimum
#print axioms three_minimum
#print axioms five_minimum
#print axioms seven_minimum
end Erdos708.SmallPrimeNumerics
