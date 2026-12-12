import Mathlib.Tactic

/-!
Exact integer multiplicity lower bound behind the real-log estimates
of the manuscript.  All quantifiers are over natural numbers; no
approximations, floors of logarithms, or assumed prime distribution.
-/
namespace Erdos708.QuantitativeMultiplicity

/-- If m = 2k+1 allocated factors all have at least d, their total
source budget is p*d^m ≤ M^(k+1). If replacement forces M < p*d*E,
then the demand E must obey the sharp power inequality below.
This directly implies E ≥ 2 whenever p² ≤ M. -/
theorem multiplicity_power_bound
    (M p d E k : ℕ) (hM : 0 < M)
    (hbudget : p * d ^ (2*k+1) ≤ M ^ (k+1))
    (hforce : M < p * d * E) :
    M ^ k < (p*p) ^ k * E ^ (2*k+1) := by
  have hexp : p ^ (2*k+1) = p * (p*p)^k := by
    calc
      p ^ (2*k+1) = p ^ (k+k+1) := by congr 1; omega
      _ = p ^ (k+k) * p := by rw [pow_succ]
      _ = (p^k*p^k)*p := by rw [pow_add]
      _ = p*(p*p)^k := by rw [mul_pow]; ac_rfl
  have hprod :
      (p*d) ^ (2*k+1) = (p*d^(2*k+1)) * (p*p)^k := by
    rw [mul_pow, hexp]
    ring
  have hm : 2*k+1 ≠ 0 := by omega
  have hstrict : M^(2*k+1) < (p*d*E)^(2*k+1) :=
    Nat.pow_lt_pow_left hforce hm
  have hmult : (p*d^(2*k+1)) * (p*p)^k * E^(2*k+1) ≤
      M^(k+1) * (p*p)^k * E^(2*k+1) := by
    exact Nat.mul_le_mul_right (E^(2*k+1))
      (Nat.mul_le_mul_right ((p*p)^k) hbudget)
  have hmain : M^(2*k+1) < M^(k+1) * ((p*p)^k*E^(2*k+1)) := by
    calc
      M^(2*k+1) < (p*d*E)^(2*k+1) := hstrict
      _ = (p*d^(2*k+1))*(p*p)^k*E^(2*k+1) := by rw [mul_pow, hprod]
      _ ≤ M^(k+1)*(p*p)^k*E^(2*k+1) := hmult
      _ = M^(k+1)*((p*p)^k*E^(2*k+1)) := by ring
  have hpowers : M^(2*k+1) = M^k * M^(k+1) := by
    rw [← pow_add]
    congr 1
    omega
  have hpositive : 0 < M^(k+1) := pow_pos hM _
  have hcancel : (M^k)*M^(k+1) <
      ((p*p)^k*E^(2*k+1))*M^(k+1) := by
    calc
      M^k * M^(k+1) = M^(2*k+1) := hpowers.symm
      _ < M^(k+1)*((p*p)^k*E^(2*k+1)) := hmain
      _ = ((p*p)^k*E^(2*k+1))*M^(k+1) := by
        rw [Nat.mul_comm]
  by_contra hn
  have hreverse : (p*p)^k*E^(2*k+1) ≤ M^k := by omega
  have hcontr := Nat.mul_le_mul_right (M^(k+1)) hreverse
  omega

#print axioms multiplicity_power_bound
end Erdos708.QuantitativeMultiplicity
