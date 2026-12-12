import Mathlib.Tactic

/-!
The minimum allocated factor, and a purely integer prime-multiplicity
consequence of the site replacement argument.

This is deliberately independent of any real logarithm, logarithmic
rounding, or prime number theorem.
-/
namespace Erdos708.MinAllocatedFactor
open Finset

private theorem uniform_power_le_product
    (B : Finset ℕ) (allocated : ℕ → ℕ) (d : ℕ)
    (hlower : ∀ b ∈ B, d ≤ allocated b) :
    d ^ B.card ≤ ∏ b ∈ B, allocated b := by
  classical
  induction B using Finset.induction_on with
  | empty => simp
  | @insert b B hb ih =>
      have hhead : d ≤ allocated b := hlower b (by simp)
      have htail : ∀ x ∈ B, d ≤ allocated x := by
        intro x hx
        exact hlower x (by simp [hx])
      have hprod := ih htail
      rw [Finset.card_insert_of_not_mem hb, Finset.prod_insert hb, pow_succ]
      simpa only [mul_comm] using Nat.mul_le_mul hprod hhead

/-- One selected position carries a factor d whose m-th power does
not exceed the product of ALL m assigned factors. The allocation
may contain repeated factors, including powers of a given prime. -/
theorem exists_min_allocated_factor
    (B : Finset ℕ) (allocated : ℕ → ℕ) (hB : B.Nonempty) :
    ∃ b ∈ B, (∀ x ∈ B, allocated b ≤ allocated x) ∧
      (allocated b) ^ B.card ≤ ∏ x ∈ B, allocated x := by
  classical
  obtain ⟨b, hb, hmin⟩ := B.exists_min_image allocated hB
  exact ⟨b, hb, hmin, uniform_power_le_product B allocated (allocated b) hmin⟩

/-- Integer-only multiplicity estimate. Write m=2n-1, with n=k+1.
The first premise is the product budget from the m selected allocations;
the second comes from the forced-multiple replacement inequality.
If p² ≤ M, no prime can occur only once in a minimal failure. -/
theorem multiplicity_at_least_two
    (p d M E k : ℕ)
    (hp : 0 < p)
    (hroot : p * p ≤ M)
    (hbudget : p * d ^ (2 * k + 1) ≤ M ^ (k + 1))
    (hforce : M < p * d * E) :
    2 ≤ E := by
  have hEpos : 0 < E := by
    by_contra h
    have hz : E = 0 := by omega
    subst E
    simp at hforce
  by_contra hnot
  have heq : E = 1 := by omega
  subst E
  have hf : M < p * d := by simpa using hforce
  have hexp : p ^ (2 * k + 1) = p * (p * p) ^ k := by
    calc
      p ^ (2 * k + 1) = p ^ (k + k + 1) := by congr 1; omega
      _ = p ^ (k + k) * p := by rw [pow_succ]
      _ = (p ^ k * p ^ k) * p := by rw [pow_add]
      _ = p * (p * p) ^ k := by rw [mul_pow]; ac_rfl
  have hdecompose :
      (p * d) ^ (2 * k + 1) =
        (p * d ^ (2 * k + 1)) * (p * p) ^ k := by
    rw [mul_pow, hexp]
    ac_rfl
  have hpower : (p * p) ^ k ≤ M ^ k :=
    Nat.pow_le_pow_left hroot k
  have hproduct : (p * d ^ (2 * k + 1)) * (p * p) ^ k ≤
      M ^ (k + 1) * M ^ k :=
    Nat.mul_le_mul hbudget hpower
  have hEqRight : M ^ (k + 1) * M ^ k = M ^ (2 * k + 1) := by
    rw [← pow_add]
    congr 1
    omega
  have hstrict : M ^ (2 * k + 1) < (p * d) ^ (2 * k + 1) :=
    Nat.pow_lt_pow_left hf (by omega)
  have hback : (p * d) ^ (2 * k + 1) ≤ M ^ (2 * k + 1) := by
    rw [hdecompose, ← hEqRight]
    exact hproduct
  exact (Nat.not_lt.mpr hback) hstrict

#print axioms exists_min_allocated_factor
#print axioms multiplicity_at_least_two

end Erdos708.MinAllocatedFactor
