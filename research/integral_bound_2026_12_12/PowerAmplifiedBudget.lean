import WeightedPrimeBudget
import Mathlib.Tactic

/-!
Amplified, repetition-safe prime budget at arbitrary integer strength r.

Suppose the product of all factors (p_i^v_i) is <= M and
each prime-power capacity satisfies p_i^e_i >= M^r.
For a common integer denominator K with e_i*w_i=K,
   r * sum_i(w_i*v_i) <= K.

This is a global integer version of normalized valuation mu(b)<=1/r,
with repetitions admitted. r=2 is precisely the useful half-budget
certificate in manuscript Lemma 3; r=1 recovers the original bound.
-/
namespace Erdos708.PowerAmplifiedBudget
open Erdos708.WeightedPrimeBudget

theorem amplified_weighted_budget
    (M K r : ℕ) (xs : List Term)
    (hM : 2 ≤ M)
    (hprod : productTerms xs ≤ M)
    (hterm : ∀ t ∈ xs, M^r ≤ t.p^t.e ∧ t.e*t.w=K) :
    r * costTerms xs ≤ K := by
  have hfactor : (M^r)^(costTerms xs) ≤ (productTerms xs)^K :=
    weighted_product_inequality (M^r) K xs hterm
  have hupper : (productTerms xs)^K ≤ M^K :=
    Nat.pow_le_pow_left hprod K
  have hmon : M^(r*costTerms xs) ≤ M^K := by
    calc
      M^(r*costTerms xs) = (M^r)^(costTerms xs) := by rw [pow_mul]
      _ ≤ (productTerms xs)^K := hfactor
      _ ≤ M^K := hupper
  by_contra hnot
  have hgt : K < r*costTerms xs := by omega
  have hstrict : M^K < M^(r*costTerms xs) :=
    Nat.pow_lt_pow_right (by omega : 1 < M) hgt
  omega

theorem half_weighted_budget
    (M K : ℕ) (xs : List Term)
    (hM : 2 ≤ M)
    (hprod : productTerms xs ≤ M)
    (hterm : ∀ t ∈ xs, M*M ≤ t.p^t.e ∧ t.e*t.w=K) :
    2*costTerms xs ≤ K := by
  have hh : ∀ t ∈ xs, M^2 ≤ t.p^t.e ∧ t.e*t.w=K := by
    intro t ht
    simpa [pow_two] using hterm t ht
  exact amplified_weighted_budget M K 2 xs hM hprod hh

#print axioms amplified_weighted_budget
#print axioms half_weighted_budget
end Erdos708.PowerAmplifiedBudget
