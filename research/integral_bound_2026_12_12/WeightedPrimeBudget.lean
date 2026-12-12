import Mathlib.Tactic

/-!
Log-free, repetition-safe weighted prime budget.

For each occurrence t, assume a uniform integer denominator K:
 t.e * t.w = K, and p^e >= M.
If the product of *all occurrences*, counted with their multiplicities,
is at most M then the sum of their weighted shares t.w*t.v is <= K.

This is the exact integer analogue of
  sum_{p|b} v_p(b)/E_p <= 1
whenever p^E_p >= M and b <= M. No distinctness of primes or terms
is assumed, hence repeated factors are handled automatically.

There are NO real logarithms, analytic inequalities or rounding.
-/
namespace Erdos708.WeightedPrimeBudget

structure Term where
  p : ℕ
  e : ℕ
  v : ℕ
  w : ℕ
  deriving Repr

def productTerms (xs : List Term) : ℕ :=
  (xs.map (fun t => t.p ^ t.v)).prod

def costTerms (xs : List Term) : ℕ :=
  (xs.map (fun t => t.w * t.v)).sum

theorem weighted_product_inequality
    (M K : ℕ) (xs : List Term)
    (h : ∀ t ∈ xs, M ≤ t.p ^ t.e ∧ t.e * t.w = K) :
    M ^ (costTerms xs) ≤ (productTerms xs) ^ K := by
  induction xs with
  | nil => simp [costTerms, productTerms]
  | cons t ts ih =>
      have ht := h t (by simp)
      have htail : ∀ s ∈ ts, M ≤ s.p ^ s.e ∧ s.e * s.w = K := by
        intro s hs
        exact h s (by simp [hs])
      have hrest := ih htail
      have hexp : t.e * (t.w*t.v) = t.v * K := by
        calc
          t.e * (t.w*t.v) = (t.e*t.w)*t.v := by ring
          _ = K*t.v := by rw [ht.2]
          _ = t.v*K := by ring
      have hlocal : M^(t.w*t.v) ≤ (t.p^t.v)^K := by
        calc
          M^(t.w*t.v) ≤ (t.p^t.e)^(t.w*t.v) :=
            Nat.pow_le_pow_left ht.1 _
          _ = t.p^(t.e*(t.w*t.v)) := (pow_mul ..).symm
          _ = t.p^(t.v*K) := by rw [hexp]
          _ = (t.p^t.v)^K := pow_mul ..
      change M^(t.w*t.v + costTerms ts) ≤
          (t.p^t.v * productTerms ts)^K
      calc
        M^(t.w*t.v+costTerms ts) =
            M^(t.w*t.v) * M^(costTerms ts) := by rw [pow_add]
        _ ≤ (t.p^t.v)^K * (productTerms ts)^K :=
          Nat.mul_le_mul hlocal hrest
        _ = (t.p^t.v * productTerms ts)^K := by rw [mul_pow]

/-- Global version, including repeated primes: total weight <= K. -/
theorem weighted_sum_le_denominator
    (M K : ℕ) (xs : List Term)
    (hM : 2 ≤ M)
    (hprod : productTerms xs ≤ M)
    (h : ∀ t ∈ xs, M ≤ t.p ^ t.e ∧ t.e * t.w = K) :
    costTerms xs ≤ K := by
  have hfactor := weighted_product_inequality M K xs h
  have hupper : (productTerms xs)^K ≤ M^K :=
    Nat.pow_le_pow_left hprod K
  by_contra hn
  have hlt : K < costTerms xs := by omega
  have hstrict : M^K < M^(costTerms xs) :=
    Nat.pow_lt_pow_right (by omega : 1 < M) hlt
  omega

#print axioms weighted_product_inequality
#print axioms weighted_sum_le_denominator
end Erdos708.WeightedPrimeBudget
