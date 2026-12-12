import IntervalSupply

/-! A product comparison for a list of prime occurrences. The cost of
each occurrence is measured in integer units. Repeated bases are allowed. -/
namespace Erdos708.IntegralBound

private theorem product_mass_power (xs : List Nat) (cost E : Nat → Nat) (M B : Nat)
    (hp : ∀ p ∈ xs, 0 < p) (growth : ∀ p ∈ xs, M ≤ p^(E p))
    (cap : ∀ p ∈ xs, E p * cost p ≤ B) :
    M^(xs.map cost).sum ≤ (product xs)^B := by
  induction xs with
  | nil => simp [product]
  | cons p ps ih =>
    rw [List.map_cons, List.sum_cons, Nat.pow_add, product, Nat.mul_pow]
    apply Nat.mul_le_mul
    · have h := Nat.pow_le_pow_left (growth p (by simp)) (cost p)
      rw [← Nat.pow_mul] at h
      exact Nat.le_trans h (Nat.pow_le_pow_right (hp p (by simp)) (cap p (by simp)))
    · exact ih (fun q hq => hp q (by simp [hq]))
        (fun q hq => growth q (by simp [hq])) (fun q hq => cap q (by simp [hq]))

theorem product_mass (xs : List Nat) (cost E : Nat → Nat) (M B : Nat) (hM : 1 < M)
    (hp : ∀ p ∈ xs, 0 < p) (growth : ∀ p ∈ xs, M ≤ p^(E p))
    (cap : ∀ p ∈ xs, E p * cost p ≤ B) (size : product xs ≤ M) :
    (xs.map cost).sum ≤ B := by
  apply (Nat.pow_le_pow_iff_right hM).mp
  exact Nat.le_trans (product_mass_power xs cost E M B hp growth cap)
    (Nat.pow_le_pow_left size B)

theorem product_half_mass (xs : List Nat) (cost E : Nat → Nat) (M B : Nat) (hM : 1 < M)
    (hp : ∀ p ∈ xs, 0 < p) (growth : ∀ p ∈ xs, M ≤ p^(E p))
    (cap : ∀ p ∈ xs, E p * cost p ≤ B) (size : (product xs)^2 ≤ M) :
    2 * (xs.map cost).sum ≤ B := by
  apply (Nat.pow_le_pow_iff_right hM).mp
  have h := Nat.pow_le_pow_left (product_mass_power xs cost E M B hp growth cap) 2
  rw [← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm _ 2, Nat.mul_comm B 2,
    Nat.pow_mul (product xs)] at h
  exact Nat.le_trans h (Nat.pow_le_pow_left size B)

end Erdos708.IntegralBound
