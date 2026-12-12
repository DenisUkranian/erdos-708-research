import ForcedReplacement
import MinAllocatedFactor

/-!
First nontrivial global consequence of the minimal-divisor replacement
argument, entirely with NATURAL-NUMBER arithmetic.  It proves the
E_p >= 2 part of manuscript Lemma 2 for p² <= M, given the already
available minimality/allocations/selected p-valuation/product budget.
-/
namespace Erdos708.SmallPrimeMultiplicity
open Finset Erdos708.ForcedReplacement Erdos708.MinAllocatedFactor

theorem exponent_at_least_two_of_minimal_failure
    (s M D E p k : ℕ) (hp : p.Prime) (hE : 0 < E)
    (hsmall : p * p ≤ M)
    (B : Finset ℕ) (hne : B.Nonempty)
    (hcount : B.card = 2*k+1)
    (hBI : B ⊆ Ioc s (s+M))
    (allocated : ℕ → ℕ)
    (hallocpos : ∀ y ∈ B, 0 < allocated y)
    (halloc : ∀ y ∈ B, allocated y ∣ y)
    (hD : D ∣ p * ∏ y ∈ B, allocated y)
    (hbudget : p * (∏ y ∈ B, allocated y) ≤ M^(k+1))
    (hfail : ∀ C : Finset ℕ, C ⊆ Ioc s (s+M) →
      C.card ≤ B.card → ¬ D ∣ ∏ y ∈ C, y)
    (hexact : (∑ y ∈ B, y.factorization p) = E-1) :
    2 ≤ E := by
  obtain ⟨b,hb,hmin,hpower⟩ :=
    exists_min_allocated_factor B allocated hne
  have hd : 0 < allocated b := hallocpos b hb
  have hpow : p * allocated b ^ (2*k+1) ≤ M^(k+1) := by
    calc
      p * allocated b ^ (2*k+1) = p * allocated b ^ B.card := by rw [hcount]
      _ ≤ p * ∏ y ∈ B, allocated y := Nat.mul_le_mul_left p hpower
      _ ≤ M^(k+1) := hbudget
  have hforced : M < (p * allocated b) * E :=
    forced_integer_product_bound s M D E p b hp hE B hBI hb allocated
      hd halloc hD hfail hexact
  exact multiplicity_at_least_two p (allocated b) M E k
    hp.pos hsmall hpow (by simpa [Nat.mul_assoc] using hforced)

#print axioms exponent_at_least_two_of_minimal_failure
end Erdos708.SmallPrimeMultiplicity
