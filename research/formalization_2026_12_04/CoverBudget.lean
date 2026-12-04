import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Order.Interval.Finset.Nat

namespace Erdos708.CoverBudget

open Finset

/-- Each positive interval of the required length has a product cover of
at most the stated size. -/
def PositiveSuffices (n k : ℕ) : Prop :=
  ∀ A : Finset ℕ, A.card = n → (∀ a ∈ A, 2 ≤ a) → ∀ s : ℕ, 1 ≤ s →
    ∃ B : Finset ℕ, B ⊆ Ico s (s + A.sup id) ∧ B.card ≤ k ∧
      (∏ a ∈ A, a) ∣ ∏ b ∈ B, b

#print axioms PositiveSuffices

end Erdos708.CoverBudget
