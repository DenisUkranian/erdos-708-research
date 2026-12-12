import Mathlib.Tactic

namespace Erdos708.IntegralBound

/-- Two prime occurrences (possibly equal) with a small residual factor. -/
def IsTwin (M t a : ℕ) : Prop :=
  ∃ p q r : ℕ, a = p * q * r ∧ p.Prime ∧ q.Prime ∧ t ≤ p ∧ t ≤ q ∧ t * r^2 ≤ M

end Erdos708.IntegralBound
