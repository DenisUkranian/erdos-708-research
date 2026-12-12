import BaseHallOrder

namespace Erdos708.IntegralBound
open Finset

/-- Upper bounds on the number of requests for each represented label. -/
abbrev HallTable := List (Nat × Nat)

/-- Nonnegative integer coefficients and the associated sequences of labels. -/
abbrev HallMix := List (Nat × List Nat)

def CoversTable (M : Nat) (t : HallTable) : Prop :=
  ∀ d ∈ (baseHard M).image baseLabel, ∃ u, (d,u) ∈ t ∧ baseDemand M d ≤ u

end Erdos708.IntegralBound
