import BaseHall

namespace Erdos708.IntegralBound
open Finset

/-- The bank of d, minus the banks of earlier requests in this order. -/
def privateBank (M s d : Nat) (prev : List Nat) :=
  baseBank M s d \ prev.toFinset.biUnion (baseBank M s)

end Erdos708.IntegralBound
