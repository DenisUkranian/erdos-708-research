import PriceReduction

namespace Erdos708.IntegralBound

/-- The source integer attached to a stock term. -/
def stockIndex (q p j : Nat) := if p = q then p^j else p^j*q

/-- Difference between the capped hinge at the raw price and at the capped price. -/
def priceGap (D : Int) (ps : List Nat) (z : Nat → Nat) (i : Nat) :=
  capped D (totalPrice ps z i) - siteWeight D ps z i

end Erdos708.IntegralBound
