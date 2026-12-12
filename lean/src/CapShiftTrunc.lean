import CapShiftFG

namespace Erdos708.IntegralBound.CapShift

def divBit (p x : Nat) : Nat := if x % p = 0 then 1 else 0

def trunc (x : Nat) : Nat :=
  128 / 2 ^ (divBit 2 x + divBit 4 x + divBit 8 x +
             divBit 3 x + divBit 9 x + divBit 5 x + divBit 7 x)

def half (p : Nat) (f : Nat → ℚ) (x : Nat) := if p ∣ x then f x / 2 else f x

end Erdos708.IntegralBound.CapShift
