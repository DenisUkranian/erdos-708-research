import Std

namespace Erdos708.RootedSeven

/-- Common denominator of the Taylor polynomial of degree nine at n / 1000. -/
def expDen : Nat := 362880 * 1000^9

def expNumer (n : Nat) : Nat :=
  362880*1000^9 + 362880*n*1000^8 + 181440*n^2*1000^7 +
  60480*n^3*1000^6 + 15120*n^4*1000^5 + 3024*n^5*1000^4 +
  504*n^6*1000^3 + 72*n^7*1000^2 + 9*n^8*1000 + n^9

def rankBounds : List Nat :=
  (List.range 35).map fun i => expNumer (20 * (i+1))

/-- Ordered rank rectangles whose upper endpoints leave strict slack. -/
def rectangles (s : Nat) : Nat :=
  (rankBounds.map fun left =>
    (rankBounds.filter fun right =>
      decide (left + right + expDen / 100000 ≤ expNumer s)).length).sum

def capNumer (n : Nat) : Nat :=
  72*1000^4 + 12*n^2*1000^2 - (48*n*1000^3 + n^4)

def rowCheck (i : Nat) : Bool :=
  let j := 960 + 4*i
  decide (2001 * 72*1000^4 * 5000 ≤ 2000 * capNumer (j+4) *
    (5000 + 5*j + rectangles j))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option cbv.maxSteps 50000000 in
theorem allRows : (List.range 35).all rowCheck = true := by cbv

theorem taylor_and_log_constants :
    1100^10 < 3 * 1000^10 ∧
    3 * 10 * 1000000 < 9 * 3628800 ∧
    3 * expDen < expNumer 1100 ∧
    expDen % 100000 = 0 := by cbv

/-- Below 24/25 the elementary two-term overlap already suffices. -/
theorem smallMass :
    (24/25 : Rat)+(24/25 : Rat)^3/24 < 1 := by cbv

#print axioms allRows
#print axioms taylor_and_log_constants
#print axioms smallMass
end Erdos708.RootedSeven
