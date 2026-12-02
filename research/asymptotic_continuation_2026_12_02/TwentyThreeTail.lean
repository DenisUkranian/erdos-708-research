import Std
import Lean

/-!
Finite exact certificate for the two-dimensional good-label budget at
relative cost 23/100. The bounds on real integrals and monotone extension
from the cells are given in TwentyThreeTail.md.
-/
namespace Erdos708.TwentyThreeTail

def logLo (x : Rat) : Rat :=
  let z := (x-1)/(x+1)
  ((List.range 16).map fun k => 2*z^(2*k+1)/((2*k+1 : Nat) : Rat)).sum

def logHi (x : Rat) : Rat :=
  let z := (x-1)/(x+1)
  logLo x + 2*z^33/(33*(1-z*z))

theorem log_ceiling_inputs :
    logHi (50/23) < 777/1000 ∧ logHi (77/46) < 516/1000 ∧
    logHi (54/23) < 854/1000 ∧ logHi (27/25) < 77/1000 ∧
    logHi (27/23) < 161/1000 ∧ logHi (31/23) < 300/1000 ∧
    logHi (3/2) < 406/1000 ∧ logHi (100/69) < 372/1000 ∧
    logHi (77/50) < 432/1000 ∧ logHi (4/3) < 2877/10000 := by
  decide +kernel

theorem charge_constants :
    (854/1000 : Rat) + 77/1000 + (3/10)^2/2 < 1 ∧
    (77/1000 : Rat)*(161/1000)+(3/10)^3/6 < 17/1000 ∧
    (1493/10000 : Rat) ≤ 23/154 ∧
    (646/10000 : Rat) ≤ 1150/17787 ∧
    (258/10000 : Rat) ≤ 23575/913066 := by decide +kernel

def low (a : Rat) : Rat :=
  568/1000+(1493/10000)*a+(646/10000)*a^2+(258/10000)*a^3

def high (a : Rat) : Rat :=
  7123/10000+a/4+a^2/8+a^3/16

def lbin (i : Nat) : Rat :=
  let x : Rat := (i+24 : Nat)
  let y : Rat := (i+23 : Nat)
  ((10^5*logLo (x/y)).floor : Rat)/10^5

def ubin (i : Nat) : Rat :=
  let x : Rat := (i+24 : Nat)
  ((10^5*logHi (50/x)).ceil : Rat)/10^5

def binbounds : Array (Rat × Rat) :=
  ((List.range 27).map fun i => (lbin i,ubin i)).toArray

def binqty (s : Rat) (i : Nat) : Rat :=
  let (l,u) := binbounds[i]!
  min l (max 0 (s-u))

-- Each triple of cost-bin upper endpoints summing to at most 1 is feasible.
-- This quantity is twice the lower bound for the unordered triple moment.
def twiceTriple (s : Rat) : Rat :=
  let q := ((List.range 27).map fun i => binqty s i).toArray
  (((List.range 27).map fun i =>
    ((List.range 27).map fun j =>
      ((List.range (min 27 (29-i-j))).map fun k => q[i]! * q[j]! * q[k]!).sum).sum).sum)/3

def vcap (s : Rat) : Rat := min (516/1000) (777/1000-s)

def lb (s0 s1 r0 r1 ratioTriple : Rat) : Rat :=
  let v := vcap s0
  r0*low (s0*r0)+(1-r1)*high (s0*(1-r1))-s1-
  (v+r0*(v^2-v))/2-(777/1000-s0)^2/2-17/1000+
  max (s0^2*r0^3/3) ratioTriple-
  r1*(min (s1*r1) (3/10))^3/8

def goodCell (i j : Nat) (s0 s1 ratioTriple : Rat) : Bool :=
  let _ := i
  let r0 : Rat := (j : Rat)/200
  let r1 : Rat := ((j+1 : Nat) : Rat)/200
  decide (s0*r0 > 372/1000 ∨ s0*(1-r1)>406/1000 ∨
          lb s0 s1 r0 r1 ratioTriple ≥ 1/250)

def goodRow (i : Nat) : Bool :=
  let s0 : Rat := (i : Rat)/400
  let s1 : Rat := min (((i+1 : Nat) : Rat)/400) (777/1000)
  let ratio := twiceTriple s0/s1
  (List.range 200).all fun j => goodCell i j s0 s1 ratio

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem good_cells : (List.range 311).all goodRow = true := by native_decide

#print axioms log_ceiling_inputs
#print axioms charge_constants
#print axioms good_cells

end Erdos708.TwentyThreeTail
