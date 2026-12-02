import Lean

set_option maxRecDepth 12000
set_option maxHeartbeats 12000000

namespace Erdos708.MixedThirdNearUnit

def c2 (z : Nat) : Nat := z*(z-1)/2
def c3 (z : Nat) : Nat := z*(z-1)*(z-2)/6

def targetExtra (n e : Nat) : Nat :=
  (1000*n+e-3000)-(1000*n-3000)

theorem targetAllocation (n k e : Nat) (h : e ≤ 2000*k) :
    (if n ≤ 1 then 0 else if n = 2 then e-1000*k else e) ≤ targetExtra n e := by
  unfold targetExtra
  split
  · omega
  split
  · omega
  · omega

def sourceScaled (z y k e : Nat) : Nat := e*k-1000*(6-(z+y+1))

def targetScaled (z e : Nat) : Nat :=
  if z = 0 then 0 else if z = 1 then e-1000 else e

def localOK (z y j v e : Nat) : Bool :=
  let k := 1+j+v
  let d := sourceScaled z y k 2000
  let c := y+2*(j+v)
  decide (sourceScaled z y k e + (e-1500)*k*c2 z ≤
      k*((e-1000)*z+300*c3 z) ∧
    11*d ≤ 1000*k*(3*c2 z+2*y+2*c) ∧
    5*d ≤ 1000*k*(c2 z+3*y+c) ∧
    5*d ≤ 1000*k*(c2 z+4*c))

theorem local_checks : (List.range 6).all (fun z =>
    (List.range (z+1)).all fun j =>
      (List.range 2).all fun y =>
        (List.range (y+1)).all fun v =>
          [1990, 2000].all fun e => localOK z y j v e) = true := by decide

def targetOK (z e : Nat) : Bool :=
  decide (6*(e-1000)*z ≤ 6*targetScaled z e+(3*e-4000)*c2 z ∧
    3*z ≤ 3*min 2 z+c2 z ∧ 4*z ≤ 5*min 2 z+c2 z)

theorem target_checks : (List.range 8).all (fun z =>
    [1990, 2000].all fun e => targetOK z e) = true := by decide

def gridOK (i : Nat) : Bool :=
  let a := 1610+i
  let b := a+1
  let m := 3789-a
  let rho21 := if 3000 ≤ a then 9 else if 2000 ≤ a then 14 else 21
  let T₁ := 330*a*1000-55*b^2
  let T₂ := 264*a*1000-33*b^2
  let T := max T₁ T₂ * 199 * 21 - 330*1000^2*rho21
  let S₁ := 45*b^2*199+60*(198*694+200*m)*1000
  let S₂ := 33*b^2*199+66*(596*694+200*m)*1000
  let S₃ := 33*b^2*199+264*200*m*1000
  let S := min S₁ (min S₂ S₃) * 21
  decide (2000*(T-S) > 330*1000^2*199*21)

theorem grid : (List.range 2179).all gridOK = true := by decide

theorem log_two_bound :
    (2 : Rat) < 1+694/1000+(694/1000)^2/2+(694/1000)^3/6+
      (694/1000)^4/24+(694/1000)^5/120 := by cbv

theorem small_mass_coefficient : 25+3*(161/100 : Rat) < 15*(199/100) := by cbv

#print axioms targetAllocation
#print axioms local_checks
#print axioms target_checks
#print axioms grid
#print axioms log_two_bound
#print axioms small_mass_coefficient

end Erdos708.MixedThirdNearUnit
