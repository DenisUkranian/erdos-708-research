import Lean

set_option maxRecDepth 18000
set_option maxHeartbeats 30000000

namespace Erdos708.MixedThirdFiveSixths

def c2 (z : Nat) : Nat := z*(z-1)/2
def c3 (z : Nat) : Nat := z*(z-1)*(z-2)/6

def sourceScaled (z y k e : Nat) : Nat := e*k-2*(6-(z+y+1))
def targetScaled (z e : Nat) : Nat :=
  if z = 0 then 0 else if z = 1 then e-2 else e

def localOK (z y j v : Nat) : Bool :=
  let k := 1+j+v
  let d := sourceScaled z y k 3
  let e := sourceScaled z y k 4
  let c := 2*y+3*(j+v)
  let dzy := z*y
  decide (d ≤ k*(c2 z+dzy) ∧
    2*d ≤ k*(z+c3 z+dzy) ∧
    3*d ≤ k*(2*z+dzy) ∧
    15*d ≤ k*(2*z+5*c2 z+c+5*dzy) ∧
    360*d ≤ k*(108*c2 z+46*c+85*dzy) ∧
    5*e+5*k*c2 z ≤ k*(10*z+3*c3 z) ∧
    15*e ≤ k*(6*c2 z+4*c+4*dzy))

theorem local_checks : (List.range 8).all (fun z =>
    (List.range (z+1)).all fun j =>
      (List.range 2).all fun y =>
        (List.range (y+1)).all fun v => localOK z y j v) = true := by decide

def targetOK (z : Nat) : Bool :=
  decide (5*z ≤ 5*targetScaled z 3+c2 z ∧
    4*z ≤ 3*targetScaled z 3+c2 z+1 ∧
    3*z ≤ 3*min 2 z+c2 z ∧ 4*z ≤ 5*min 2 z+c2 z)

theorem target_checks : (List.range 8).all targetOK = true := by decide

def scale : Nat := 10000
def budget : Nat := 37890
def expMass : Nat := 6932

def grid15 (a b : Nat) : Bool :=
  let d := scale
  let c := budget-a
  let p := b*min expMass c
  let t1 := 360*a*d^2-36*b^2*d
  let t2 := 480*a*d^2-(120*d^3+60*b^2*d)
  let s1 := 180*b*d^2+30*b^3+180*p*d
  let s2 := 240*b*d^2+120*p*d
  let s3 := 48*b*d^2+60*b^2*d+48*c*d^2+120*p*d
  let s4 := 54*b^2*d+92*c*d^2+85*p*d
  let s := min s1 (min s2 (min s3 s4))
  decide (5000*(max t1 t2-s) > 720*d^3)

def grid2 (a b : Nat) : Bool :=
  let d := scale
  let c := budget-a
  let p := b*min expMass c
  let t1 := 720*a*d^2-120*b^2*d
  let t2 := 576*a*d^2-72*b^2*d
  let s := 72*b^2*d+192*c*d^2+96*p*d
  decide (10*(max t1 t2-s) > 720*d^3/2)

theorem grid15_initial : (List.range 275).all (fun i =>
    let a := 4000+20*i; grid15 a (a+20)) = true := by decide

theorem grid15_small_transition : (List.range 750).all (fun i =>
    let a := 9500+2*i; grid15 a (a+2)) = true := by decide

theorem grid15_final : (List.range 1345).all (fun i =>
    let a := 11000+20*i; grid15 a (min (a+20) budget)) = true := by decide

theorem grid2_all : (List.range 219).all (fun i =>
    let a := 16000+100*i; grid2 a (min (a+100) budget)) = true := by decide

theorem log_two_bound :
    (2 : Rat) < 1+6932/10000+(6932/10000)^2/2+(6932/10000)^3/6+
      (6932/10000)^4/24+(6932/10000)^5/120+(6932/10000)^6/720 := by cbv

theorem small_mass15 : (1-6932/10000 : Rat)/2 > (3/10)*(2/5) := by cbv

theorem small_mass2 : (8/5 : Rat) < 5/3 := by cbv

#print axioms local_checks
#print axioms target_checks
#print axioms grid15_initial
#print axioms grid15_small_transition
#print axioms grid15_final
#print axioms grid2_all
#print axioms log_two_bound
#print axioms small_mass15
#print axioms small_mass2

end Erdos708.MixedThirdFiveSixths
