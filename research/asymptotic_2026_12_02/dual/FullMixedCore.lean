import Std
import Lean

namespace Erdos708.FullMixedCore

def upper : Rat := 127/100
def scaleHigh : Rat := 799/800
def cushion : Rat := 1/200
def alpha : Rat := (7/10 : Rat)^2/2-(7/10 : Rat)^3/6

def cellLeft (j : Nat) : Rat := 1/2+(j:Rat)/16

def cellRight (j : Nat) : Rat := 1/2+((j:Rat)+1)/16

def expBound (a : Rat) : Rat := (7/20)/a

def lambdaMax (b : Rat) : Rat := min upper (1+b/2)

def hMax (b lam : Rat) : Rat := min (upper-lam) ((b+b*b/2-b*lam)/scaleHigh)

def clamp (x cap : Rat) : Rat := min cap (max 0 x)

def insertCut (x : Rat) : List Rat → List Rat
  | [] => [x]
  | y::ys => if x ≤ y then x::y::ys else y::insertCut x ys

def cuts (e b : Rat) : List Rat :=
  let lim := lambdaMax b
  let off := e+9/20
  let switch := if b=scaleHigh then lim else (scaleHigh*upper-b-b*b/2)/(scaleHigh-b)
  [0,lim,clamp e lim,clamp off lim,clamp (e+off) lim,clamp switch lim].foldr insertCut []

def knots (e lam : Rat) : Array Rat :=
  let k := max 0 (lam-e)
  let l := min lam (e+9/20)
  #[0,min k l,max k l,lam]

def kTerm (e g lam c : Rat) : Rat :=
  c*(g*min lam (c+e)+(1-g)*c/2-1+cushion)-alpha*max 0 (c-e-9/20)

def coefficients (e b lam : Rat) (i j : Nat) : Array Rat :=
  let h := hMax b lam
  let g := 2*b/3
  let a := (knots e lam)[i]!
  let c := (knots e lam)[j]!
  let A := kTerm e g lam c+c*h/2
  let B := kTerm e g lam a-kTerm e g lam c
  let C := (min lam (a+e)-1+a-c+cushion)*h
  #[A,A+B/3,A+2*B/3+C/6,A+B+C/2+h*h/3]

def checkCell (e b l r : Rat) : Bool :=
  (List.range 4).all fun i =>
    (List.range (i+1)).all fun j =>
      (List.range 4).all fun k =>
        let A := (coefficients e b l i j)[k]!
        let B := (coefficients e b ((l+r)/2) i j)[k]!
        let C := (coefficients e b r i j)[k]!
        decide (A≤0 ∧ 2*B-(A+C)/2≤0 ∧ C≤0)

def checkOffsetCell (j : Nat) : Bool :=
  let e := expBound (cellLeft j)
  let b := cellRight j
  let edges := cuts e b
  (edges.zip (edges.drop 1)).all fun (l,r) => checkCell e b l r

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 20000 in
set_option cbv.maxSteps 2000000 in
theorem all_offset_cells : (List.range 8).all checkOffsetCell = true := by
  first | decide +kernel | cbv


theorem cap_monotone (a b lam : Rat)
    (ha : 1/2 ≤ a) (hab : a ≤ b) (hlam : lam ≤ upper) :
    a+a*a/2-a*lam ≤ b+b*b/2-b*lam := by
  have hv : 0 ≤ 1+(a+b)/2-lam := by unfold upper at hlam; grind
  have hw : 0 ≤ b-a := by grind
  have hp := Rat.mul_nonneg hw hv
  grind

theorem offset_room :
    (0:Rat) < 3-317/250 ∧ (3-317/250 : Rat)^2<3 ∧
      (317/250 : Rat)/scaleHigh < upper := by decide +kernel

#print axioms all_offset_cells
#print axioms cap_monotone
#print axioms offset_room

end Erdos708.FullMixedCore
