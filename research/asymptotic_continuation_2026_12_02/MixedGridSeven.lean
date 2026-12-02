import Lean

namespace Erdos708.MixedGridSeven

structure Coefficients where
  single : Rat
  singlePairs : Rat
  edge : Rat
  edgeRoster : Rat
  edgeHeavy : Rat
  meetingEdges : Rat
  deriving Inhabited

def coefficients : List Coefficients :=
  [⟨1/3,1/15,3/10,1/15,1/15,0⟩,
   ⟨1/2,1/5,671/3420,137/4560,7/684,13/684⟩,
   ⟨1/2,1/6,1423/6840,89/3420,593/13680,137/13680⟩,
   ⟨1/2,41/228,59/304,83/3420,1133/13680,13/1710⟩,
   ⟨1/2,1/6,0,0,0,0⟩]

def pairs (n : Nat) : Nat := n*(n-1)/2

def degreeRanges (light edge : Nat) : List Nat :=
  let q := 2*edge/light
  let r := 2*edge%light
  [light*pairs q + r*q, min (pairs edge) (edge*(light-2))]

def score (p : Coefficients) (heavy light edge ov : Nat) : Rat :=
  let n : Rat := heavy+light
  p.single*heavy - p.singlePairs*(pairs heavy) +
    (p.edge-p.edgeRoster*(n-2)-p.edgeHeavy*heavy)*edge -
    p.meetingEdges*ov

def saturated (p : Coefficients) : Bool :=
  (List.range 11).all fun l => (List.range (11-l)).all fun k =>
    (List.range (pairs l+1)).all fun e => (degreeRanges l e).all fun ov =>
      decide (score p k l e ov ≤ 1 ∧ (k+l ≤ 6 → 0 ≤ score p k l e ov))

theorem saturated_table : coefficients.all saturated = true := by native_decide

def unsaturated (p : Coefficients) : Bool :=
  decide (2*p.single ≤ 1 ∧ p.edge ≤ 8*p.edgeRoster ∧
      p.single ≤ 9*p.singlePairs) &&
    (List.range 11).all fun n =>
      decide ((p.edge-p.edgeRoster*((n:Rat)-2))*(n:Rat)/2 ≤ 1)

theorem unsaturated_table : coefficients.all unsaturated = true := by native_decide

abbrev Pair := Nat × Nat

def pairList : List α → List (α × α)
  | [] => []
  | i::is => is.map (fun j => (i,j)) ++ pairList is

def complete (n : Nat) : List Pair := pairList (List.range n)

def starFour : List Pair := [(0,1),(0,2),(0,3)]

def trianglePlus (n : Nat) : List Pair :=
  complete 3 ++ (List.range n).map (fun i => (i,3))

structure Shape where
  counts : List Nat
  edges : List (List Pair)

def sourceShapes : List Shape :=
  [⟨[0,1,1], [[],[],[]]⟩, ⟨[0,1,2], [[],[],[]]⟩,
   ⟨[0,1,2], [[],[],complete 2]⟩,
   ⟨[0,1,2,2], [[],[],complete 2,complete 2]⟩] ++
  (([[],complete 2] : List (List Pair)).flatMap fun a =>
    ([[],complete 2,[(0,1),(0,2)],complete 3] : List (List Pair)).map fun b =>
      ⟨[0,1,2,3],[[],[],a,b]⟩) ++
  [⟨[0,1,2,3,4],[[],[],complete 2,[(0,1),(0,2)],starFour]⟩,
   ⟨[0,1,2,3,4],[[],[],complete 2,complete 3,starFour]⟩] ++
  ((List.range 4).map fun m =>
      ⟨[0,1,2,3,4],[[],[],complete 2,complete 3,trianglePlus m]⟩) ++
  [⟨[0,1,2,3,4,5],[[],[],complete 2,complete 3,complete 4,
      (complete 5).filter (· != (3,4))]⟩,
   ⟨[0,1,2,3,4,5],[[],[],complete 2,complete 3,complete 4,complete 5]⟩]

def rowIndex (num den : Nat) : Nat :=
  if 3*num < den then 0 else
    if 2*num < den then 1 else
      if 20*num < 13*den then 2 else
        if 5*num ≤ 4*den then 3 else 4

/-- The coefficient rows multiplied by 13680 in natural-number form. -/
def scaledRows : List (Nat × Nat × Nat × Nat × Nat × Nat) :=
  [(4560,912,4104,912,912,0),
   (6840,2736,2684,411,140,260),
   (6840,2280,2846,356,593,137),
   (6840,2460,2655,332,1133,104),
   (6840,2280,0,0,0,0)]

def scaledRowOK (entry : Coefficients × (Nat × Nat × Nat × Nat × Nat × Nat)) : Bool :=
  let (c,(a,b,s,f,g,h)) := entry
  decide (13680*c.single = (a : Rat) ∧ 13680*c.singlePairs = (b : Rat) ∧
    13680*c.edge = (s : Rat) ∧ 13680*c.edgeRoster = (f : Rat) ∧
    13680*c.edgeHeavy = (g : Rat) ∧ 13680*c.meetingEdges = (h : Rat))

theorem row_scale_check : (coefficients.zip scaledRows).all scaledRowOK = true :=
  by decide +kernel

theorem quotient_scale_check :
    (List.range 6).all (fun i => 60 % (i+1) == 0) = true := by decide

/-- Numerator of the root charge over the common denominator 13680*60*den.
The factor 60 is divisible by every positive denominator t or t-e_i, in price numerators. -/
def rooted (den : Nat) (w : Array Nat) (j n : Nat) (ps : List Pair) : Int :=
  let t := w[j]!
  if t == 0 then 0 else
  let (a,b,c,f,g,h) := scaledRows[rowIndex t den]!
  let u (i : Nat) : Nat := min t (2*(w[i]!+t-den))
  let E := ((List.range n).map u).sum
  let v (ij : Pair) : Nat := min t (w[ij.1]!+w[ij.2]!+t-den) - u ij.1 - u ij.2
  let meet (edges : Pair × Pair) : Nat :=
    let (ij,ik) := edges
    let m := if ij.1 == ik.1 || ij.1 == ik.2 then some ij.1
             else if ij.2 == ik.1 || ij.2 == ik.2 then some ij.2
             else none
    match m with
    | none => 0
    | some i => if u i == t then 0 else v ij * v ik * (60/(t-u i))
  let singles : Nat := a*E*60
  let singlePairs : Nat := b*((complete n).map (fun (i,l) => u i*u l)).sum*(60/t)
  let edge : Nat := ((ps.map v).sum)*60
  let edgeHeavy : Nat := g*(ps.map (fun ij => v ij*(E-u ij.1-u ij.2))).sum*(60/t)
  let meeting : Nat := h*((pairList ps).map meet).sum
  (singles : Int) - (singlePairs : Int)
    + ((c : Int) - (f : Int)*((n : Int)-2))*(edge : Int)
    - (edgeHeavy : Int) - (meeting : Int)

def sourcePaid (den : Nat) (sh : Shape) (w : Array Nat) : Bool :=
  let sum := w.toList.sum
  if sum ≤ 2*den then true else
    let G := ((sh.counts.zip sh.edges).zipIdx.map
      (fun ((n,ps),j) => rooted den w j n ps)).sum
    decide ((((sum-2*den)*13680*60 : Nat) : Int) ≤ G)

def sourceGrid (den : Nat) (sh : Shape) : Nat → Array Nat → Bool
  | 0, w => sourcePaid den sh w
  | r+1, w => (List.range (den+1)).all
    (fun i => sourceGrid den sh r (w.push i))

def denominatorOK (den : Nat) : Bool :=
  sourceShapes.all (fun sh => sourceGrid den sh sh.counts.length #[])

theorem denominators_one_to_six : ([1,2,3,4,5,6] : List Nat).all denominatorOK = true :=
  by native_decide

def bandsPaid (sh : Shape) (w : Array Nat) : Bool :=
  let sum := w.toList.sum
  if sum < 12 || (w == #[1,1,5,5] && sh.counts == [0,1,2,2]) then true else
    let G := ((sh.counts.zip sh.edges).zipIdx.map
      (fun ((n,ps),j) => rooted 6 w j n ps)).sum
    decide ((((sum-12)*13680*60 + 13680*30 : Nat) : Int) ≤ G)

def bandsGrid (sh : Shape) : Nat → Array Nat → Bool
  | 0, w => bandsPaid sh w
  | r+1, w => ([1,5] : List Nat).all
    (fun i => bandsGrid sh r (w.push i))

theorem band_margin : sourceShapes.all (fun sh => bandsGrid sh sh.counts.length #[]) = true :=
  by native_decide

def sensitivity (p : Coefficients) (n : Nat) : Rat :=
  4*n*p.single + 9*(pairs n)*p.singlePairs +
    11*(pairs n)*max (p.edge-p.edgeRoster*((n:Rat)-2))
      (p.edgeRoster*((n:Rat)-2)-p.edge) +
    16*((n-2 : Nat) : Rat)*(pairs n)*p.edgeHeavy

def bandSensitivityOK (entry : Nat × Nat) : Bool :=
  let (n,budget) := entry
  decide (sensitivity coefficients[0]! n ≤ (budget : Rat) ∧
    sensitivity coefficients[4]! n ≤ (budget : Rat))

theorem band_sensitivity :
    [(0,0),(1,2),(2,7),(3,17),(4,33),(5,56)].all bandSensitivityOK = true :=
  by decide +kernel

theorem band_constants :
    (121 : Rat)/2000 < 1/12 ∧
      ((36 : Rat)/100000) / (1-(42 : Rat)/100000) < 1/2000 := by decide +kernel

#print axioms row_scale_check
#print axioms quotient_scale_check
#print axioms saturated_table
#print axioms unsaturated_table
#print axioms denominators_one_to_six
#print axioms band_margin
#print axioms band_sensitivity
#print axioms band_constants

end Erdos708.MixedGridSeven
