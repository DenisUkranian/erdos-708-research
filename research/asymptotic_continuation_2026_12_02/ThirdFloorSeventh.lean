import Lean

namespace Erdos708.ThirdFloorSeventh

structure Coefficients where
  single : Rat
  singlePairs : Rat
  edge : Rat
  edgeRoster : Rat
  edgeHeavy : Rat
  meetingEdges : Rat
  disjointEdges : Rat
  deriving Inhabited

def coefficients : List Coefficients :=
  [⟨1/2,1/5,3/10,1/15,1/12,0,0⟩,
   ⟨1/2,1/5,1/3,4/57,6/95,1/76,0⟩,
   ⟨1/2,7/38,1/3,1/24,11/120,1/24,0⟩,
   ⟨1/2,1/6,0,0,0,0,0⟩]

def pairs (n : Nat) : Nat := n*(n-1)/2

def degreeRanges (light edge : Nat) : List Nat :=
  let q := 2*edge/light
  let r := 2*edge%light
  [light*pairs q + r*q, min (pairs edge) (edge*(light-2))]

def score (p : Coefficients) (heavy light edge ov : Nat) : Rat :=
  let n : Rat := heavy+light
  p.single*heavy - p.singlePairs*(pairs heavy) +
    (p.edge-p.edgeRoster*(n-2)-p.edgeHeavy*heavy)*edge -
    p.meetingEdges*ov - p.disjointEdges*(pairs edge-ov)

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

def prices : Array Rat := #[1/3,1/2,2/3,1]

def pos (t : Rat) : Rat := max 0 t

def rooted (w : Array Nat) (j n : Nat) (ps : List Pair) : Rat :=
  let t := prices[w[j]!]!
  let wi (i : Nat) := prices[w[i]!]!
  let p := coefficients[w[j]!]!
  let u (i : Nat) := min t (2*pos (wi i+t-1))
  let E := ((List.range n).map u).sum
  let v (ij : Pair) : Rat := pos (min t (pos (wi ij.1+wi ij.2+t-1))-u ij.1-u ij.2)
  let meet (edges : Pair × Pair) : Rat :=
    let (ij,ik) := edges
    let m := if ij.1 == ik.1 || ij.1 == ik.2 then some ij.1
             else if ij.2 == ik.1 || ij.2 == ik.2 then some ij.2
             else none
    match m with
    | none => 0
    | some i => if u i == t then 0 else v ij*v ik/(t-u i)
  p.single*E - p.singlePairs*(((complete n).map fun (i,l) => u i*u l).sum)/t +
    (ps.map (fun ij => v ij*(p.edge-p.edgeRoster*((n:Rat)-2) -
      p.edgeHeavy*(E-u ij.1-u ij.2)/t))).sum -
    p.meetingEdges*(((pairList ps).map meet).sum)

def sourcePaid (sh : Shape) (w : Array Nat) : Bool :=
  let W : Rat := (w.toList.map (fun i => prices[i]!)).sum
  if W ≤ 2 then true else
    let G : Rat := ((sh.counts.zip sh.edges).zipIdx.map
      (fun ((n,ps),j) => rooted w j n ps)).sum
    decide (W-2 ≤ G)

def sourceGrid (sh : Shape) : Nat → Array Nat → Bool
  | 0, w => sourcePaid sh w
  | r+1, w => (List.range 4).all
    (fun i => sourceGrid sh r (w.push i))

theorem four_corner_sources :
    sourceShapes.all (fun sh => sourceGrid sh sh.counts.length #[]) = true := by
  native_decide

#print axioms saturated_table
#print axioms unsaturated_table
#print axioms four_corner_sources

end Erdos708.ThirdFloorSeventh
