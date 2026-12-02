import Std

namespace Erdos708.GuardedSpan

def costs : List Nat := [9, 15, 16, 22, 23, 24, 25]
def prices : List Nat := [10, 25, 5, 30, 80, 70, 85]
def labels := List.range 7
def masks := List.range 128

def members (b : Nat) := labels.filter (fun j => b.testBit j)

def sumLabels (data : List Nat) (b : Nat) : Nat :=
  ((members b).map (fun j => data[j]!)).sum

def mask (names : List Nat) := (names.map (fun j => 2^j)).sum

def source : List Nat :=
  [[0,2,3], [0,2,3], [0,2,3,4,5], [0,2,3,4,6], [5,6], [5,6],
   [0,4,5,6], [2,4,5,6], [3,4,5,6],
   [0], [0], [2], [2], [3], [3], [], []].map mask

def target : List Nat :=
  [[0,4], [2,4], [3,4], [0,2,3,4], [0,2,3,4],
   [0,5], [2,5], [3,5], [0,2,3,5],
   [0,6], [2,6], [3,6], [0,2,3,6],
   [5], [5], [6], [6]].map mask

def leftHinge (b : Nat) := sumLabels prices b - 200
def rightHinge (b : Nat) := sumLabels prices b - 100

def subsets : List Nat → List (List Nat)
  | [] => [[]]
  | j::rest =>
    let tail := subsets rest
    tail ++ tail.map (j :: ·)

def kept (r : Nat) (cost : Nat) (nextEven : Bool) : List Nat → Bool
  | [] => true
  | j::rest =>
    let newCost := cost + costs[j]!
    (!(nextEven && newCost + costs[j]! > r)) &&
    kept r newCost (!nextEven) rest

def emptiness (r : Nat) (present : List Nat) : Int :=
  ((subsets present).map (fun chosen =>
    if kept r 0 false chosen then
      if chosen.length % 2 = 0 then (1 : Int) else -1
    else 0)).sum

def forbidden (d : Nat) : List Nat :=
  let last := (members d).getLast!
  (List.range last).filter (fun j => !(d.testBit j))

def residual (q d : Nat) := 100 - costs[q]! - sumLabels costs d

def admissible (q d : Nat) : Bool :=
  (costs[q]! + sumLabels costs d ≤ 100) &&
  ((forbidden d).all (fun j => costs[j]! ≤ residual q d))

def atoms : List (Nat × Nat) :=
  labels.flatMap (fun q =>
     ((List.range (2^q)).filter (fun d => d != 0 && admissible q d)).map ((q, ·)))

def value (q d b : Nat) : Int :=
  if b.testBit q && (members d).all (fun j => b.testBit j) then
    emptiness (residual q d) (((forbidden d).filter (fun j => b.testBit j)).reverse)
  else 0

def sumsMatch (q d : Nat) : Bool :=
  (source.map (value q d)).sum == (target.map (value q d)).sum

def graphValue (b : Nat) : Nat :=
    (if b.testBit 4 && b.testBit 5 then 20 else 0)
  + (if b.testBit 4 && b.testBit 6 then 30 else 0)
  + (if b.testBit 5 && b.testBit 6 then 20 else 0)

theorem probability_and_singletons_match :
    source.length = target.length ∧
    labels.all (fun j => (source.filter (fun b => b.testBit j)).length ==
                          (target.filter (fun b => b.testBit j)).length) = true := by
  decide +kernel

theorem source_feasible : source.all (fun b => sumLabels costs b ≤ 100) = true := by decide +kernel
theorem atom_exact_balance :
    atoms.all (fun (q,d) => sumsMatch q d) = true := by decide +kernel
theorem scored_hinges :
    (source.map leftHinge).sum = 160 ∧ (target.map rightHinge).sum = 120 := by decide +kernel
theorem graph_containment :
    (23+24 ≤ 100) ∧ (23+25 ≤ 100) ∧ (24+25 ≤ 100) := by decide
theorem graph_certificate :
    masks.all (fun b =>
      (graphValue b ≤ rightHinge b) &&
      (sumLabels costs b > 100 || leftHinge b ≤ graphValue b)) = true := by decide +kernel

#print axioms atom_exact_balance
#print axioms scored_hinges
#print axioms graph_certificate
end Erdos708.GuardedSpan
