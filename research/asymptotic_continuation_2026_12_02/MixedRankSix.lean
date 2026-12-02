import Lean

namespace Erdos708.MixedRankSix

abbrev Pair := Nat × Nat

structure Shape where
  predecessorCounts : List Nat
  halfBudgetPairs : List (List Pair)

def shapes : List Shape :=
  [⟨[0,1,1], [[],[],[]]⟩,
   ⟨[0,1,2], [[],[],[]]⟩,
   ⟨[0,1,2,2], [[],[],[],[]]⟩,
   ⟨[0,1,2,3], [[],[],[],[]]⟩,
   ⟨[0,1,2,3,3],
     [[],[],[(0,1)],[(0,1),(0,2),(1,2)],[(0,1),(0,2),(1,2)]]⟩,
   ⟨[0,1,2,3,4],
     [[],[],[(0,1)],[(0,1),(0,2),(1,2)],[(0,1),(0,2),(1,2)]]⟩,
   ⟨[0,1,2,3,4],
     [[],[],[(0,1)],[(0,1),(0,2)],[(0,1),(0,2),(0,3)]]⟩]

/-- The ratio is the Cauchy lower bound for one root multiplied by 10d. -/
def sourceRoot (d : Nat) (nums : Array Nat) (q n : Nat) (ps : List Pair) :
    Int × Int :=
  let t := nums[q]!
  if t == 0 then (0,1)
  else
    let e (i : Nat) := nums[i]! + t - d
    let s := ((List.range n).map e).sum
    let k := max 1 ((List.range n).filter (fun i => nums[i]! + t ≥ d)).length
    let v : Nat := (ps.map (fun (i,j) =>
      min t (t+nums[i]!+nums[j]!-d) - (e i + e j))).sum
    let den := 2*k*t
    (((6*s+(5-n)*v)*den : Int) - (3*(k-1)*s*s : Nat), den)

def sourcePaid (d : Nat) (sh : Shape) (nums : Array Nat) : Bool :=
  if (nums.toList.sum < 2*d) then true
  else
    let z := (sh.predecessorCounts.zip sh.halfBudgetPairs).zipIdx.foldl
      (fun (num,den) ((n,ps),q) =>
        let (a,b) := sourceRoot d nums q n ps
        (num*b+a*den,den*b)) (0,1)
    let (num,den) := z
    decide ((10*(nums.toList.sum-2*d) : Nat)*(den : Int) ≤ num)

def walkGrid (d : Nat) (sh : Shape) : Nat → Array Nat → Bool
  | 0, nums => sourcePaid d sh nums
  | r+1, nums =>
    (List.range (d+1)).all (fun a => walkGrid d sh r (nums.push a))

def sourceGrid (d : Nat) : Bool :=
  shapes.all (fun sh => walkGrid d sh sh.predecessorCounts.length #[])

theorem source_grid_four : sourceGrid 4 = true := by native_decide

theorem source_grid_five : sourceGrid 5 = true := by native_decide

theorem source_grid_six : sourceGrid 6 = true := by native_decide

def pairs (n : Nat) : Nat := n*(n-1)/2

/-- When the root is saturated, the target charge is at most 10 times its budget. -/
def saturatedTable : Bool :=
  (List.range 6).all (fun n =>
    (List.range (n+1)).all (fun k =>
      decide (3*k*(5-k) + 2*(5-n)*pairs (n-k) ≤ 20)))

theorem saturated_check : saturatedTable = true := by decide

/-- The two endpoints used for an unsaturated root are at most 1. -/
def unsaturatedTable : Bool :=
  (List.range 6).all (fun n =>
    if n == 0 then true else
    decide ((5-n)*pairs n ≤ 10 ∧ 6+(5-n)*(pairs n-(n-1)) ≤ 10))

theorem unsaturated_check : unsaturatedTable = true := by decide


theorem rank_five_pairs (a b c d e : Rat)
    (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) (hde : d ≤ e)
    (hs : a + b + c + d + e ≤ 1) :
    2*(a+b)+c ≤ 1 ∧ 2*(a+b)+d ≤ 1 ∧ 2*(a+c)+d ≤ 1 ∧
    2*(a+b)+e ≤ 1 ∧ 2*(a+c)+e ≤ 1 ∧
    (2*(b+c)+e ≤ 1 ∨ 2*(a+d)+e ≤ 1) := by grind

theorem rank_five_missing_penultimate (a b c d e : Rat)
    (ha : 0 ≤ a) (hde : d ≤ e) (hs : a + b + c + d + e ≤ 1) (hm : 1 < 2*d+e) :
    2*(b+c)+d ≤ 1 ∧ 2*(b+c)+e ≤ 1 := by grind

#print axioms source_grid_four
#print axioms source_grid_five
#print axioms source_grid_six
#print axioms rank_five_pairs
#print axioms rank_five_missing_penultimate
#print axioms saturated_check
#print axioms unsaturated_check

end Erdos708.MixedRankSix
