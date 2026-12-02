import Std

/-!
A finite obstruction to a one-spare *pointwise tail* transfer, even for
binary prices. Costs are in units of 1/12. All masks listed have unit
mass, so both laws normalize by 12. This does not refute the integrated
two-threshold hinge comparison.
-/
namespace Erdos708.OneSpareTail

def costs : List Nat := [2, 3, 7, 3, 7, 5]

def source : List Nat := [5, 6, 11, 12, 17, 18, 24, 35, 36, 41, 42, 48]

def target : List Nat := [0, 3, 9, 10, 21, 22, 28, 33, 34, 40, 43, 52]

def cost (b : Nat) : Nat :=
  ((List.range 6).map fun j => if b.testBit j then costs[j]! else 0).sum

def load (b : Nat) : Nat :=
  ((List.range 6).filter b.testBit).length

def moment (law : List Nat) (d : Nat) : Nat :=
  (law.filter fun b => (b &&& d) == d).length

theorem masses : source.length = 12 ∧ target.length = 12 := by decide

theorem supported : source.all (fun b => b < 64 && cost b ≤ 12) = true := by
  decide

theorem equalFeasibleMoments :
    ∀ d : Fin 64, cost d.val ≤ 12 → moment source d.val = moment target d.val := by
  decide

theorem failsOneSpareTail :
    (source.filter (fun b => load b ≥ 2)).length = 12 ∧
    (target.filter (fun b => load b ≥ 1)).length = 11 := by decide

theorem integratedHingesHere :
    (source.map (fun b => load b - 2)).sum = 4 ∧
    (target.map (fun b => load b - 1)).sum = 17 := by decide

theorem notFactorized :
    source.length * moment source 5 ≠ moment source 1 * moment source 4 := by
  decide

#print axioms equalFeasibleMoments
#print axioms failsOneSpareTail
#print axioms integratedHingesHere

end Erdos708.OneSpareTail
