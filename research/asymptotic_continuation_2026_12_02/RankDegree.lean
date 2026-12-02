import Std
import Lean

namespace Erdos708.RankDegree

def triples (n : Nat) : Nat := n*(n-1)*(n-2)/6

theorem forced_degree_three_failure (a : Rat) (h : 10*a ≥ 1/2) :
    84*a > 7/2 := by grind

theorem all_smaller_masks :
    ∀ k : Fin 9,
      (triples k.val : Int) ≤ max 0 (10*(k.val : Int)-20) ∧
      (k.val ≤ 5 → max 0 (10*(k.val : Int)-40) ≤ (triples k.val : Int)) := by
  decide

#print axioms forced_degree_three_failure
#print axioms all_smaller_masks
end Erdos708.RankDegree
