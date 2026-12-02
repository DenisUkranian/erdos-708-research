import Lean

namespace Erdos708.RankSevenDegreeFour

def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _+1 => 0
  | n+1, k+1 => choose n k + choose n (k+1)

def targetLoad (n : Nat) : Rat := (n : Rat)/3

theorem rankSevenObstruction (a : Rat)
    (source : targetLoad 7 - 2 ≤ (choose 7 4 : Rat)*a)
    (target : (choose 11 4 : Rat)*a ≤ targetLoad 11 - 1) : False := by
  change (7 : Rat)/3 - 2 ≤ 35*a at source
  change 330*a ≤ (11 : Rat)/3 - 1 at target
  grind

#print axioms rankSevenObstruction

end Erdos708.RankSevenDegreeFour
