import Std
import Lean

namespace Erdos708.PairSlackObstruction

def hinge (b : Rat) : Rat := max 0 (b-1)

def total (ws : List Rat) : Rat := ws.foldl (· + ·) 0

def budget (b : Rat) (ws : List Rat) : Rat :=
  hinge (b + total ws) - hinge b -
    ((ws.map (fun w => hinge (b+w)-hinge b)).foldl (· + ·) 0)

theorem pair_account (d ri rj : Rat) (hd : d ≠ 0) :
    d*d*(ri/d)*(rj/d)=ri*rj := by
  grind

theorem singleton_account (d r : Rat) (hd : d ≠ 0) :
    d*d*(r/d)+r*(1-d)=r := by
  grind

theorem empty_mass_nonneg (d m : Rat) (hd : 0 ≤ d) (hm : d ≤ m) (hm1 : m ≤ 1) :
    0 ≤ 1 - m*(1-d) - d*d := by
  have h := Rat.mul_nonneg hd (show 0 ≤ m-d by grind)
  grind

@[simp] theorem budget_empty (b : Rat) : budget b [] = 0 := by
  unfold budget total
  simp
  grind

@[simp] theorem budget_singleton (b w : Rat) : budget b [w] = 0 := by
  unfold budget total
  simp
  grind

theorem aggregate_hinge_le_price (b a : Rat) (ha : 0 ≤ a) :
    0 ≤ hinge (b+a)-hinge b ∧ hinge (b+a)-hinge b ≤ a := by
  unfold hinge
  grind

theorem specified_heavy_interaction (b : Rat) (hb : 2/5 ≤ b) :
    budget b [4/5,4/5] = max 0 (1-b) := by
  unfold budget total hinge
  simp
  grind

theorem band_compatibility (p q l : Rat)
    (hp : p ≤ 2/5) (hq : q ≤ 2/5) (hl : l ≤ 1/9) : p+q+l ≤ 1 := by
  grind

theorem three_heavies_incompatible (p q r : Rat)
    (hp : 3/8 < p) (hq : 3/8 < q) (hr : 3/8 < r) : 1 < p+q+r := by
  grind

theorem positive_triple_charge : max 0 (min (4/5 : Rat) (4/5)+2/5-1) = (1/5 : Rat) := by
  grind

#print axioms pair_account
#print axioms singleton_account
#print axioms empty_mass_nonneg
#print axioms budget_empty
#print axioms budget_singleton
#print axioms aggregate_hinge_le_price
#print axioms specified_heavy_interaction
#print axioms band_compatibility
#print axioms three_heavies_incompatible
#print axioms positive_triple_charge

end Erdos708.PairSlackObstruction
