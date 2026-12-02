import Std
import Lean

namespace Erdos708.MomentRoute

def pos (x : Rat) : Rat := max 0 x

theorem core_target (t w : Rat) (hw : 0 ≤ w) :
    pos (t+w-1) = pos (t-1) + pos (w - (1-min t 1)) := by
  unfold pos
  grind

theorem core_source (t w : Rat) :
    pos (t+w-2) ≤ pos (t-1) + pos (w-1-(1-min t 1)) := by
  unfold pos
  grind

theorem source_absorption (z : Rat) :
    z ≤ 2 + pos (z-2) := by
  unfold pos
  grind

theorem truncation_budget (d m : Nat) (h : 0 < d) (hd : d ≤ m) :
    m/d + 1 ≤ 2*(m/d) := by
  have hq : 1 ≤ m/d := Nat.le_div_iff_mul_le h |>.mpr (by simpa using hd)
  omega

#print axioms core_target
#print axioms core_source
#print axioms source_absorption
#print axioms truncation_budget
end Erdos708.MomentRoute
