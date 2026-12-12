import CapShiftExact
import CapShiftWindow

namespace Erdos708.IntegralBound.CapShift

/-- The second correction uses the shorter interval of quotients by 13.
It accounts for possible overlap with multiples of 11. -/
def maxWindow (n : Nat) : ℚ :=
  (winHi n : ℚ)/128 - (winLo (n/11) : ℚ)/256 -
    max 0 ((winLo (n/13) : ℚ)/128 - (winHi ((n/13+10)/11) : ℚ)/256) / 2

def scoreTest (t : Nat) : Bool :=
  decide (1 + 2 * score t ≤ (scaledA t : ℚ) / 128 - maxWindow (t+1))

set_option maxRecDepth 32000 in
set_option maxHeartbeats 4000000 in
theorem score_table : (List.range' 1 300).all scoreTest = true := by decide +kernel

theorem score_at (t : Nat) (ht : 1 ≤ t) (hu : t ≤ 300) :
    1 + 2 * score t ≤ (scaledA t : ℚ) / 128 - maxWindow (t+1) := by
  have h : t ∈ List.range' 1 300 := List.mem_range'_1.mpr (by omega)
  exact of_decide_eq_true (List.all_eq_true.mp score_table t h)

end Erdos708.IntegralBound.CapShift
