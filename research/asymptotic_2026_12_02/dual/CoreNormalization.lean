import Std
import Lean

namespace Erdos708.CoreNormalization

def pos (x : Rat) : Rat := if 0 ≤ x then x else 0

theorem normalize (d u r : Rat) (hd : 0 ≤ d) (hd1 : d ≤ 1)
    (hr : 0 ≤ r) (hcap : 0 < r → 1 ≤ u) :
    pos (d*u+r-d) = r+d*pos (u-1) ∧
      pos (d*u+r-(1+d)) ≤ r+d*pos (u-2) := by
  constructor
  · by_cases hu : 1 ≤ u
    · have hu' : 0 ≤ u-1 := by grind
      have hp := Rat.mul_nonneg hd hu'
      have hn : 0 ≤ d*u+r-d := by grind
      simp [pos, hn, hu']
      grind
    · have hr0 : r = 0 := by grind
      have hu' : ¬0 ≤ u-1 := by grind
      have hp := Rat.mul_nonneg hd (show 0 ≤ 1-u by grind)
      have hn : d*u+r-d ≤ 0 := by grind
      apply Eq.trans (show pos (d*u+r-d) = 0 by
        unfold pos
        split <;> grind)
      simp [pos, hu', hr0] <;> grind
  · have hpos : 0 ≤ pos (u-2) := by unfold pos; split <;> grind
    have hdpos := Rat.mul_nonneg hd hpos
    have hlin : u-2 ≤ pos (u-2) := by unfold pos; split <;> grind
    have hgap := Rat.mul_nonneg hd (show 0 ≤ pos (u-2)-(u-2) by grind)
    have hright : 0 ≤ r+d*pos (u-2) := by grind
    have hleft : d*u+r-(1+d) ≤ r+d*pos (u-2) := by grind
    change (if 0 ≤ d*u+r-(1+d) then d*u+r-(1+d) else 0) ≤ r+d*pos (u-2)
    split <;> assumption

#print axioms normalize

end Erdos708.CoreNormalization
