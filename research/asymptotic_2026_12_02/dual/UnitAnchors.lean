import Std
import Lean

namespace Erdos708.UnitAnchors

def pos (x : Rat) : Rat := max 0 x

def sourceIncrement (d load : Rat) : Rat := pos (load-d)-pos (load-1-d)

def targetIncrement (d load : Rat) : Rat := pos (load+1-d)-pos (load-d)

theorem sourceCap (d load : Rat) :
    sourceIncrement d load ≤ 1 ∧ sourceIncrement d load ≤ pos (load-d) := by
  unfold sourceIncrement pos
  grind

theorem targetIdentity (d load : Rat) (hd : d ≤ 1) (hl : 0 ≤ load) :
    targetIncrement d load = 1-d+min load d := by
  unfold targetIncrement pos
  grind

theorem normalizedBound (d load v : Rat) (hd : 0 ≤ d) (hd' : d ≤ 1)
    (hm : load ≤ d*v+1-d ∨ 2 ≤ v) :
    sourceIncrement d load ≤ 1-d+d*pos (v-1) := by
  obtain ⟨hcap, hlin⟩ := sourceCap d load
  rcases hm with h | h
  · by_cases hb : v ≤ 1
    · have hmul : d*v ≤ d := by
        simpa using Rat.mul_le_mul_of_nonneg_left hb hd
      have hp : pos (v-1) = 0 := by unfold pos; grind
      have hpl : pos (load-d) ≤ 1-d := by unfold pos; grind
      rw [hp, Rat.mul_zero, Rat.add_zero]
      exact Rat.le_trans hlin hpl
    · have hv : 0 ≤ v-1 := by grind
      have hp : pos (v-1) = v-1 := by unfold pos; grind
      rw [hp]
      have hmul := Rat.mul_nonneg hd hv
      have hlin' : load-d ≤ 1-d+d*(v-1) := by grind
      have hpl : pos (load-d) ≤ 1-d+d*(v-1) := by unfold pos; grind
      exact Rat.le_trans hlin hpl
  · have h' : 1 ≤ v-1 := by grind
    have h'' : d ≤ d*(v-1) := by
      simpa using Rat.mul_le_mul_of_nonneg_left h' hd
    have hp : pos (v-1) = v-1 := by unfold pos; grind
    rw [hp]
    have hh : 1 ≤ 1-d+d*(v-1) := by grind
    exact Rat.le_trans hcap hh

theorem momentBudget (t b p : Rat) (ht : t ≤ 1) (hb : 0 ≤ b) :
    b*(t-p)+b*p-b ≤ 0 := by
  have hh : 0 ≤ 1-t := by grind
  have := Rat.mul_nonneg hb hh
  grind

#print axioms targetIdentity
#print axioms normalizedBound
#print axioms momentBudget
end Erdos708.UnitAnchors
