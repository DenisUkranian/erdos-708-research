import Std
import Lean

namespace Erdos708.TwoSpareAttachment

def pos (x : Rat) : Rat := if 0 ≤ x then x else 0
def incr (x w T : Rat) : Rat := pos (x+w-T) - pos (x-T)

/-- A hinge's marginal reward for a positive weight is nondecreasing in its base load. -/
theorem incr_mono (x y w T : Rat) (hxy : x ≤ y) (hw : 0 ≤ w) :
    incr x w T ≤ incr y w T := by
  unfold incr pos
  split <;> split <;> split <;> split <;> grind

/-- Actual target sites can pay all separate added labels at once. -/
theorem incr_superadd (x w v T : Rat) (hw : 0 ≤ w) (hv : 0 ≤ v) :
    incr x w T + incr x v T ≤ incr x (w+v) T := by
  have hm := incr_mono x (x+w) v T (by grind) hv
  have he : incr x (w+v) T = incr x w T + incr (x+w) v T := by
    have h : x+(w+v)-T = (x+w)+v-T := by grind
    rw [incr, h, incr, incr]
    grind
  grind

/-- Two bounded marks can be deleted while preserving a lower crossing. -/
theorem two_spares (load t c a b : Rat) (ha : a ≤ c) (hb : b ≤ c)
    (h : t + 2*c < load) : t < load-a-b := by grind

/-- A previously accumulated added load costs at most its bound in the source threshold. -/
theorem source_relax (x w r gamma T : Rat) (hw : 0 ≤ w)
    (hr : r ≤ gamma) : incr (x+r) w T ≤ incr x w (T-gamma) := by
  have hm := incr_mono (x+r) (x+gamma) w T (by grind) hw
  have h₁ : x + gamma + w - T = x + w - (T-gamma) := by grind
  have h₂ : x + gamma - T = x - (T-gamma) := by grind
  simpa only [incr, h₁, h₂] using hm


/-- A cubic heavy prime and its light spare leave a crossing. -/
theorem cubic_spares (b t p l : Rat) (hp : p+l ≤ 1)
    (h : t+1 < b+p) : t < b-l := by grind

/-- The two endpoints of the untransferred threshold interval. -/
theorem missed_threshold_length (b p l : Rat) :
    (b+p-1)-(b-l) = p+l-1 := by grind


def active (load u : Rat) : Prop :=
  0 ≤ u ∧ u ≤ 1 ∧ (load < 1 → u = 0) ∧ (1 < load → u = 1)

def updateCost (base old new u : Rat) : Rat :=
  pos (base+new-1) - pos (base+old-1) - u*(new-old)

/-- Raising a singleton heavy to one uses only the slack below the threshold. -/
theorem singleton_raise (b w u : Rat) (hb : 0 ≤ b) (hw : w ≤ 1)
    (hu : active (b+w) u) :
    updateCost b w 1 u = if b+w ≤ 1 then (1-u)*b else 0 := by
  rcases hu with ⟨hu, hu', h0, h1⟩
  by_cases ht : b+w = 1
  · have he : w = 1-b := by grind
    subst w
    unfold updateCost pos
    split <;> split <;> split <;> grind
  · by_cases hl : b+w < 1
    · have he : u = 0 := h0 hl
      subst u
      unfold updateCost pos
      split <;> split <;> split <;> grind
    · have he : u = 1 := h1 (by grind)
      subst u
      unfold updateCost pos
      split <;> split <;> split <;> grind

/-- Lowering a singleton heavy to one half only charges crossings below one. -/
theorem singleton_lower (b w u : Rat) (hw : 1/2 ≤ w)
    (hu : active (b+w) u) :
    updateCost b w (1/2) u =
      if 1 ≤ b+w ∧ b ≤ 1/2 then u*(1/2-b) else 0 := by
  rcases hu with ⟨hu, hu', h0, h1⟩
  by_cases ht : b+w = 1
  · have he : w = 1-b := by grind
    subst w
    by_cases hb : b = 1/2
    · subst b
      unfold updateCost pos
      split <;> split <;> split <;> grind
    · unfold updateCost pos
      split <;> split <;> split <;> grind
  · by_cases hl : b+w < 1
    · have he : u = 0 := h0 hl
      subst u
      unfold updateCost pos
      split <;> split <;> split <;> grind
    · have he : u = 1 := h1 (by grind)
      subst u
      by_cases hb : b = 1/2
      · subst b
        unfold updateCost pos
        split <;> split <;> split <;> grind
      · unfold updateCost pos
        split <;> split <;> split <;> grind

#print axioms singleton_raise
#print axioms singleton_lower
#print axioms cubic_spares
#print axioms missed_threshold_length
#print axioms incr_mono
#print axioms incr_superadd
#print axioms two_spares
#print axioms source_relax

end Erdos708.TwoSpareAttachment
