import Lean

namespace Erdos708.HalfStripAttachments

def pos (x : Rat) : Rat := max x 0

def inc (y w : Rat) : Rat := pos (y+w-1) - pos (y-1)

/-- Weight not used by a hinge increment equals its payment into the unfilled gap. -/
theorem min_gap (w y : Rat) (hw : 0 ≤ w) :
    min w (pos (1-y)) = w - inc y w := by
  unfold inc pos
  grind

/-- One additional base omission combines with two balanced attachment losses. -/
theorem enlarged_base_joint (w m f previous : Rat)
    (hf : f ≤ m*(f-previous)) :
    (w-1-f-m*(f-previous)) + 2*(1-w/2+f) ≤ 1 := by grind

/-- At most two first-increment losses fit against the second-increment rebate. -/
theorem combined_integrand (minima gap loss₁ loss₂ : Rat)
    (h₁ : loss₁ ≤ gap) (h₂ : loss₂ ≤ gap) :
    minima-gap+loss₁+loss₂ ≤ minima+gap := by grind

/-- Below the first threshold, two exceptional labels leave the full base-load reserve. -/
theorem low_load_reserve (w t s : Rat) (ht : t ≤ 1) (hs : s ≤ 1)
    (h : 2 < w+t+s) :
    pos (w+t-1) + pos (w+s-1) = (w+t+s-2)+w := by
  unfold pos
  grind

/-- The two hinge increments at a common base are bounded by the joint increment. -/
theorem joint_increments (y t s : Rat) (ht : 0 ≤ t) (hs : 0 ≤ s) :
    inc y t + inc y s ≤ inc y (t+s) := by
  unfold inc pos
  grind

/-- A bound on successive increments sums to a bound on the whole prefix. -/
theorem prefix_payment (f : Nat → Rat) (delta : Rat) (l : Nat)
    (h0 : f 0 = 0) (hstep : ∀ j < l, f (j+1)-f j ≤ delta) :
    f l ≤ (l : Rat)*delta := by
  induction l with
  | zero => simp [h0]
  | succ l ih =>
    have hp := ih (fun j hj => hstep j (by omega))
    have hs := hstep l (by omega)
    simp only [Rat.natCast_add]
    grind

/-- The equal-probability outer outcomes from padding two zeros preserve convex means. -/
theorem padding_average (low mid high outer : Rat) (h : 2*mid ≤ low+high)
    (houter : 0 ≤ outer) :
    mid ≤ outer*low+(1-2*outer)*mid+outer*high := by
  have hp := Rat.mul_nonneg houter (show 0 ≤ low+high-2*mid by grind)
  grind

/-- A fixed pair of separated exponent bands satisfies the strip inequalities. -/
theorem example_band :
    ((1/60 : Rat)/(1/100)+4*(1/60)/(1/4) ≤ 2) := by decide +kernel

#print axioms min_gap
#print axioms enlarged_base_joint
#print axioms combined_integrand
#print axioms low_load_reserve
#print axioms joint_increments
#print axioms prefix_payment
#print axioms padding_average
#print axioms example_band

end Erdos708.HalfStripAttachments
