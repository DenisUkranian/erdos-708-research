import Std
import Lean

namespace Erdos708.UnitAnchorBudget

def mass : Rat := 317/250
def light : Rat := 11/30
def band : Rat := 811/2000
def lower : Rat := 1-light-band
def middle : Rat := mass-light-band
def split : Rat := 1-light
def sample : Rat := 43/100

def reserve (s : Rat) : Rat := split*s^2/2-s^3/3

def globalCost : Rat := (mass^3-1)/3-(mass^2-1)/2

def clippedCost (s : Rat) : Rat :=
  (s+light)*((mass-1)^2-(middle-s)^2)/2

def excess (s : Rat) : Rat := reserve s-clippedCost s

def slope : Rat :=
  split*sample-sample^2-((mass-1)^2-(middle-sample)^2)/2
    -(sample+light)*(middle-sample)

theorem rational_checks :
    0 < lower ∧ lower < middle ∧ middle < split ∧ 1 < mass ∧
    globalCost < reserve split ∧ (mass-1)^2/2 < reserve middle ∧
    0 ≤ slope ∧ 0 < excess sample+slope*(lower-sample) ∧
    0 ≤ (lower+2*sample)/6+(1-2*middle)/2 := by cbv

theorem log_bound :
    1+band+band^2/2+band^3/6+band^4/24+band^5/120 > 3/2 := by cbv

theorem cutoff_bound :
    0 < 3-mass ∧ (3-mass)^2 < 3 := by cbv

theorem clipped_envelope_above (s b : Rat) (hs : lower ≤ s)
    (hm : b < excess sample+slope*(lower-sample)) :
    b < reserve s-clippedCost s := by
  change b < excess s
  have hslope : 0 ≤ slope := by cbv
  have hp : 0 ≤ (lower+2*sample)/6+(1-2*middle)/2 := by cbv
  have hl : slope*(lower-sample) ≤ slope*(s-sample) := by
    have hls : lower-sample ≤ s-sample := by grind
    exact Rat.mul_le_mul_of_nonneg_left hls hslope
  have hq : 0 ≤ (s+2*sample)/6+(1-2*middle)/2 := by grind
  have hsquare : 0 ≤ (s-sample)^2 := by
    by_cases h : 0 ≤ s-sample
    · simpa [Rat.pow_succ] using Rat.mul_nonneg h h
    · have h' : 0 ≤ -(s-sample) := by grind
      have hn := Rat.mul_nonneg h' h'
      grind
  have hn := Rat.mul_nonneg hsquare hq
  have hex : excess s = excess sample+slope*(s-sample)+
      (s-sample)^2*((s+2*sample)/6+(1-2*middle)/2) := by
    unfold excess reserve clippedCost slope split
    grind
  grind

theorem clipped_envelope (s : Rat) (hs : lower ≤ s) :
    0 < reserve s-clippedCost s :=
  clipped_envelope_above s 0 hs (by cbv)

theorem reserve_mono (x y : Rat) (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ split) :
    reserve x ≤ reserve y := by
  have hy' : 0 ≤ y := by grind
  have hg : 0 ≤ y-x := by grind
  have hs : 0 ≤ split-y := by grind
  have hs' : 0 ≤ 3*(split-y)*(x+y)+ (y-x)*(y+2*x) := by
    have hsum : 0 ≤ x+y := by grind
    have hsum' : 0 ≤ y+2*x := by grind
    have ht := Rat.mul_nonneg hs hsum
    have ht' := Rat.mul_nonneg hg hsum'
    grind
  have hh := Rat.mul_nonneg hg hs'
  have hid : 6*(reserve y-reserve x) =
      (y-x)*(3*(split-y)*(x+y)+(y-x)*(y+2*x)) := by
    unfold reserve
    grind
  grind

theorem flat_envelope (s : Rat) (hs : middle ≤ s) (hs' : s ≤ split) :
    (s+light)*(mass-1)^2/2 < reserve s := by
  have hm : 0 ≤ middle := by cbv
  have hd : (mass-1)^2/2 < reserve middle := by cbv
  have hmono := reserve_mono middle s hm hs hs'
  have hsp : split+light=1 := by unfold split; grind
  have hb : s+light ≤ 1 := by grind
  have ha : 0 ≤ (mass-1)^2/2 := by cbv
  have hmul := Rat.mul_le_mul_of_nonneg_right hb ha
  grind

def extendedMass : Rat := 51/40

def tailCost : Rat :=
  (extendedMass^3-mass^3)/3-(extendedMass^2-mass^2)/2

theorem perturbation_checks :
    mass < extendedMass ∧
    mass < extendedMass-split^2/100 ∧
    tailCost < excess sample+slope*(lower-sample) ∧
    tailCost < reserve middle-(mass-1)^2/2+middle^2/150 ∧
    tailCost < reserve split-globalCost+split^2/150 ∧
    (1/100 : Rat) < split/6 ∧
    (1/60 : Rat) = (light - 1/3)/2 ∧
    (1/150 : Rat) = 1/60-1/100 := by cbv <;> simp

theorem clipped_envelope_perturbed (s : Rat) (hs : lower ≤ s) :
    tailCost < reserve s-clippedCost s :=
  clipped_envelope_above s tailCost hs perturbation_checks.2.2.1

theorem union_quadratic (h n : Rat) :
    2*h*n-h^2*n^2 ≤ (if n = 0 then 0 else 1) := by
  split
  · rename_i hn
    rw [hn]
    grind
  · have hsquare : 0 ≤ (1-h*n)^2 := by
      by_cases hh : 0 ≤ 1-h*n
      · simpa [Rat.pow_succ] using Rat.mul_nonneg hh hh
      · have hh' : 0 ≤ -(1-h*n) := by grind
        have := Rat.mul_nonneg hh' hh'
        grind
    grind

#print axioms rational_checks
#print axioms clipped_envelope
#print axioms flat_envelope
#print axioms perturbation_checks
#print axioms clipped_envelope_perturbed
#print axioms union_quadratic
end Erdos708.UnitAnchorBudget
