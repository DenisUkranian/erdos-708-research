import Std
import Lean

namespace Erdos708.LightOverlap

def rounded (h : Rat) : Rat := if h ≤ 2/3 then 1/2 else 1

def pos (x : Rat) : Rat := max x 0

def loss (x z : Rat) : Rat := pos (x-1) - z*(x-1)

private theorem bounds (h : Rat) : 1/2 ≤ rounded h ∧ rounded h ≤ 1 := by
  unfold rounded
  split <;> grind

private theorem nonnegSums (xs : List Rat) (hb : ∀ h ∈ xs, 1/3 < h ∧ h ≤ 1) :
    0 ≤ xs.sum ∧ 0 ≤ (xs.map rounded).sum := by
  induction xs with
  | nil => simp
  | cons a t ih =>
    have ha := hb a (by simp)
    have ht := ih (fun h hh => hb h (by simp [hh]))
    have hua := bounds a
    simp only [List.map_cons, List.sum_cons]
    grind

/-- The residual price list counts all occurrences with multiplicity. -/
theorem sandwich (C : Rat) (xs : List Rat) (hc : 0 ≤ C)
    (hb : ∀ h ∈ xs, 1/3 < h ∧ h ≤ 1) :
    (C + xs.sum ≤ 1 → (xs.map rounded).sum ≤ 1) ∧
    (1 ≤ C + xs.sum → 1 ≤ (xs.map rounded).sum + 3*C/2) := by
  cases xs with
  | nil => simp <;> grind
  | cons a xs =>
    have ha := hb a (by simp)
    have hua := bounds a
    cases xs with
    | nil =>
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Rat.add_zero]
      unfold rounded
      split <;> grind
    | cons b xs =>
      have hh := hb b (by simp)
      have hub := bounds b
      cases xs with
      | nil =>
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Rat.add_zero]
        constructor
        · unfold rounded
          split <;> split <;> grind
        · grind
      | cons c t =>
        have hh' := hb c (by simp)
        have huc := bounds c
        have ht := nonnegSums t (fun h hh => hb h (by simp [hh]))
        simp only [List.map_cons, List.sum_cons]
        grind

private theorem lePos (x : Rat) : x ≤ pos x ∧ 0 ≤ pos x := by
  unfold pos
  grind

private theorem posConvex (x y r : Rat) (hr : 0 ≤ r) (hr' : r ≤ 1) :
    pos ((1-r)*x+r*y) ≤ (1-r)*pos x+r*pos y := by
  obtain ⟨hx,hx'⟩ := lePos x
  obtain ⟨hy,hy'⟩ := lePos y
  have h1 := Rat.mul_nonneg (show 0 ≤ 1-r by grind) (show 0 ≤ pos x-x by grind)
  have h2 := Rat.mul_nonneg hr (show 0 ≤ pos y-y by grind)
  have h3 := Rat.mul_nonneg (show 0 ≤ 1-r by grind) hx'
  have h4 := Rat.mul_nonneg hr hy'
  unfold pos at *
  grind

/-- Convexity of the exact complementary loss at any partial raise. -/
theorem lossConvex (B C r z : Rat) (hr : 0 ≤ r) (hr' : r ≤ 1) :
    loss (B+3*(r*C)/2) z ≤ (1-r)*loss B z + r*loss (B+3*C/2) z := by
  have h := posConvex (B-1) (B+3*C/2-1) r hr hr'
  have harg : (1-r)*(B-1)+r*(B+3*C/2-1) = B+3*(r*C)/2-1 := by grind
  rw [harg] at h
  unfold loss
  grind

/-- Endpoint costs e and f in the source-overlap estimate, including original load-one ties. -/
theorem endpointLosses (X B C z : Rat)
    (low : X ≤ 1 → B ≤ 1) (high : 1 ≤ X → 1 ≤ B+3*C/2)
    (selectLow : X < 1 → z=0) (selectHigh : 1 < X → z=1) :
    loss B z = z*pos (1-B) ∧
    loss (B+3*C/2) z = (1-z)*pos (B+3*C/2-1) := by
  unfold loss pos
  by_cases hlo : X < 1
  · have hs := selectLow hlo
    have hb := low (by grind)
    grind
  · by_cases hhi : 1 < X
    · have hs := selectHigh hhi
      have hb := high (by grind)
      grind
    · have hb := low (by grind)
      have hc := high (by grind)
      grind

/-- The exact row estimate used to charge each light occurrence to its two endpoints. -/
theorem rowOverlap (X B C r z : Rat) (hr : 0 ≤ r) (hr' : r ≤ 1)
    (low : X ≤ 1 → B ≤ 1) (high : 1 ≤ X → 1 ≤ B+3*C/2)
    (selectLow : X < 1 → z=0) (selectHigh : 1 < X → z=1) :
    loss (B+3*(r*C)/2) z ≤ (1-r)*(z*pos (1-B)) + r*((1-z)*pos (B+3*C/2-1)) := by
  obtain ⟨he,hf⟩ := endpointLosses X B C z low high selectLow selectHigh
  have hh := lossConvex B C r z hr hr'
  rw [he,hf] at hh
  exact hh

#print axioms rowOverlap
#print axioms sandwich
#print axioms lossConvex
#print axioms endpointLosses
end Erdos708.LightOverlap
