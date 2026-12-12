import Lean

/-!
Erdős 708, integral-bound draft of 12 December 2026.
Two steps in Sections 3 and 5, with all prices scaled by a common positive
denominator D. The results are local. The existence of the input bounds
and the application to arbitrary intervals still require proofs.
-/
namespace Erdos708.IntegralBound

def hinge (D x : Int) : Int := max (x - D) 0
def capped (D x : Int) : Int := min D (hinge D x)
def incr (D v x : Int) : Int := hinge D (x + v) - hinge D x

/-- Lemma 5, pointwise remainder. Pair a sampled subset of the earlier
layers with its complement. Their weights are s and t-s. -/
theorem complement_gap (D t s v : Int) (hs : 0 ≤ s) (hst : s ≤ t)
    (hv : 0 ≤ v) (hD : v ≤ D) :
    capped D (t+v) - capped D t ≤
      2 * incr D v t - incr D v s - incr D v (t-s) := by
  unfold capped incr hinge
  omega

/-- The two quantities needed from each original source row are its
scaled price and its allocated residual charge. -/
structure Row where
  price : Int
  charge : Int

def admissible (D : Int) (r : Row) : Prop :=
  r.charge ≤ max (2 * D - r.price) 0

/-- Sum Lemma 9 over rows without requiring distinct reduced factors. -/
theorem sum_rows (D : Int) (rows : List Row)
    (h : ∀ r ∈ rows, admissible D r) :
    (rows.map Row.charge).sum ≤
      (rows.map (fun r => 2*D - r.price)).sum +
      (rows.map (fun r => max (r.price - 2*D) 0)).sum := by
  induction rows with
  | nil => simp
  | cons r rs ih =>
    have hr := h r (by simp)
    unfold admissible at hr
    have ht := ih (fun a ha => h a (by simp [ha]))
    simp only [List.map_cons, List.sum_cons]
    omega

/-- Section 5. 'excess' is the canonical hinge sum over [M].
'paid' is the sum of the first two terms of (7). The hypotheses
separate the row estimate, canonical domination, strict surplus,
charge conservation and the rounding bound. -/
theorem no_failure (D J excess paid fees : Int) (rows : List Row)
    (row_bound : ∀ r ∈ rows, admissible D r)
    (domination : (rows.map (fun r => max (r.price - 2*D) 0)).sum ≤ excess)
    (strict_surplus : paid < J - excess)
    (conservation : fees = paid + (rows.map Row.charge).sum)
    (rounding : J + (rows.map (fun r => 2*D - r.price)).sum ≤ fees) :
    False := by
  have h := sum_rows D rows row_bound
  omega

#print axioms complement_gap
#print axioms sum_rows
#print axioms no_failure
end Erdos708.IntegralBound
