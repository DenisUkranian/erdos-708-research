import VertexGap
import SiteLoss

namespace Erdos708.IntegralBound

/-- Interval comparison with each prime's contribution capped separately.
The excess from the removed parts transfers by prime-power divisibility. -/
def CappedGap : Prop :=
  ∀ (M start : Nat) (D : Int) (ps : List Nat) (z : Nat → Nat),
    2401 ≤ M → 0 < D → ps.Nodup → (∀ p ∈ ps, Nat.Prime p) →
    (∀ p ∈ ps, p ≤ M) → (∀ p ∈ ps, (z p : Int) ≤ D) →
    2 * ((List.range' 1 M).map (fun i => max (siteCap D ps z i - 2*D) 0)).sum +
      ((intervalList M start).map (siteWeight D ps z)).sum ≤
      2 * ((intervalList M start).map (fun i => hinge D (siteCap D ps z i))).sum

/-- Any truncation leaves at least D in the capped sum. -/
private theorem cap_floor (D : Int) (ps : List Nat) (z : Nat → Nat) (i : Nat)
    (pos : 0 < D) :
    0 ≤ siteCap D ps z i ∧ siteCap D ps z i ≤ totalPrice ps z i ∧
      (siteCap D ps z i = totalPrice ps z i ∨ D ≤ siteCap D ps z i) := by
  induction ps with
  | nil => simp [siteCap, totalPrice]
  | cons p ps ih =>
    have nn := Int.mul_nonneg (Int.natCast_nonneg (i.factorization p)) (Int.natCast_nonneg (z p))
    simp only [siteCap, totalPrice, List.map_cons, List.sum_cons] at ih ⊢
    omega

/-- Both sides of the uncapped comparison differ from their capped
versions by exactly the corresponding sum of the removed prices. -/
private theorem cap_identities (xs : List Nat) (D : Int) (ps : List Nat)
    (z : Nat → Nat) (pos : 0 < D) :
    (xs.map (fun i => hinge D (totalPrice ps z i))).sum =
      (xs.map (fun i => hinge D (siteCap D ps z i))).sum +
      (xs.map (fun i => totalPrice ps z i - siteCap D ps z i)).sum ∧
    (xs.map (fun i => max (totalPrice ps z i - 2*D) 0)).sum +
      (xs.map (priceGap D ps z)).sum =
      (xs.map (fun i => max (siteCap D ps z i - 2*D) 0)).sum +
      (xs.map (fun i => totalPrice ps z i - siteCap D ps z i)).sum := by
  induction xs with
  | nil => simp
  | cons i xs ih =>
    have h := cap_floor D ps z i pos
    have target : hinge D (totalPrice ps z i) =
        hinge D (siteCap D ps z i) + (totalPrice ps z i - siteCap D ps z i) := by
      unfold hinge
      omega
    have source : max (totalPrice ps z i - 2*D) 0 + priceGap D ps z i =
        max (siteCap D ps z i - 2*D) 0 + (totalPrice ps z i - siteCap D ps z i) := by
      unfold priceGap siteWeight capped hinge
      omega
    simp only [List.map_cons, List.sum_cons]
    omega

/-- The transfer of the removed prices restores the full comparison. -/
theorem shifted_of_capped (gap : CappedGap) : ShiftedGap := by
  intro M start D ps z big pos nd pr pm zp
  have source := (cap_identities (List.range' 1 M) D ps z pos).2
  have target := (cap_identities (intervalList M start) D ps z pos).1
  have loss := site_loss_transfer M start D ps z pos pr
  have cmp := gap M start D ps z big pos nd pr pm zp
  omega

#print axioms shifted_of_capped
end Erdos708.IntegralBound
