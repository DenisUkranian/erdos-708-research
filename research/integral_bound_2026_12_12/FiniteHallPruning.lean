import Lean

/-!
One kernel-checkable pruning step for the finite Hall verifier.
Each future request type carries a demand t and a guaranteed addition
of h fresh sites.  For arbitrary selected types, the net deficit is
bounded by the sum of max(t-h,0) over ALL future types.
This is the exact numerical invariant used by branch-and-bound.
-/
namespace Erdos708.IntegralBound

private theorem sublist_sum_le {xs ys : List Nat}
    (h : xs.Sublist ys) : xs.sum ≤ ys.sum := by
  induction h with
  | slnil => simp
  | @cons xs ys x h ih =>
      simp only [List.sum_cons]
      omega
  | @cons₂ xs ys x h ih =>
      simp only [List.sum_cons]
      omega

def futureDemand (xs : List (Nat × Nat)) : Nat :=
  (xs.map Prod.fst).sum
def futureNewSites (xs : List (Nat × Nat)) : Nat :=
  (xs.map Prod.snd).sum
def futureDeficit (xs : List (Nat × Nat)) : Nat :=
  (xs.map (fun t => t.1 - t.2)).sum

private theorem local_demand_le_budget (xs : List (Nat × Nat)) :
    futureDemand xs ≤ futureNewSites xs + futureDeficit xs := by
  induction xs with
  | nil => simp [futureDemand, futureNewSites, futureDeficit]
  | cons x xs ih =>
    unfold futureDemand futureNewSites futureDeficit at *
    simp only [List.map_cons, List.sum_cons] at *
    have h : x.1 ≤ x.2 + (x.1 - x.2) := by omega
    omega

private theorem deficit_sublist {xs ys : List (Nat × Nat)}
    (h : xs.Sublist ys) :
    futureDeficit xs ≤ futureDeficit ys := by
  unfold futureDeficit
  exact sublist_sum_le (h.map (fun t => t.1 - t.2))

/-- If a lower bound for the current Hall union covers the current requests,
the two reserved anchors, and all worst-case future deficits, EVERY
continuation of the search preserves the required Hall margin. -/
theorem hall_prune_safe
    (unionLower currentDemand : Nat)
    (future selected : List (Nat × Nat))
    (sub : selected.Sublist future)
    (slack : 2 + currentDemand + futureDeficit future ≤ unionLower) :
    2 + (currentDemand + futureDemand selected) ≤
      unionLower + futureNewSites selected := by
  have hlocal := local_demand_le_budget selected
  have hbound := deficit_sublist sub
  omega

#print axioms hall_prune_safe
end Erdos708.IntegralBound
