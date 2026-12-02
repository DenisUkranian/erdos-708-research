import Std
import Lean

namespace Erdos708.PrefixSwitch

def pos (x : Rat) := max 0 x

def increment (a w : Rat) :=
  pos (w-a) - pos (-a)

def blockLoss (a : Rat) (skipped : List Rat) (last : Rat) :=
  increment a (skipped.sum + last) -
    ((skipped.map (increment a)).sum + increment a last)

theorem increment_nonnegative (a w : Rat) (hw : 0 ≤ w) :
    0 ≤ increment a w := by
  unfold increment pos
  grind

theorem increment_lipschitz (a x y : Rat) (hy : 0 ≤ y) :
    increment a (x+y) - increment a x ≤ y := by
  unfold increment pos
  grind

theorem add_nonnegative (xs : List Rat) (h : ∀ x ∈ xs, 0 ≤ x) :
    0 ≤ xs.sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.sum_cons]
    have hx := h x (by simp)
    have htail := ih (fun z hz => h z (by simp [hz]))
    grind

theorem increment_sum_nonnegative (a : Rat) (xs : List Rat)
    (h : ∀ x ∈ xs, 0 ≤ x) : 0 ≤ (xs.map (increment a)).sum := by
  apply add_nonnegative
  intro z hz
  rcases List.mem_map.mp hz with ⟨x,hx,rfl⟩
  exact increment_nonnegative a x (h x hx)

theorem blockLoss_le_skipped (a : Rat) (skipped : List Rat) (last : Rat)
    (h : ∀ x ∈ skipped, 0 ≤ x) :
    blockLoss a skipped last ≤ skipped.sum := by
  have hz := add_nonnegative skipped h
  have hb := increment_lipschitz a last skipped.sum hz
  have hsum := increment_sum_nonnegative a skipped h
  unfold blockLoss
  rw [Rat.add_comm skipped.sum last]
  grind

theorem increment_affine (a w : Rat) (ha : a ≤ 0) (hw : 0 ≤ w) :
    increment a w = w := by
  unfold increment pos
  grind

theorem increment_zero (a w : Rat) (hw : 0 ≤ w) (hwa : w ≤ a) :
    increment a w = 0 := by
  unfold increment pos
  grind

theorem two_skips_loss_le_one_of_late (a u v w : Rat)
    (ha : a ≤ 1/2) (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) :
    increment a (u+v+w) - increment a u - increment a v - increment a w ≤ 1 := by
  unfold increment pos
  grind

theorem incompatible_false_parity (rank prefixLength skippedLength : Nat)
    (h : rank = prefixLength+skippedLength+1) (hs : skippedLength%2 = 0) :
    rank%2 ≠ prefixLength%2 := by omega

-- Costs in hundredths for the ten/eleven counterexample to constant mixing.
theorem two_bands_boundary (small large : Nat)
    (hm : small ≤ 10) (hn : large ≤ 10)
    (hfit : 9*small+10*large ≤ 100) (hnontrivial : 2 ≤ small+large)
    (hboundary : 100 < 9*small+10*large+(if 2 ≤ large then 10 else 9)) :
    (small+large)%2 = (if 2 ≤ large then 0 else 1) := by
  have hr : small+large ≤ 11 := by omega
  by_cases hlarge : 2 ≤ large
  · simp only [hlarge, if_true] at hboundary ⊢
    have he : small+large = 10 := by omega
    omega
  · simp only [show ¬ 2 ≤ large from hlarge, if_false] at hboundary ⊢
    have ho : small+large = 11 := by omega
    omega

#print axioms increment_lipschitz
#print axioms blockLoss_le_skipped
#print axioms two_skips_loss_le_one_of_late
#print axioms incompatible_false_parity
#print axioms two_bands_boundary
end Erdos708.PrefixSwitch
