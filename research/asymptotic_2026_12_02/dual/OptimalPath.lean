import Std
import Lean

namespace Erdos708.OptimalPath

def pos (x : Rat) : Rat := max 0 x

def rightSlope (c z : Rat) : Rat :=
  if 0 < c+z then z else if c+z = 0 then pos z else 0

def leftSlope (c z : Rat) : Rat :=
  if 0 < c+z then z else if c+z = 0 then min 0 z else 0

def rightGap (c z : Rat) : Rat := rightSlope c z-pos (c+z)+pos c

def leftGap (c z : Rat) : Rat := leftSlope c z-pos (c+z)+pos c

theorem right_gap_exact (c z : Rat) :
    rightGap c z =
      if 0 < c+z then pos (-c)
      else if c+z = 0 then pos c+pos (-c) else pos c := by
  unfold rightGap rightSlope pos
  grind

theorem left_gap_exact (c z : Rat) :
    leftGap c z =
      if 0 < c+z then pos (-c)
      else if c+z = 0 then 0 else pos c := by
  unfold leftGap leftSlope pos
  grind

theorem heavy_only_zero_gap (z : Rat) :
    leftGap 0 z = 0 ∧ rightGap 0 z = 0 := by
  rw [left_gap_exact, right_gap_exact]
  unfold pos
  grind

theorem noncrossing_zero_gap (c z : Rat) (hc : 0 ≤ c) (hz : 0 < c+z) :
    leftGap c z = 0 ∧ rightGap c z = 0 := by
  rw [left_gap_exact, right_gap_exact]
  unfold pos
  grind

theorem light_only_gap (l : Rat) :
    leftGap (-1) l = (if 1 < l then 1 else 0) ∧
    rightGap (-1) l = (if 1 ≤ l then 1 else 0) := by
  rw [left_gap_exact, right_gap_exact]
  unfold pos
  grind

theorem pair_quota (l s : Rat) (hl : 1 ≤ l) (hs : s ≤ l/2) :
    1/4 ≤ (l^2-s)/2 := by
  have h0 : 0 ≤ l := by grind
  have h1 : 0 ≤ l-1 := by grind
  have := Rat.mul_nonneg h0 h1
  grind

def isSubgradient (x y : Rat) : Prop :=
  (0 < x → y = 1) ∧ (x < 0 → y = 0) ∧ 0 ≤ y ∧ y ≤ 1

theorem endpoint_raise_cost (l d y : Rat) (hl : 0 ≤ l)
    (hy : isSubgradient (l-d) y) :
    y*(-d)-pos (l-d)+pos l =
      if l < d then l else if l = d then d*(1-y) else 0 := by
  unfold isSubgradient at hy
  unfold pos
  grind

theorem endpoint_lower_cost (l d y : Rat) (hd : d < 1/2)
    (hy : isSubgradient (l-d) y) :
    y*(1/2-d)-pos (l-d)+pos (l-1/2) =
      if d < l ∧ l < 1/2 then 1/2-l
      else if l = d then (1/2-d)*y else 0 := by
  unfold isSubgradient at hy
  unfold pos
  grind

theorem endpoint_mix_tie (d y : Rat) :
    (1-2*d)*(d*(1-y))+2*d*((1/2-d)*y) = 2*d*(1/2-d) := by
  grind

theorem same_negative_no_gap (c z : Rat) (hc : c ≤ 0) (hx : c+z < 0) :
    rightGap c z = 0 ∧ leftGap c z = 0 := by
  rw [right_gap_exact, left_gap_exact]
  unfold pos
  grind

theorem half_third_tie (d x : Rat) (hd : 0 ≤ d) (hx : 0 ≤ x) :
    rightGap (d/2) (x-d/2) = (if x = 0 then d/2 else 0) ∧
    leftGap (d/2) (x-d/2) = 0 := by
  rw [right_gap_exact, left_gap_exact]
  unfold pos
  grind

theorem pinned_triple_score (x : Rat) :
    (2/3)*x-pos (x-1) ≤ 2/3 ∧
    ((2/3)*x-pos (x-1) = 2/3 ↔ x = 1) := by
  unfold pos
  grind

theorem pinned_four (a b c d : Rat)
    (h1 : a+b+c = 1) (h2 : a+b+d = 1) (h3 : a+c+d = 1) (h4 : b+c+d = 1) :
    a = 1/3 ∧ b = 1/3 ∧ c = 1/3 ∧ d = 1/3 := by
  grind

theorem pinned_arithmetic :
    (11*13*17 : Nat) ≤ 4199 ∧ (11*13*19 : Nat) ≤ 4199 ∧
    (11*17*19 : Nat) ≤ 4199 ∧ 13*17*19 = 4199 ∧ 4199 < 11^4 := by decide

theorem core_cancel (c x : Rat) (hx : 0 ≤ x) :
    pos (c+x-1) = pos (c-1)+pos (min c 1+x-1) := by
  unfold pos
  grind

theorem core_cancel_difference (c x y : Rat)
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    pos (c+x-1)-pos (c+y-1) =
      pos (min c 1+x-1)-pos (min c 1+y-1) := by
  rw [core_cancel c x hx, core_cancel c y hy]
  grind

theorem half_pair_path (d x t : Rat) (ht : 0 ≤ t) :
    pos (d+t*(x-d)-d) = t*pos (x-d) := by
  unfold pos
  by_cases hx : 0 ≤ x-d
  · have hh := Rat.mul_nonneg ht hx
    grind
  · have hx' : 0 ≤ -(x-d) := by grind
    have hh := Rat.mul_nonneg ht hx'
    grind

#print axioms right_gap_exact
#print axioms left_gap_exact
#print axioms light_only_gap
#print axioms pair_quota
#print axioms endpoint_raise_cost
#print axioms endpoint_lower_cost
#print axioms endpoint_mix_tie
#print axioms half_third_tie
#print axioms pinned_triple_score
#print axioms pinned_four
#print axioms core_cancel_difference
#print axioms half_pair_path
end Erdos708.OptimalPath
