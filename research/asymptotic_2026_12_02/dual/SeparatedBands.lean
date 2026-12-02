import Lean

namespace Erdos708.SeparatedBands

def h (x : Rat) : Rat := max x 0

def inc (x w t : Rat) : Rat := h (x+w-t)-h (x-t)

def gap (x w t : Rat) : Rat := inc x w t-inc x w (t+1)

theorem inc_monotone (x y w t : Rat) (hxy : x ≤ y) (hw : 0 ≤ w) :
    inc x w t ≤ inc y w t := by
  unfold inc h
  grind

theorem inc_bounds (x w t : Rat) (hw : 0 ≤ w) :
    0 ≤ inc x w t ∧ inc x w t ≤ w := by
  unfold inc h
  grind

theorem inc_superadditive (x u v t : Rat) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    inc x u t + inc x v t ≤ inc x (u+v) t := by
  have hm := inc_monotone x (x+u) v t (by grind) hv
  unfold inc at *
  grind

theorem gap_nonnegative (x w d : Rat) (hw : 0 ≤ w) :
    0 ≤ gap x w d := by
  unfold gap inc h
  grind

theorem gap_monotone (x u v d : Rat) (huv : u ≤ v) :
    gap x u d ≤ gap x v d := by
  unfold gap inc h
  grind

theorem gap_single (x w d : Rat)
    (hw : 0 ≤ w) (hdw : w ≤ d) (hx : x ≤ 1) (hl : d-w/2 ≤ x) :
    w/2 ≤ gap x w d := by
  unfold gap inc h
  grind

theorem gap_pair (x w d : Rat)
    (hw : 0 ≤ w) (hx : d ≤ x) (hu : x+w ≤ 1+d) :
    gap x w d = w := by
  unfold gap inc h
  grind

theorem gap_empty (w d : Rat) (hw₁ : w ≤ 1) (hd : 0 ≤ d) :
    gap 0 w d = h (w-d) := by
  unfold gap inc h
  grind

theorem gap_window (x u d width : Rat) (hu : 0 ≤ u) (huw : u ≤ width)
    (hl : d-u/2 ≤ x) (hr : x ≤ d+width-u/2) :
    u/2 ≤ inc x u d-inc x u (d+width) := by
  unfold inc h
  grind

theorem gap_empty_general (w d width : Rat) (hd : 0 ≤ d) (hwidth : 0 ≤ width) :
    inc 0 w d-inc 0 w (d+width) = min (h (w-d)) width := by
  unfold inc h
  grind

theorem empty_pays_width (v width : Rat) (hv : 0 ≤ v) (hv₁ : v ≤ 1)
    (hw : 0 ≤ width) (hw₁ : width ≤ 1) : width*v ≤ min v width := by
  have hp := Rat.mul_le_mul_of_nonneg_right hw₁ hv
  have hq := Rat.mul_le_mul_of_nonneg_left hv₁ hw
  grind

theorem weighted_cauchy (u v : Rat) (hu : 0 ≤ u) :
    (u+v)^2 ≤ (u+1)*(u+v^2) := by
  have hv : 0 ≤ (v-1)*(v-1) := by
    by_cases h : 0 ≤ v-1
    · exact Rat.mul_nonneg h h
    · have hf : 0 ≤ -(v-1) := by grind
      have hp := Rat.mul_nonneg hf hf
      grind
  have hh := Rat.mul_nonneg hu hv
  grind

def term (x : Rat) : Nat → Rat
  | 0 => 1
  | n+1 => term x n * x / (n+1 : Nat)

def expUpper (x : Rat) : Rat :=
  ((List.range 13).map (term x)).foldl (· + ·) 0 + term x 13 / (1-x/14)

def L : Rat := 127/50

theorem e_bounds : expUpper L < 14 ∧ L < 14 := by cbv

theorem tail_budget :
    (2 : Rat)*(2^15+1)*L^13/1307674368000 < 1/(28*(L+1)) ∧
      L^2 ≤ 2*(L+1) ∧
      (1263/1000 : Rat)/(1/2) < L := by cbv

theorem outer_pair_budget :
    (2 : Rat)*(2^18+1)*L^16/6402373705728000 <
      (3/4)/(14*4*(2*L)^2) := by cbv

#print axioms inc_monotone
#print axioms inc_bounds
#print axioms inc_superadditive
#print axioms gap_nonnegative
#print axioms gap_monotone
#print axioms gap_single
#print axioms gap_pair
#print axioms gap_empty
#print axioms gap_window
#print axioms gap_empty_general
#print axioms empty_pays_width
#print axioms weighted_cauchy
#print axioms e_bounds
#print axioms tail_budget
#print axioms outer_pair_budget

end Erdos708.SeparatedBands
