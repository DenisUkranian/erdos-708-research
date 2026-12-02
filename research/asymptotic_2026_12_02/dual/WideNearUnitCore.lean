import Lean

set_option maxHeartbeats 6000000

namespace Erdos708.WideNearUnitCore

def pos (x : Rat) : Rat := max 0 x

theorem source_anchor (w d V : Rat) (hw : 0 < w) (hd : 0 < d) :
    pos (min w (pos (V+w-1-d)) - pos (w-d))
      ≤ min (min w d) (pos (V-1)) := by
  unfold pos
  grind

theorem source_anchor_scaled (w d V : Rat) (hw : 0 < w) (hd : 0 < d) :
    d * pos (min w (pos (V+w-1-d)) - pos (w-d))
      ≤ min w d * pos (V-1) := by
  by_cases hwd : w ≤ d
  · have hzero : pos (w-d) = 0 := by unfold pos; grind
    have hmin : min w d = w := by grind
    have hpos : pos (min w (pos (V+w-1-d)) - 0) =
        min w (pos (V+w-1-d)) := by
      unfold pos
      grind
    rw [hzero, hmin, hpos]
    by_cases hV : V-1 ≤ d
    · have hcap : min w (pos (V+w-1-d)) ≤ pos (V+w-1-d) := by grind
      apply Rat.le_trans (Rat.mul_le_mul_of_nonneg_left hcap (by grind))
      by_cases hleft : V+w-1-d ≤ 0
      · have hz : pos (V+w-1-d) = 0 := by unfold pos; grind
        rw [hz]
        have hn : 0 ≤ w * pos (V-1) :=
          Rat.mul_nonneg (by grind) (by unfold pos; grind)
        grind
      · have hz : pos (V+w-1-d) = V+w-1-d := by unfold pos; grind
        rw [hz]
        have hprod := Rat.mul_nonneg (show 0 ≤ d-w by grind)
          (show 0 ≤ d-(V-1) by grind)
        have first : d*(V+w-1-d) ≤ w*(V-1) := by grind
        have second : w*(V-1) ≤ w*pos (V-1) :=
          Rat.mul_le_mul_of_nonneg_left (by unfold pos; grind) (by grind)
        exact Rat.le_trans first second
    · have hcap : min w (pos (V+w-1-d)) ≤ w := by grind
      apply Rat.le_trans (Rat.mul_le_mul_of_nonneg_left hcap (by grind))
      have h : d ≤ pos (V-1) := by unfold pos; grind
      simpa [Rat.mul_comm d w] using Rat.mul_le_mul_of_nonneg_left h (show 0 ≤ w by grind)
  · have hcap := source_anchor w d V hw hd
    have hcap' : pos (min w (pos (V+w-1-d)) - pos (w-d)) ≤ pos (V-1) := by
      grind
    have hmain := Rat.mul_le_mul_of_nonneg_left hcap' (show 0 ≤ d by grind)
    grind

theorem target_anchor (w d V : Rat) (hw : 0 < w) (hv : 0 ≤ V) :
    min w (pos (V+w-d)) - pos (w-d)
      = min (min w d) (pos (V+min w d-d)) := by
  unfold pos
  grind

theorem target_penalty (x w k L : Rat)
    (h : (1-w)*(1-x) ≤ w*k*L) :
    w*(x-k*L) ≤ pos (x-(1-w)) := by
  unfold pos
  grind

theorem high_pair (a b : Rat) (ha : a ≤ 1) (hb : b ≤ 1) :
    a+b-1 ≤ a*b := by
  have h := Rat.mul_nonneg (show 0 ≤ 1-a by grind) (show 0 ≤ 1-b by grind)
  grind

theorem one_high_light (u d L : Rat)
    (hu : 5/6 ≤ u) (hd : 1/2 ≤ d) (hL : 1 ≤ L) :
    (1-u)*(L-1) ≤ (d*L^2-L/2)/3 := by
  let x := L-1
  have hx : 0 ≤ x := by unfold x; grind
  have q : 0 ≤ d*(x*x) := Rat.mul_nonneg (by grind) (Rat.mul_nonneg hx hx)
  have r : 0 ≤ (2*d-1/2-3*(1-u))*x := Rat.mul_nonneg (by grind) hx
  unfold x at *
  grind

theorem light_rounded_lower_range (d n : Rat)
    (hd : d ≤ 3/4) (hn : 3 ≤ n) :
    n-2*d ≤ (1-d)*n*(n-1) := by
  have h := Rat.mul_nonneg (show 0 ≤ n-2 by grind)
    (show 0 ≤ (1-d)*n-d by
      have A := Rat.mul_nonneg (show 0 ≤ 1-d by grind) (show 0 ≤ n-3 by grind)
      grind)
  grind

theorem light_rounded_upper_range (d n : Rat)
    (hd : d ≤ 1) (hn : 4 ≤ n) :
    6*n-12*d ≤ (3-2*d)*n*(n-1) := by
  have h := Rat.mul_nonneg (show 0 ≤ n-3 by grind)
    (show 0 ≤ (3-2*d)*n-4*d by
      have A := Rat.mul_nonneg (show 0 ≤ 3-2*d by grind) (show 0 ≤ n-4 by grind)
      grind)
  grind

theorem light_rounded_boundary (d : Rat) :
    (2-2*d = (1-d)*2*(2-1)) ∧
    (6*3-12*d = (3-2*d)*3*(3-1)) ∧
    (3/4 ≤ d → 6*2-12*d ≤ (3-2*d)*2*(2-1)) := by grind

theorem average_coefficient_small (d : Rat) :
    (4*d*(1-d)+2*d/3)/2 ≤ (49/72 : Rat) := by
  have h : 0 ≤ (d-7/12)*(d-7/12) := by
    by_cases hs : 7/12 ≤ d
    · exact Rat.mul_nonneg (by grind) (by grind)
    · have h := Rat.mul_nonneg (show 0 ≤ 7/12-d by grind) (show 0 ≤ 7/12-d by grind)
      grind
  grind

theorem average_coefficient_large (d : Rat) :
    ((2*d/3)*(3-2*d)+2*d/3)/2 ≤ (2/3 : Rat) := by
  have h : 0 ≤ (d-1)*(d-1) := by
    by_cases hs : 1 ≤ d
    · exact Rat.mul_nonneg (by grind) (by grind)
    · have h := Rat.mul_nonneg (show 0 ≤ 1-d by grind) (show 0 ≤ 1-d by grind)
      grind
  grind

theorem fourth_identity (a b k h ell H : Rat) :
    b*k+b*h/2+(a*k-b*k)+(ell-1+H+a-b)*h/2+h^2/3 =
      a*(k+h/2)+h*((ell-1+H)/2+h/3) := by grind

theorem third_identity (C E D h : Rat) :
    C+2*E/3+D/6 =
      (C+E+D/2+h^2/3)/3+2*C/3+E/3-h^2/9 := by grind

theorem endpoint_linearization (l e U A B : Rat) :
    (l-e)*(A-(U-l)/6)+(U-l)*(B+(l-e)/6) =
      (l-e)*A+(U-l)*B := by grind

theorem cubic_chord_factor (a b d K C : Rat) :
    let P := fun x : Rat => x^2+x^3/2-K*x+C
    (b-d)*P a+(d-a)*P b-(b-a)*P d =
      (d-a)*(b-d)*(b-a)*(1+(d+a+b)/2) := by grind

theorem raw_cap_quadratic (s e A r D : Rat) :
    (s-e)*(A*s-1)+(s-(e+1)/2)*(r*(D-s))+(r*(D-s))^2/3 =
      (A-r+r^2/3)*s^2 +
      (-1-A*e+r*(D+(e+1)/2)-2*r^2*D/3)*s+
      e-r*D*(e+1)/2+r^2*D^2/3 := by grind

def U : Rat := 317/250
def B : Rat := 347/1000
def A : Rat := 49/72
def a0 : Rat := 20/23
def h0 : Rat := 93/1000

def thresholdPolynomial (d : Rat) : Rat :=
  d^2+d^3/2-B*d-3*a0*(d-B)/2

theorem rational_constants :
    (2/3 : Rat)*U-1+3/20 < 0 ∧
    2*U/3+(B/(3/4))/3 < 1 ∧
    2*U/3+(B/(4/5))/3+49/40000 < 1 ∧
    2*U/3+(B/(9/10))/3+9/400 < 1 ∧
    A*U < 1 ∧
    A-69/80+(69/80)^2/3 > 0 ∧
    (69/80 : Rat)*(11/8-U) < h0 ∧
    (U-2*B)*(A*U-1)+(U-1/2)*h0+h0^2/3 < 0 ∧
    thresholdPolynomial (1/2) < 0 ∧ thresholdPolynomial (3/4) < 0 ∧
    3*a0^2 > 1 ∧ 5/6 < a0 := by cbv

theorem log_two_bound :
    (2 : Rat) < 1+694/1000+(694/1000)^2/2+(694/1000)^3/6+
      (694/1000)^4/24+(694/1000)^5/120 := by cbv

theorem light_interpolation (w t : Rat) (ht : 0 < t)
    (hlo : 1/2-t/6 ≤ w) (hhi : w ≤ 1/2) :
    ∃ u : Rat, 1/3 ≤ u ∧ u ≤ 1/2 ∧ w = (1-t)/2+t*u := by
  let u := (w-(1-t)/2)/t
  have heq : u*t = w-(1-t)/2 := Rat.div_mul_cancel (Rat.ne_of_gt ht)
  refine ⟨u, ?_, ?_, by grind⟩
  · apply Classical.byContradiction
    intro bad
    have h := Rat.mul_lt_mul_of_pos_right (show u < 1/3 by grind) ht
    grind
  · apply Classical.byContradiction
    intro bad
    have h := Rat.mul_lt_mul_of_pos_right (show 1/2 < u by grind) ht
    grind

theorem heavy_interpolation (w t : Rat) (ht : 0 < t)
    (hlo : 1/2+(37/86)*t ≤ w) (hhi : w ≤ (1+t)/2) :
    ∃ u : Rat, 40/43 ≤ u ∧ u ≤ 1 ∧ w = (1-t)/2+t*u := by
  let u := (w-(1-t)/2)/t
  have heq : u*t = w-(1-t)/2 := Rat.div_mul_cancel (Rat.ne_of_gt ht)
  refine ⟨u, ?_, ?_, by grind⟩
  · apply Classical.byContradiction
    intro bad
    have h := Rat.mul_lt_mul_of_pos_right (show u < 40/43 by grind) ht
    grind
  · apply Classical.byContradiction
    intro bad
    have h := Rat.mul_lt_mul_of_pos_right (show 1 < u by grind) ht
    grind

theorem pair_chamber (u v : Rat)
    (hlo : 40/43 ≤ u) (hlo' : 1/3 ≤ v) : 1 ≤ u+v := by grind

#print axioms source_anchor
#print axioms source_anchor_scaled
#print axioms target_anchor
#print axioms target_penalty
#print axioms one_high_light
#print axioms light_rounded_lower_range
#print axioms light_rounded_upper_range
#print axioms average_coefficient_small
#print axioms average_coefficient_large
#print axioms fourth_identity
#print axioms third_identity
#print axioms endpoint_linearization
#print axioms cubic_chord_factor
#print axioms raw_cap_quadratic
#print axioms rational_constants
#print axioms log_two_bound
#print axioms light_interpolation
#print axioms heavy_interpolation
#print axioms pair_chamber

end Erdos708.WideNearUnitCore
