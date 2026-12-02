import Std
import Lean

namespace Erdos708.OneSpareUnion

def pos (x : Rat) : Rat := max 0 x

def cubic (x : Rat) : Rat := x*x/2-x*x*x/6

def shifted (d s : Rat) : Rat :=
  let v := min (1 : Rat) s
  v - 2 * pos (cubic v - d)

def src (lambda s : Rat) : Rat :=
  (406/1000)*min (1 : Rat) lambda
    + (134/1000)*shifted (pos (s-1)) s
    + (155/1000)*shifted (pos (lambda-1)) s

def dst (lambda s : Rat) : Rat :=
  let v := pos (s-406/1000)
  1 - 1 / (1+lambda+s*s/2+v*v*v/6)

def boxWorks : Nat → Nat → Nat → Nat → Nat → Bool
  | 0, l0, l1, s0, s1 =>
    s0 > l1 || decide (src ((l1 : Rat)/100) ((s1 : Rat)/100) <
      dst ((l0 : Rat)/100) ((s0 : Rat)/100))
  | fuel+1, l0, l1, s0, s1 =>
    if s0 > l1 || decide (src ((l1 : Rat)/100) ((s1 : Rat)/100) <
      dst ((l0 : Rat)/100) ((s0 : Rat)/100)) then true
    else if l1-l0 ≥ s1-s0 then
      let m := (l0+l1)/2
      boxWorks fuel l0 m s0 s1 && boxWorks fuel m l1 s0 s1
    else
      let m := (s0+s1)/2
      boxWorks fuel l0 l1 s0 m && boxWorks fuel l0 l1 m s1

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem compressed_grid : boxWorks 18 50 230 0 230 = true := by decide +kernel

theorem cubic_change (a b : Rat) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    0 ≤ cubic b - cubic a ∧ 2 * (cubic b - cubic a) ≤ b-a := by
  have k1 : 0 ≤ b-a := by grind
  have k2 : 0 ≤ a := ha
  have k3 : 0 ≤ b := by grind
  have k4 : 0 ≤ 1-b := by grind
  have k5 : 0 ≤ 1-a := by grind
  have h1 := Rat.mul_nonneg k4 k4
  have h2 := Rat.mul_nonneg k4 k5
  have h3 := Rat.mul_nonneg k5 k5
  have h4 : 0 ≤ a+b-a*a/3-a*b/3-b*b/3 := by
    have aa := Rat.mul_nonneg k2 k5
    have bb := Rat.mul_nonneg k3 k4
    have ab := Rat.mul_nonneg k2 k4
    grind
  have h5 : 0 ≤ 1-(a+b-a*a/3-a*b/3-b*b/3) := by grind
  have h6 := Rat.mul_nonneg k1 h4
  have h7 := Rat.mul_nonneg k1 h5
  unfold cubic
  grind

theorem scalar_addition (s d e : Rat) (hle : d ≤ e) :
    shifted d s ≤ shifted e s := by
  unfold shifted pos
  grind

theorem scalar_shift (a b d : Rat) (ha : 0 ≤ a) (hab : a ≤ b) :
    shifted d a ≤ shifted d b := by
  have hma : 0 ≤ min (1 : Rat) a := by grind
  have hmab : min (1 : Rat) a ≤ min (1 : Rat) b := by grind
  have hmb : min (1 : Rat) b ≤ 1 := by grind
  have h := cubic_change (min 1 a) (min 1 b) hma hmab hmb
  unfold shifted pos
  grind

theorem exact_large_mass :
    (23/10 : Rat)/(1 + 23/10) > 694/1000 := by grind

#print axioms compressed_grid
#print axioms cubic_change
#print axioms scalar_addition
#print axioms scalar_shift
#print axioms exact_large_mass

end Erdos708.OneSpareUnion
