import Std
import Lean

namespace Erdos708.PairCorrection

def b (x : Rat) := x * (1-x)

theorem two_coordinate_id (k z x y : Rat) (hk : k=x+y) (hz : z=x*y) :
    b x + b y = k - k*k + 2*z ∧ b x*b y = z*(1-k+z) := by
  subst k; subst z; unfold b; constructor <;> grind

def pairPart (k R z : Rat) := (1-R)*(k-k*k+2*z) - z*(1-k+z)

theorem concentration (k R z z' : Rat) (hR : R ≤ 1/2) (hz : z' ≤ z)
    (hk : 2*z ≤ k) : pairPart k R z' ≤ pairPart k R z := by
  have h := Rat.mul_nonneg (show 0 ≤ z-z' by grind) (show 0 ≤ 1+k-2*R-z-z' by grind)
  unfold pairPart
  grind

theorem product_decreases (x y t : Rat) (hy : y ≤ x) (ht : 0 ≤ t) :
    (x+t)*(y-t) ≤ x*y := by
  have h := Rat.mul_nonneg ht (show 0 ≤ x-y+t by grind)
  grind

theorem two_product (x y : Rat) (hx : 0 ≤ x) (hxx : x ≤ 1) (hy : 0 ≤ y) (hyy : y ≤ 1) :
    2*(x*y) ≤ x+y := by
  have h1 := Rat.mul_nonneg hx (show 0 ≤ 1-y by grind)
  have h2 := Rat.mul_nonneg hy (show 0 ≤ 1-x by grind)
  grind

theorem square_nonneg (x : Rat) : 0 ≤ x*x := by
  by_cases hx : 0 ≤ x
  · exact Rat.mul_nonneg hx hx
  · have h := Rat.mul_nonneg (show 0 ≤ -x by grind) (show 0 ≤ -x by grind)
    grind

theorem large_variance (V u : Rat) (hu : 0 ≤ u)
    (hV : 1/2 ≤ V) (hVu : V ≤ 1+u) : u*(1-u) ≤ V-V*V/2 := by
  by_cases hv1 : V ≤ 1
  · have h1 := Rat.mul_nonneg (show 0 ≤ V-1/2 by grind) (show 0 ≤ 3/2-V by grind)
    have h2 := square_nonneg (u-1/2)
    grind
  · have h1 := Rat.mul_nonneg (show 0 ≤ 1+u-V by grind) (show 0 ≤ V+u-1 by grind)
    have h2 := square_nonneg (1-u)
    grind

theorem decrement (S T x t : Rat) (ht0 : 0 ≤ t) (htx : t ≤ x) (hx : x ≤ 1)
    (hT : 0 ≤ T) (hTS : T ≤ S) (hS : 2 ≤ S+t) :
    0 ≤ S-1-(1-x-t)*T/2 := by
  by_cases h : 0 ≤ 1-x-t
  · have a := Rat.mul_nonneg h (show 0 ≤ S-T by grind)
    have b_ := Rat.mul_nonneg (show 0 ≤ x-t by grind) (show 0 ≤ S by grind)
    have c := Rat.mul_nonneg (show 0 ≤ 1+2*t by grind) (show 0 ≤ S+t-2 by grind)
    have d := Rat.mul_nonneg ht0 (show 0 ≤ 3-2*t by grind)
    grind
  · have a := Rat.mul_nonneg (show 0 ≤ x+t-1 by grind) hT
    grind

theorem decrement_identity (S T x t : Rat) :
    (x*S-x-b x*T/2)-(t*S-t-b t*T/2)=(x-t)*(S-1-(1-x-t)*T/2) := by
  unfold b; grind

#print axioms concentration
#print axioms large_variance
#print axioms decrement
end Erdos708.PairCorrection
