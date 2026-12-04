import Std
import Lean

namespace Erdos708.December4

def hinge (x : Rat) : Rat := max (x - 1) 0

theorem saturated_increment (x u : Rat) (hx : 1 ≤ x) (hu : 0 ≤ u) :
    hinge (x + u) = hinge x + u := by
  unfold hinge
  grind

theorem heavy_increment (x y δ : Rat) (hx : 1 - δ ≤ x) (hy : 0 ≤ y)
    (hδ : 0 ≤ δ) : hinge x + y - δ ≤ hinge (x + y) := by
  unfold hinge
  grind

-- The final entropy bound after the logarithms are bounded analytically.
theorem entropy_numerator (L : Rat) (hL : 1 ≤ L) :
    (427/100 : Rat)*L + 258/100 ≤ (137/200)*(10*L) := by
  grind

theorem entropy_gap : (2 : Rat) + 1/10 + 137/200 < 3 - 11/1000 := by
  cbv

-- Both endpoints used to pay the light-prime contribution on heavy target rows.
theorem triple_transfer_constants :
    (203/200 : Rat)*(98/100) ≤ 1 ∧
    (103/100 : Rat)*(142/100)^3/6 < (98/100)/(198/100) ∧
    (1 : Rat) < (99/100)*(103/100) := by
  cbv

def massReserve (x y dickman : Rat) : Rat :=
  let t : Rat := 63/50
  let baseline : Rat := 15/1000
  let diagonal : Rat := 5/1000
  let smallPairs := max 0 ((max 0 (x-694/1000))^2 - diagonal)
  let avoidance := max 0 (1 - t + (1-t/3)*(x^2-diagonal)/2 - baseline)
  t - (1-baseline)*t^2/6 + ((t-y)^2*(dickman-baseline)+smallPairs*avoidance)/6 - 1

theorem mass_branches :
    let target : Rat := 1/20000
    target < massReserve 0 (97/100) (100/1000) ∧
    target < massReserve (97/100) 1 (86/1000) ∧
    target < massReserve 1 (103/100) (73/1000) ∧
    target < massReserve (103/100) (106/100) (61/1000) ∧
    target < massReserve (106/100) (109/100) (51/1000) ∧
    target < massReserve (109/100) (126/100) (15/1000) := by
  cbv

-- q*x = 1 modulo p and p divides N imply q*(s*x-N) = s modulo p.
theorem obstruction_identity (q x N s : Int) :
    s - q*(s*x-N) = -s*(q*x-1) + q*N := by
  grind

theorem nonzero_residual (q s c : Int) (hs : 0 < s) (hsq : s < q) :
    s - q*c ≠ 0 := by
  by_cases hc : c ≤ 0
  · have hq : 0 ≤ q := by omega
    have hv : q*c ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos hq hc
    omega
  · have hq : 0 ≤ q := by omega
    have hc1 : 1 ≤ c := by omega
    have hv := Int.mul_le_mul_of_nonneg_left hc1 hq
    simp only [Int.mul_one] at hv
    omega

#print axioms saturated_increment
#print axioms heavy_increment
#print axioms entropy_numerator
#print axioms entropy_gap
#print axioms triple_transfer_constants
#print axioms mass_branches
#print axioms obstruction_identity
#print axioms nonzero_residual

end Erdos708.December4
