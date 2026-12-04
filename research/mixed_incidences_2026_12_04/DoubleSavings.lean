import Std
import Lean

namespace Erdos708.DoubleSavings

private def g (s : Rat) := s^4/8-s^5/20
private def v : Rat := 19/50
private def gp : Rat := v^3/2-v^4/4
private def l : Rat := (21/100)^2/2
private def base (m : Rat) := l*(m-36/125) - (21/100)^3/3 - (v*gp-g v)
private def margin (m : Rat) := base m - (11/100 - m/4+m^3/6)

private theorem sqNN (x : Rat) : 0 ≤ x*x := by
  by_cases h : 0 ≤ x
  · exact Rat.mul_nonneg h h
  · have p := Rat.mul_nonneg (show 0 ≤ -x by grind) (show 0 ≤ -x by grind)
    grind

theorem power_reserve (h s m : Rat) (hh : 0 ≤ h) (hs : 0 ≤ s) (hs1 : s ≤ 1)
    (mass : m-36/125 ≤ h+s) : base m ≤ h^3/6+g s := by
  have h1 := Rat.mul_nonneg (sqNN (h-21/100)) (show 0 ≤ h+2*(21/100) by grind)
  have p1 := Rat.mul_nonneg hs hs
  have p2 := Rat.mul_nonneg (show 0 ≤ 5-2*s by grind) (show 0 ≤ s*s+2*(19/50)*s by grind)
  have coeff : 0 ≤ (5-2*s)*(s*s+2*(19/50)*s+3*(19/50)^2)-8*(19/50)^3 := by grind
  have h2 := Rat.mul_nonneg (sqNN (s-19/50)) coeff
  unfold base l g gp v
  grind

private theorem endpoints : 0 ≤ margin (2/3) ∧ 0 ≤ margin (22/25) := by cbv

theorem cubic_window (m : Rat) (hm : 2/3 ≤ m) (hM : m ≤ 22/25) :
    11/100-m/4+m^3/6 ≤ base m := by
  have ea := Rat.mul_nonneg (show 0 ≤ 22/25-m by grind) endpoints.1
  have eb := Rat.mul_nonneg (show 0 ≤ m-2/3 by grind) endpoints.2
  have p := Rat.mul_nonneg (show 0 ≤ m-2/3 by grind) (show 0 ≤ 22/25-m by grind)
  have q := Rat.mul_nonneg p (show 0 ≤ m+2/3+22/25 by grind)
  unfold margin base l gp g v at *
  grind

theorem log_comparison : (4/3 : Rat) < 1+36/125+(36/125)^2/2+(36/125)^3/6 := by cbv


/-- Scalar comparison after the two arithmetic reserve estimates have been supplied. -/
theorem family (x z r m : Rat) (hm : 0 ≤ m) (hr : r ≤ 11/100)
    (hz : 0 ≤ z) (hxr : x ≤ r) (hzx : z ≤ x) (pair : x+2*z ≤ m^2/2)
    (reserve : 2/3 ≤ m → m ≤ 22/25 → z ≤ m^3/6-base m) :
    x+z ≤ m/4 := by
  by_cases a : m ≤ 1/2
  · have p := Rat.mul_nonneg hm (show 0 ≤ 1/2-m by grind)
    grind
  by_cases b : m ≤ 2/3
  · have p := Rat.mul_nonneg (show 0 ≤ m-1/3 by grind) (show 0 ≤ 2/3-m by grind)
    grind
  by_cases c : m ≤ 22/25
  · have p := reserve (by grind) c
    have q := cubic_window m (by grind) c
    grind
  · grind

#print axioms family

#print axioms power_reserve
#print axioms cubic_window
end Erdos708.DoubleSavings
