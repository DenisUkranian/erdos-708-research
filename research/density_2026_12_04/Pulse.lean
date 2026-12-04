import Std
import Lean

namespace Erdos708.Pulse

-- c = 1011/10000 is a rational certified replacement for 5 - 2*sqrt(6).
def c : Rat := 1011/10000

theorem constant_bound : 0 < c ∧ c < 1/2 ∧ (1-c)^2 ≤ 8*c := by cbv

theorem parabola (x c : Rat) (hc : (1-c)^2 ≤ 8*c) :
    (1-c)*x-2*x^2 ≤ c := by
  by_cases h : 0 ≤ 4*x-(1-c)
  · have hp := Rat.mul_nonneg h h
    grind
  · have h' : 0 ≤ 1-c-4*x := by grind
    have hp := Rat.mul_nonneg h' h'
    grind

theorem bottleneck (s u θ : Rat) (hs : 0 ≤ s) (hu : 0 ≤ u)
    (hsu : s + u = 1/2) : min (θ*s) ((1-θ)*u) ≤ 2*s*u := by
  have halfeq : (2:Rat)*(1/2) = 1 := by cbv
  have hd : 2*s+2*u = 1 := by grind
  by_cases h : θ ≤ 2*u
  · have h1 : 0 ≤ 2*u-θ := by grind
    have hp := Rat.mul_nonneg h1 hs
    grind
  · have h1 : 0 ≤ 2*s-(1-θ) := by grind
    have hp := Rat.mul_nonneg h1 hu
    grind

-- The central pulse case, assuming the elementary bound K ≥ min(s,u).
theorem central_case (s u θ k c : Rat) (hs : 0 ≤ s) (hu : 0 ≤ u)
    (hsu : s + u = 1/2) (hk : min s u ≤ k) (hc : 0 ≤ c)
    (hmargin : (1-c)^2 ≤ 8*c) :
    min (θ*s) ((1-θ)*u) - c*min k u ≤ c := by
  have hb := bottleneck s u θ hs hu hsu
  have hc' : 0 ≤ min k u - min s u := by grind
  have hp := Rat.mul_nonneg hc hc'
  have hm := parabola (min s u) c hmargin
  by_cases h : s ≤ u
  · have he : min s u = s := by grind
    have hi : 2*s*u = s-2*s^2 := by grind
    grind
  · have he : min s u = u := by grind
    have hi : 2*s*u = u-2*u^2 := by grind
    grind

-- Lower obstruction from a pure light tie and mixed heavy-light ties.
theorem minimax_obstruction (v g0 g1 g : Rat)
    (hv : 0 ≤ v) (h0 : g0 ≤ g) (h1 : g1 ≤ g)
    (hlower : v*(1-2*v) ≤ g1+v*g0) :
    v*(1-2*v) ≤ (1+v)*g := by
  have hdiff : 0 ≤ g-g0 := by grind
  have hp := Rat.mul_nonneg hv hdiff
  grind

theorem sharp_identity (v t : Rat) (hc : (1-t)^2 = 8*t) :
    8*(t*(1+v)-v*(1-2*v)) = (4*v-(1-t))^2 := by grind

theorem band_obstruction :
    ((1:Rat)-101/125)*(1/625)/2 = 12/78125 := by cbv

#print axioms minimax_obstruction
#print axioms sharp_identity
#print axioms band_obstruction
#print axioms constant_bound
#print axioms parabola
#print axioms bottleneck
#print axioms central_case

end Erdos708.Pulse
