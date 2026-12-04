import Std
import Lean

namespace Erdos708.DualRoundingCurve

-- Per group, a is the downward change and q is the selected proportion.
theorem group_envelope (a q : Rat) 
    (hq : 0 ≤ q) (hr : q ≤ 1) :
    min (a*q) ((1/2-a)*(1-q)) ≤ (1/2)*q*(1-q) := by
  by_cases h : a ≤ (1-q)/2
  · have hprod := Rat.mul_nonneg (show 0 ≤ (1-q)/2-a by grind) hq
    grind
  · have c : 1/2-a ≤ q/2 := by grind
    have k : 0 ≤ 1-q := by grind
    have hprod := Rat.mul_nonneg (show 0 ≤ q/2-(1/2-a) by grind) k
    grind

-- This weighted identity yields Jensen after summing, using Σ N (q-θ)=0.
theorem tangent_identity (q θ : Rat) :
    θ*(1-θ) + (1-2*θ)*(q-θ) - q*(1-q) = (q-θ)^2 := by grind

theorem quadratic_budget (θ density error : Rat)
    (h : θ ≤ 2*density + θ*(1-θ)/2 + error) :
    θ^2 + θ ≤ 4*density + 2*error := by grind

-- The binary field certificate sharpens Z to twice the density.
theorem binary_quadratic (θ ρ : Rat)
    (h : (θ-2*ρ)*(2*ρ+1-θ) ≤ ρ*(1-θ)) :
    0 ≤ θ^2-(1+5*ρ)*θ+3*ρ+4*ρ^2 := by grind

theorem excess_polynomial (θ ρ : Rat) :
    θ^2-(1+5*ρ)*θ+3*ρ+4*ρ^2 =
      (θ-2*ρ)^2-(1+ρ)*(θ-2*ρ)+ρ*(1-2*ρ) := by grind

theorem root_selector_test (ρ : Rat) :
    1^2-(1+ρ)*1+ρ*(1-2*ρ) = -2*ρ^2 := by grind

#print axioms binary_quadratic
#print axioms excess_polynomial
#print axioms root_selector_test
#print axioms group_envelope
#print axioms tangent_identity
#print axioms quadratic_budget
end Erdos708.DualRoundingCurve
