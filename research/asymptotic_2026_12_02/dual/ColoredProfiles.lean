import Std
import Lean

namespace Erdos708.ColoredProfiles

/-- Improved cubic envelope for the wider pair region. -/
theorem wide_high_cubic (t : Rat) (h₀ : 0 ≤ t) (h₁ : t ≤ 2/5) :
    (131/250 : Rat)*(1-t) ≤ 109/200 - (2/3)*(t-t*t/2+t*t*t/3) := by
  have hSq := Rat.mul_nonneg h₀ h₀
  have h₃ := Rat.mul_le_mul_of_nonneg_right h₁ hSq
  have hPos : 0 ≤ (t-321/1100)*(t-321/1100) := by
    by_cases h : 0 ≤ t-321/1100
    · exact Rat.mul_nonneg h h
    · have hm : 0 ≤ -(t-321/1100) := by grind
      have hprod := Rat.mul_nonneg hm hm
      grind
  grind

/-- Tangent at two fifths, using an upper bound on log(7/5). -/
theorem wide_high_tangent (t : Rat) (h₁ : 2/5 ≤ t) :
    (131/250 : Rat)*(1-t) ≤ 109/200 - (2/3)*(128/375+(5/7)*(t-2/5)) := by
  grind

theorem wide_small_band (t : Rat) (h₁ : t ≤ 2/25) :
    (131/250 : Rat)*(1-t) ≤ 27/50-(141/200)*t := by
  grind

theorem wide_color_budget :
    (249/500 : Rat)*(524/125)*(12/25) > 1 ∧
    (249/500 : Rat)*(108/25)*(12/25) > 1 ∧
    (249/500 : Rat)*(524/125) > 41/20 ∧
    (109/200 : Rat)-(2/3)*(3/4) > (524/125)*(1/100) ∧
    (2 : Rat)*2*((23/48)+(23/48)^3/3+(23/48)^5/5)/(96/25) > 27/50 ∧
    (50/71 : Rat) < 141/200 ∧
    (1/2 : Rat)*2*((1/2)+(1/2)^3/3+(1/2)^5/5)>109/200 ∧
    (1 : Rat)+3/4+(3/4)^2/2>2 ∧
    (49/25 : Rat)/(24/25) < 41/20 ∧
    (1 : Rat) + 49/25 + (49/25)^2/2 + (49/25)^3/6 + (49/25)^4/24 +
      (49/25)^5/120 + (49/25)^6/720 > 7 := by cbv

/-- Filling the union to the number of source rows never exceeds the
    one-position-per-row budget before the last prime is repaired. -/
theorem profile_cardinality (used rows bank : Nat)
    (hused : used ≤ rows) (hbank : rows ≤ bank) :
    used + (rows-used) = rows ∧ rows-used ≤ bank-used := by omega

#print axioms wide_high_cubic
#print axioms wide_high_tangent
#print axioms wide_small_band
#print axioms wide_color_budget
#print axioms profile_cardinality
end Erdos708.ColoredProfiles
