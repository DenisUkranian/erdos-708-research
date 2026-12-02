import Std
import Lean

namespace Erdos708.DensityBudget
set_option maxRecDepth 4096

theorem numeric_thresholds :
    (317/250 : Rat)/(9/10) < 71/50 ∧ (71/50 : Rat)^3/6 < 1/2 ∧
    (317/250+1 : Rat)^2+2*(317/250+1) < 10 := by cbv

theorem small_mass_triangle (b : Rat) (hb₀ : 0 ≤ b) (hb₁ : b ≤ 1) :
    b*b/2 ≤ b-b*b/2 := by
  have prod := Rat.mul_nonneg hb₀ (show 0 ≤ 1-b by grind)
  grind

theorem large_mass_triangle (b m : Rat) (hb : 1 ≤ b)
    (hm₀ : 0 ≤ m) (hm₁ : m ≤ 71/50) :
    m^3/6 ≤ b/(1+b) := by
  have hk : 0 ≤ (71/50 : Rat) := by cbv
  have hsq₁ := Rat.mul_le_mul_of_nonneg_right hm₁ hm₀
  have hsq₂ := Rat.mul_le_mul_of_nonneg_left hm₁ hk
  have hsq : m*m ≤ (71/50 : Rat)*(71/50 : Rat) := Rat.le_trans hsq₁ hsq₂
  have hcube₁ := Rat.mul_le_mul_of_nonneg_right hsq hm₀
  have hkSq := Rat.mul_nonneg hk hk
  have hcube₂ := Rat.mul_le_mul_of_nonneg_left hm₁ hkSq
  have hcube : m^3 ≤ (71/50 : Rat)^3 := by
    simpa [Rat.pow_succ] using Rat.le_trans hcube₁ hcube₂
  have hdiv : m^3/6 ≤ (71/50 : Rat)^3/6 := by
    simp only [Rat.div_def]
    exact Rat.mul_le_mul_of_nonneg_right hcube (by cbv)
  have hsmall : (71/50 : Rat)^3/6 ≤ 1/2 := by cbv
  have positive : 0 < 1+b := by grind
  have hlarge : (1/2 : Rat) ≤ b/(1+b) := by
    apply Rat.le_of_mul_le_mul_right _ positive
    rw [Rat.div_mul_cancel (Rat.ne_of_gt positive)]
    grind
  exact Rat.le_trans (Rat.le_trans hdiv hsmall) hlarge

theorem density_gap_arithmetic (rho n M bad residual Phi : Rat)
    (hrho : 0 < rho) (hrho1 : rho ≤ 1) (hn : 0 < n) (hM : 0 ≤ M)
    (hdensity : rho*M ≤ n) (hbad : (rho/10)*bad ≤ (rho^2/400)*n)
    (hT : 0 ≤ residual) (hT2 : residual*residual ≤ 10*M*bad)
    (hcover : Phi ≤ 2*n + rho*M/10 + residual) :
    Phi < (3-rho^2/400)*n := by
  have hBad : bad ≤ rho*n/40 := by
    apply Rat.le_of_mul_le_mul_left _ hrho
    grind
  have h1 := Rat.mul_le_mul_of_nonneg_left hBad (show 0 ≤ 10*M by
    exact Rat.mul_nonneg (by cbv) hM)
  have h2 := Rat.mul_le_mul_of_nonneg_right hdensity (show 0 ≤ n/4 by
    rw [Rat.div_def]
    exact Rat.mul_nonneg (Rat.le_of_lt hn) (by cbv))
  have htSq : residual*residual ≤ (n/2)*(n/2) := by grind
  have ht : residual ≤ n/2 := by
    apply Classical.byContradiction
    intro bad
    have hlt : n/2 < residual := by grind
    have hHalf : 0 < n/2 := by grind
    have hlt1 := Rat.mul_lt_mul_of_pos_left hlt hHalf
    have hlt2 := Rat.mul_lt_mul_of_pos_right hlt
      (Rat.lt_of_le_of_ne hT (by grind))
    grind
  have hSquare := Rat.mul_le_mul_of_nonneg_right hrho1 (Rat.le_of_lt hrho)
  have hSquare1 : rho*rho ≤ 1 := by grind
  have hMargin := Rat.mul_le_mul_of_nonneg_right hSquare1 (Rat.le_of_lt hn)
  grind

theorem target_payment (high low delta : Rat) (hd : 0 ≤ delta)
    (hh : 1-delta ≤ high) :
    max (high-1) 0 + low-delta ≤ max (high+low-1) 0 := by
  by_cases t : 0 ≤ high-1 <;> grind

#print axioms small_mass_triangle
#print axioms large_mass_triangle
#print axioms density_gap_arithmetic
#print axioms target_payment
end Erdos708.DensityBudget
