import Std
import Lean

namespace Erdos708.MassConstants

def a : Rat := 18/25
def e : Rat := 1-a
def delta : Rat := 3-4*a
def kappa : Rat := delta/e
def uBound : Rat := 317/250
def kBound : Rat := uBound/a
def tCut : Rat := e/kappa
def zCut : Rat := a*tCut
def early : Rat := 543/1000

def baselinePositive : Rat :=
  (uBound^3/3-uBound^2/2+1/6)/a

def extraPositive : Rat :=
  delta/(4*a^4)*((uBound-zCut)^4/4+zCut*(uBound-zCut)^3/3)

def positiveBudget : Rat := baselinePositive + extraPositive

def negativeBudget : Rat :=
  early^2/2-early^3/3-early*e^2/(8*a) -
    delta/a^3*(early^4/(12*a)+early^3/18)

def splitDeficit : Rat := delta/(4*a)*(kBound-tCut)^2

def logBound : Rat := 811/2000

def expTaylor5 (x : Rat) : Rat :=
  1+x+x^2/2+x^3/6+x^4/24+x^5/120

theorem square_root_upper_for_u :
    (0 : Rat) < 3-uBound ∧ (3-uBound)^2 < 3 := by cbv

theorem log_upper_certificate : expTaylor5 logBound > 3/2 := by cbv

theorem enough_early_mass : 1-splitDeficit-logBound > early := by cbv

theorem early_reciprocal_mass_lt_one : early/a < 1 := by cbv

theorem compare_integral_budgets :
    positiveBudget < 79/1000 ∧ negativeBudget > 2/25 ∧
    negativeBudget-positiveBudget > 1/1000 := by cbv

theorem tCut_bounds : (0 : Rat) < tCut ∧ tCut < 1 ∧ zCut < uBound := by cbv

theorem cutoff_coefficients :
    kappa*(1+1/6) ≤ 1 ∧
    kappa*((11/10)/3+1/6) < e ∧
    kappa*(kBound/3+1/6) < e+(1/10)/kBound ∧
    3*e < 1 := by cbv

/-- The positive correction to a triple may be charged to any one
    of its three deficits, when the other two are bounded by e. -/
theorem correction_charged_to_one (x y z w : Rat)
    (hx : 0 ≤ x) (hxe : x ≤ e) (hye : y ≤ e) (hze : z ≤ e)
    (hw : a ≤ w) :
    max (x + y + z - w) 0 ≤ max (3*e-w) 0 / e * x := by
  have hEpos : (0 : Rat) < e := by cbv
  have hEzero : e ≠ 0 := Rat.ne_of_gt hEpos
  have hTwo : 2*e ≤ a := by cbv
  have hNonneg : 0 ≤ w-2*e := by grind
  have hXX : x/e ≤ 1 := by
    apply Rat.le_of_mul_le_mul_right _ hEpos
    simpa only [Rat.div_mul_cancel hEzero, Rat.one_mul] using hxe
  have hId : (3*e-w)/e*x = x-(w-2*e)*(x/e) := by
    rw [Rat.div_def, Rat.div_def]
    have hInv := Rat.mul_inv_cancel e hEzero
    grind
  have hMul := Rat.mul_le_mul_of_nonneg_left hXX hNonneg
  by_cases hw' : 3*e ≤ w
  · have hBound : x+y+z-w ≤ 0 := by grind
    simp [show max (3*e-w) 0 = 0 by grind, show max (x+y+z-w) 0 = 0 by grind, Rat.div_def, Rat.zero_mul]
  · have hMax : max (3*e-w) 0 = 3*e-w := by grind
    rw [hMax, hId]
    have hY : x+y+z-w ≤ x-(w-2*e)*(x/e) := by grind
    have h0 : 0 ≤ x-(w-2*e)*(x/e) := by
      have hq : 0 ≤ (3*e-w)/e := by
        rw [Rat.div_def]
        exact Rat.mul_nonneg (by grind) (Rat.le_of_lt (Rat.inv_pos.mpr hEpos))
      rw [← hId]
      exact Rat.mul_nonneg hq hx
    grind


/-- Convexity of the positive part, in the form used for each target pair. -/
theorem target_pair_charge (x y w : Rat)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hxe : x ≤ e) (hye : y ≤ e)
    (hw : a ≤ w) :
    max (3*(x+y)/2-w) 0 / 3 ≤ (max (3*e-w) 0 / e) * (x+y) / 6 := by
  have hE : (0 : Rat) < e := by cbv
  have hD : (2*e : Rat) ≠ 0 := Rat.ne_of_gt (by cbv)
  have hEzero : e ≠ 0 := Rat.ne_of_gt hE
  have hW : 0 ≤ w := by
    have ha : (0 : Rat) ≤ a := by cbv
    exact Rat.le_trans ha hw
  have hPos : 0 < (2 * e : Rat) := by cbv
  have hz : (x+y)/(2*e) ≤ 1 := by
    apply Rat.le_of_mul_le_mul_right _ hPos
    rw [Rat.div_mul_cancel hD, Rat.one_mul]
    grind
  have hWmul := Rat.mul_le_mul_of_nonneg_left hz hW
  have hScale : (3*e-w)/e * (x+y) / 6 =
      (3*(x+y)/2-w*((x+y)/(2*e)))/3 := by
    simp only [Rat.div_def]
    have hInv := Rat.mul_inv_cancel e hEzero
    have hInv2 := Rat.mul_inv_cancel (2*e) hD
    grind
  by_cases h : 3*e ≤ w
  · have hmax : max (3*e-w) 0 = 0 := by grind
    have hg : max (3*(x+y)/2-w) 0 = 0 := by
      have hm := Rat.mul_le_mul_of_nonneg_left
        (show x+y ≤ 2*e by grind) (by cbv : (0 : Rat) ≤ 3/2)
      grind
    rw [hmax, hg]
    simp [Rat.div_def, Rat.zero_mul]
  · have hmax : max (3*e-w) 0 = 3*e-w := by grind
    rw [hmax]
    have hnon : 0 ≤ (3*e-w)/e * (x+y) / 6 := by
      have hRaw := Rat.mul_nonneg (show 0 ≤ (3*e-w) by grind)
        (Rat.le_of_lt (Rat.inv_pos.mpr hE))
      rw [Rat.div_def, Rat.div_def]
      exact Rat.mul_nonneg (Rat.mul_nonneg hRaw (by grind)) (by cbv)
    have hUpper : (3*(x+y)/2-w)/3 ≤ (3*e-w)/e * (x+y)/6 := by
      rw [hScale]
      rw [Rat.div_def, Rat.div_def]
      exact Rat.mul_le_mul_of_nonneg_right (by grind) (by cbv)
    by_cases hTemp : 0 ≤ 3*(x+y)/2-w
    · simpa [show max (3*(x+y)/2-w) 0 = 3*(x+y)/2-w by grind] using hUpper
    · rw [show max (3*(x+y)/2-w) 0 = 0 by grind]
      simpa [Rat.div_def, Rat.zero_mul] using hnon

/-- The single bad continuation's excess is bounded by a square. -/
theorem continuation_product_le_square (b T h : Rat) (hbT : b ≤ T) :
    max (b-h) 0 * (T-b) ≤ (max (T-h) 0)^2/4 := by
  by_cases hb : h ≤ b
  · have hT : h ≤ T := Rat.le_trans hb hbT
    rw [show max (b-h) 0 = b-h by grind, show max (T-h) 0 = T-h by grind]
    have hSq : 0 ≤ (2*b-T-h)*(2*b-T-h) := by
      by_cases hs : 0 ≤ 2*b-T-h
      · exact Rat.mul_nonneg hs hs
      · exact (show 0 ≤ (2*b-T-h)*(2*b-T-h) by
          have hNeg : 0 ≤ -(2*b-T-h) := by grind
          have hMul := Rat.mul_nonneg hNeg hNeg
          grind)
    grind
  · rw [show max (b-h) 0 = 0 by grind, Rat.zero_mul]
    have hn : 0 ≤ max (T-h) 0 := by grind
    have hsq := Rat.mul_nonneg hn hn
    grind

#print axioms compare_integral_budgets
#print axioms correction_charged_to_one
#print axioms target_pair_charge
#print axioms continuation_product_le_square
end Erdos708.MassConstants
