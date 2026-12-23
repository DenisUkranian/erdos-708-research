import Formulas17
import Classify17

/-!
Closing the numerical argument of the explicit supplement. The bound on
long distances works at all levels. This replaces the last appeal to
Rosser and Schoenfeld in the large-deficit range by the elementary
prime-count estimates in Prime17.

Bridge17 and Final17 supply the hypotheses for this numerical argument.
-/

namespace Erdos708.Endgame17
open Finite17 Records17 Finset

private theorem count_bound {δ j x : ℕ} (hd : 6 ≤ δ) (hx : x ≤ j)
    (h : χ j / 4 ≤ 28/25 * (δ:ℝ) + 1/2) : 3*x ≤ 58*δ := by
  by_cases hi : 120 ≤ j
  · have a : (j:ℝ) / 4 + 1/2 ≤ χ j := χ_quarter hi
    have b : (6:ℝ) ≤ δ := by exact_mod_cast hd
    have c : 3*(j:ℝ) ≤ 58*δ := by linarith
    have d : 3*j ≤ 58*δ := by exact_mod_cast c
    omega
  by_cases lo : 117 ≤ j
  · have h' : 2*(Nat.primeCounting j:ℝ)+57 ≤ j := by exact_mod_cast prime_117 lo
    have d : 6 < δ := by
      by_contra! hv
      have u : (δ:ℝ) ≤ 6 := by exact_mod_cast hv
      unfold χ at h
      linarith
    omega
  omega

private theorem parabola {d x v : ℝ} (hd : 6 ≤ d) (hx : 0 ≤ x)
    (hu : 3*x ≤ 58*d) (hv : 0 ≤ v) (h : 87 ≤ x → x/16 - 5/16 ≤ v) :
    18 + 7*x^2/16 + 32*d*(28/25*d + 1/2 - v) < 167*d^2 := by
  have hd0 : 0 ≤ d := by linarith
  have hd1 := mul_nonneg hd0 (sub_nonneg.mpr hd)
  have hd2 := mul_nonneg (sub_nonneg.mpr hd) (sub_nonneg.mpr hd)
  by_cases low : x < 87
  · have hm := mul_nonneg hd0 hv
    have hs := mul_nonneg (sub_nonneg.mpr low.le) (show 0 ≤ 87+x by linarith)
    nlinarith
  have hcost := mul_nonneg hd0 (sub_nonneg.mpr (h (le_of_not_gt low)))
  have a := mul_nonneg hx (sub_nonneg.mpr hu)
  have b := mul_nonneg hd0 (sub_nonneg.mpr hu)
  nlinarith

/-- Closing the large-deficit case over the reals. The variable j witnesses
a value of the level count at least x. -/
theorem large_case {δ n x j a w : ℕ} {T : ℝ}
    (hd : 6 ≤ δ) (hn : 289*δ*δ < n) (hx : x ≤ j)
    (ht : χ j / 4 ≤ T) (hc : T ≤ 28/25*(δ:ℝ) + 1/2)
    (hw : 16*w ≤ 7*x^2)
    (ha : (a:ℝ) ≤ 18 + w + 32*(δ:ℝ)*(28/25*δ + 1/2 - T))
    (hl : n - Nat.primeCounting (2*n) ≤ a) : False := by
  have hd' : (6:ℝ) ≤ δ := by exact_mod_cast hd
  have hu : 3*(x:ℝ) ≤ 58*δ := by exact_mod_cast count_bound hd hx (ht.trans hc)
  have hh : 87 ≤ (x:ℝ) → (x:ℝ)/16 - 5/16 ≤ T := by
    intro h
    have hlo : 87 ≤ x := by exact_mod_cast h
    have hp : 4*(Nat.primeCounting j:ℝ) ≤ j+7 := by
      exact_mod_cast prime_87 (hlo.trans hx)
    have h' : (x:ℝ) ≤ j := by exact_mod_cast hx
    unfold χ at ht
    linarith
  have cost := parabola hd' (Nat.cast_nonneg x) hu
    ((div_nonneg (χ_nonneg j) (by norm_num : (0:ℝ) ≤ 4)).trans ht) hh
  have upper : (a:ℝ) < 167*(δ:ℝ)^2 := by
    have hw' : 16*(w:ℝ) ≤ 7*(x:ℝ)^2 := by exact_mod_cast hw
    linarith
  have ua : a < 167*δ^2 := by exact_mod_cast upper
  have big : 296 ≤ 2*n := by nlinarith
  have hp := prime_21 big
  have la : 58*n ≤ 100*a := by omega
  nlinarith

/-- Numerical budgets and coefficients in the two ranges. -/
noncomputable def allowance (δ : ℕ) (b : Bool) : ℝ :=
  if δ ≤ 5 then budget (row δ b) else 28/25*δ + 1/2

noncomputable def factor (δ : ℕ) (b : Bool) : ℝ :=
  if δ ≤ 5 then ((row δ b).K : ℝ) else 32*(δ:ℝ)

/-- Uniform endgame for any finite set U of actual qualifying records. -/
theorem close {δ n a M s : ℕ} {P : Finset ℕ} {z : ℕ → ℝ}
    (hδ : 1 ≤ δ) (hn : 289*δ*δ < n) (b : Bool)
    (nn : ∀ p ∈ P, 0 ≤ z p)
    {U : Finset (ℕ × ℕ)} (hU : ∀ u ∈ U, IsRecord δ M P z u)
    {jx jy jz : ℕ} (hx : N P z s M (1/4) ≤ jx) (hy : N P z s M (1/2) ≤ jy)
    (hz : N P z s M (5/8) ≤ jz) {T : ℝ}
    (ht : χ jx / 4 + (if δ ≤ 5 then χ jy / 4 else 0) +
          (if δ = 1 then χ jz / 8 else 0) ≤ T)
    (hc : T ≤ allowance δ b)
    (ha : (a:ℝ) ≤ 18 + U.card + factor δ b * (allowance δ b - T))
    (hl : n - Nat.primeCounting (2*n) + (if δ ≤ 5 then (row δ b).excluded else 0) ≤ a) :
    False := by
  by_cases small : δ ≤ 5
  · simp only [allowance,factor,if_pos small] at ht hc ha hl
    have m := marks12_capped hδ small b nn s hU
    have m' : 12*(U.card:ℝ) ≤ (marks12 (row δ b)
        (N P z s M (1/4)) (N P z s M (1/2)) (N P z s M (5/8)) : ℝ) := by exact_mod_cast m
    exact real_cases_of_witnesses hδ small b hn
      (N_antitone P z s M (by norm_num : (1:ℝ)/4 ≤ 1/2))
      (N_antitone P z s M (by norm_num : (1:ℝ)/2 ≤ 5/8)) hx hy hz ht hc (by linarith) hl
  · have ne : δ ≠ 1 := by omega
    simp only [allowance,factor,if_neg small,if_neg ne,add_zero] at ht hc ha hl
    exact large_case (by omega) hn hx ht hc (large_mark nn s hU) ha hl

end Erdos708.Endgame17
