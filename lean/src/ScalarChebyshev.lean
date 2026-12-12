import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic

/-! Explicit control of the prime power contribution above the first powers.
Separate the square, cube and fourth power. The remaining terms are bounded
using the fifth root and a dyadic estimate on the number of terms. -/
namespace Erdos708.IntegralBound.CapShift
open Real Finset Chebyshev

private theorem log_two_small : log 2 ≤ 0.7 := by
  have h := Real.log_le_log (show (0:ℝ) < 2 by norm_num)
    (show (2:ℝ) ≤ 1.01^70 by norm_num)
  rw [log_pow] at h
  norm_num at h
  linarith [Real.log_le_sub_one_of_pos (show (0:ℝ) < 1.01 by norm_num)]

theorem theta_bound (x : ℝ) (hx : 0 ≤ x) : Chebyshev.theta x ≤ 1.4 * x := by
  have hi : log 4 ≤ 1.4 := by
    rw [show (4:ℝ) = 2^2 by norm_num, log_pow]
    norm_num
    linarith [log_two_small]
  exact (theta_le_log4_mul_x hx).trans (mul_le_mul_of_nonneg_right hi hx)

private theorem theta_small (x : ℝ) (hx : 0 ≤ x) (n b : Nat) (hn : x < ↑(n+1))
    (hb : primorial n ≤ 2^b) : theta x ≤ b * 0.7 := by
  rw [theta_eq_log_primorial]
  have hi : ⌊x⌋₊ ≤ n := Nat.lt_succ_iff.mp ((Nat.floor_lt hx).mpr hn)
  have h := Real.log_le_log (show (0:ℝ) < primorial ⌊x⌋₊ by exact_mod_cast primorial_pos _)
    (show (primorial ⌊x⌋₊ : ℝ) ≤ 2^b by exact_mod_cast (primorial_mono hi).trans hb)
  rw [log_pow] at h
  exact h.trans (mul_le_mul_of_nonneg_left log_two_small (by positivity))

private theorem cube_term (x c : ℝ) (hx : 0 < x) (hc : 0 ≤ c) (h : 1 ≤ c^6*x) :
    x^((1:ℝ)/3) ≤ c*√x := by
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 6 ≠ (0:Nat))).mp
  rw [mul_pow, ← Real.rpow_mul_natCast hx.le, show ((1:ℝ)/3) * ↑(6:Nat) = ↑(2:Nat) by norm_num,
    Real.rpow_natCast, show (√x)^6 = x^3 by rw [show 6 = 2*3 by decide, pow_mul, sq_sqrt hx.le]]
  nlinarith only [mul_le_mul_of_nonneg_right h (sq_nonneg x)]

private theorem fourth_term (x c : ℝ) (hx : 0 < x) (hc : 0 ≤ c) (h : 1 ≤ c^4*x) :
    x^((1:ℝ)/4) ≤ c*√x := by
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 4 ≠ (0:Nat))).mp
  rw [mul_pow, ← Real.rpow_mul_natCast hx.le, show ((1:ℝ)/4) * ↑(4:Nat) = 1 by norm_num,
    Real.rpow_one, show (√x)^4 = x^2 by rw [show 4 = 2*2 by decide, pow_mul, sq_sqrt hx.le]]
  nlinarith only [mul_le_mul_of_nonneg_right h hx.le]

private theorem dyadic_tail (k : Nat) (hk : 14 ≤ k) :
    (↑(k-4) : ℝ)^10 ≤ 0.56^10 * ((2:ℝ)^k)^3 := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have step : (↑(k+1-4) : ℝ) ≤ 1.1 * (↑(k-4) : ℝ) := by
      have h : 10*(k+1-4) ≤ 11*(k-4) := by omega
      have hh : 10*(↑(k+1-4) : ℝ) ≤ 11*(↑(k-4) : ℝ) := by exact_mod_cast h
      linarith
    calc
      _ ≤ (1.1 * (↑(k-4) : ℝ))^10 := pow_le_pow_left₀ (by positivity) step _
      _ = 1.1^10 * (↑(k-4) : ℝ)^10 := by rw [mul_pow]
      _ ≤ 8 * (0.56^10 * ((2:ℝ)^k)^3) :=
        mul_le_mul (by norm_num) ih (by positivity) (by norm_num)
      _ = _ := by rw [pow_succ (2:ℝ) k]; ring

private theorem tail_count (x : ℝ) (hx : 16384 ≤ x) (k : Nat) (low : 14 ≤ k)
    (upper : (2:ℝ)^k ≤ x) :
    (↑(k-4):ℝ) * x^((1:ℝ)/5) ≤ 0.56*√x := by
  have xx : 0 < x := by linarith
  have dy : (↑(k-4):ℝ)^10 ≤ 0.56^10*x^3 :=
    (dyadic_tail k low).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) upper 3) (by positivity))
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 10 ≠ (0:Nat))).mp
  rw [mul_pow, mul_pow, ← Real.rpow_mul_natCast xx.le,
    show ((1:ℝ)/5) * ↑(10:Nat) = ↑(2:Nat) by norm_num, Real.rpow_natCast,
    show (√x)^10 = x^5 by rw [show 10 = 2*5 by decide, pow_mul, sq_sqrt xx.le]]
  nlinarith only [mul_le_mul_of_nonneg_right dy (sq_nonneg x)]

private theorem power_tail_estimate (x : ℝ) (k : Nat) (hx : 1000 ≤ x)
    (hk : (2:ℝ)^k ≤ x) (low : 16384 ≤ x → 14 ≤ k) :
    1.4 * x^((1:ℝ)/3) + 1.4 * x^((1:ℝ)/4) +
      (↑(k-4) : ℝ) * theta (x^((1:ℝ)/5)) ≤ 1.2 * √x := by
  have xx : 0 < x := by linarith
  have fifth : (x^((1:ℝ)/5))^5 = x := by
    rw [← Real.rpow_mul_natCast xx.le, show ((1:ℝ)/5) * ↑(5:Nat) = 1 by norm_num, Real.rpow_one]
  by_cases big : 16384 ≤ x
  · have c := cube_term x 0.2 xx (by norm_num) (by linarith)
    have f := fourth_term x 0.091 xx (by norm_num) (by linarith)
    have t := mul_le_mul_of_nonneg_left (theta_bound (x^((1:ℝ)/5)) (by positivity))
      (show (0:ℝ) ≤ ↑(k-4) by positivity)
    have n := tail_count x big k (low big) hk
    linarith only [c, f, t, n, Real.sqrt_nonneg x]
  by_cases mid : 3125 ≤ x
  · have c := cube_term x 0.3 xx (by norm_num) (by linarith)
    have f := fourth_term x 0.14 xx (by norm_num) (by linarith)
    have sm : x^((1:ℝ)/5) < ↑(6+1:Nat) := by
      apply (pow_lt_pow_iff_left₀ (by positivity) (by positivity) (by decide : 5 ≠ (0:Nat))).mp
      rw [fifth]
      norm_num
      linarith
    have t := theta_small _ (by positivity) 6 5 sm (by decide)
    have smallk : k < 14 := by
      by_contra! h
      have b := (pow_le_pow_right₀ (show 1 ≤ (2:ℝ) by norm_num) h).trans hk
      norm_num at b
      contradiction
    have b : (↑(k-4) : ℝ) ≤ 9 := by exact_mod_cast (show k-4 ≤ 9 by omega)
    have hi := mul_le_mul b t (theta_nonneg _) (by norm_num)
    have sq : 55 ≤ √x := Real.le_sqrt_of_sq_le (by linarith)
    norm_num at hi
    linarith only [c, f, hi, sq]
  · have c := cube_term x 0.32 xx (by norm_num) (by linarith)
    have f := fourth_term x 0.18 xx (by norm_num) (by linarith)
    have sm : x^((1:ℝ)/5) < ↑(4+1:Nat) := by
      apply (pow_lt_pow_iff_left₀ (by positivity) (by positivity) (by decide : 5 ≠ (0:Nat))).mp
      rw [fifth]
      norm_num
      linarith
    have t := theta_small _ (by positivity) 4 3 sm (by decide)
    have smallk : k < 12 := by
      by_contra! h
      have b := (pow_le_pow_right₀ (show 1 ≤ (2:ℝ) by norm_num) h).trans hk
      norm_num at b
      linarith
    have b : (↑(k-4) : ℝ) ≤ 7 := by exact_mod_cast (show k-4 ≤ 7 by omega)
    have hi := mul_le_mul b t (theta_nonneg _) (by norm_num)
    have sq : 31 ≤ √x := Real.le_sqrt_of_sq_le (by linarith)
    norm_num at hi
    linarith only [c, f, hi, sq]

private theorem head_term (n k : Nat) (h : n ≤ k) (f : Nat → ℝ) :
    (∑ j ∈ Icc n k, f j) = f n + ∑ j ∈ Icc (n+1) k, f j := by
  rw [← add_sum_Ioc_eq_sum_Icc h]
  have eq : Ioc n k = Icc (n+1) k := by
    ext a
    simp only [mem_Icc,mem_Ioc]
    omega
  rw [eq]

/-- Uniform prime-power tail estimate. No prime-counting asymptotic
or numerical table is used. -/
theorem prime_power_tail (x : ℝ) (hx : 1000 ≤ x) :
    Chebyshev.psi x - Chebyshev.theta x ≤ 2.6 * Real.sqrt x := by
  let k := ⌊log x / log 2⌋₊
  have xx : 0 < x := by linarith
  have lp : 0 < log 2 := log_pos (by norm_num)
  have floor : ∀ n : Nat, n ≤ k ↔ (2:ℝ)^n ≤ x := by
    intro n
    rw [show k = ⌊log x / log 2⌋₊ by rfl, Nat.le_floor_iff (div_nonneg
        (Real.log_nonneg (by linarith)) lp.le), le_div_iff₀ lp, ← Real.log_pow,
        Real.log_le_log_iff (by positivity) xx]
  have hk : 4 ≤ k := (floor 4).mpr (by norm_num; linarith)
  have low : 16384 ≤ x → 14 ≤ k := fun h => (floor 14).mpr (by norm_num; exact h)
  have pay := power_tail_estimate x k hx ((floor k).mp le_rfl) low
  let f := fun j : Nat => theta (x^((1:ℝ)/j))
  have two : f 2 ≤ 1.4 * √x := by
    simpa only [f, Real.sqrt_eq_rpow, Nat.cast_ofNat] using
      theta_bound (x^((1:ℝ)/2)) (by positivity)
  have three : f 3 ≤ 1.4 * x^((1:ℝ)/3) := by
    simpa only [f, Nat.cast_ofNat] using theta_bound (x^((1:ℝ)/3)) (by positivity)
  have four : f 4 ≤ 1.4 * x^((1:ℝ)/4) := by
    simpa only [f, Nat.cast_ofNat] using theta_bound (x^((1:ℝ)/4)) (by positivity)
  have rest : (∑ j ∈ Icc 5 k, f j) ≤ (↑(k-4):ℝ) * theta (x^((1:ℝ)/5)) := by
    have le : ∀ j ∈ Icc 5 k, f j ≤ theta (x^((1:ℝ)/5)) := by
      intro j hj
      have j5 : (5:ℝ) ≤ j := by exact_mod_cast (Finset.mem_Icc.mp hj).1
      exact theta_mono (Real.rpow_le_rpow_of_exponent_le (by linarith)
        (one_div_le_one_div_of_le (by norm_num) j5))
    have h := sum_le_card_nsmul _ _ _ le
    rwa [Nat.card_Icc, show k+1-5 = k-4 by omega, nsmul_eq_mul] at h
  rw [Chebyshev.psi_eq_theta_add_sum_theta (by linarith), add_sub_cancel_left]
  change (∑ j ∈ Icc 2 k, f j) ≤ _
  rw [head_term 2 k (by omega), head_term 3 k (by omega), head_term 4 k hk]
  linarith only [two, three, four, rest, pay]

#print axioms theta_bound
#print axioms prime_power_tail

end Erdos708.IntegralBound.CapShift
