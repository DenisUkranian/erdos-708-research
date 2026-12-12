import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.Complex.ExponentialBounds
import CapShiftInduction
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# The Chebyshev estimate at large lengths
-/

/-! ## Entropy Main -/

namespace Erdos708.IntegralBound.CapShift
open Finset Real
open ArithmeticFunction (vonMangoldt vonMangoldt_sum)
open scoped ArithmeticFunction
noncomputable section

/-- An additive expression for log(n!), evaluated by counting multiples. -/
def LF (n : ℕ) : ℝ :=
  ∑ d ∈ Ioc 0 n, (↑(n/d) : ℝ) * vonMangoldt d

theorem LF_widen {n N : ℕ} (h : n ≤ N) :
    LF n = ∑ d ∈ Ioc 0 N, (↑(n/d) : ℝ) * vonMangoldt d := by
  apply sum_subset (Ioc_subset_Ioc_right h)
  intro d hd hnd
  simp [Nat.div_eq_of_lt (show n < d by
    rw [mem_Ioc] at hd hnd
    omega)]

theorem LF_step (n : ℕ) : LF (n+1) = LF n + log ↑(n+1) := by
  rw [LF_widen (Nat.le_succ n), ← vonMangoldt_sum]
  have E : (n+1).divisors = (Ioc 0 (n+1)).filter (fun d => d ∣ n+1) := by
    ext d
    rw [Nat.mem_divisors, mem_filter, mem_Ioc]
    exact ⟨fun h => ⟨⟨Nat.pos_of_dvd_of_pos h.1 (by omega),
      Nat.le_of_dvd (by omega) h.1⟩, h.1⟩, fun h => ⟨h.2, by omega⟩⟩
  rw [E, sum_filter, ← sum_add_distrib]
  apply sum_congr rfl
  intro d _
  rw [Nat.succ_div]
  split <;> simp [add_mul]

def entropyMain (x : ℝ) := x * log x - x

theorem entropy_step {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    (y-x)*log x ≤ entropyMain y - entropyMain x := by
  have a := Real.log_le_sub_one_of_pos (div_pos hx hy)
  rw [log_div hx.ne' hy.ne'] at a
  have b := mul_le_mul_of_nonneg_right a hy.le
  rw [sub_mul, sub_mul, div_mul_cancel₀ _ hy.ne'] at b
  unfold entropyMain
  linarith

theorem LF_bounds (n : ℕ) (hn : 1 ≤ n) :
    entropyMain n + 1 ≤ LF n ∧ LF n ≤ entropyMain n + 1 + log n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num [LF, entropyMain]
  | succ n hn ih =>
    rw [LF_step]
    push_cast
    have p : 0 < (n : ℝ) := by exact_mod_cast hn
    have a := entropy_step p (show 0 < (n : ℝ)+1 by positivity)
    have b := entropy_step (show 0 < (n : ℝ)+1 by positivity) p
    constructor <;> linarith [ih.1, ih.2]

theorem LF_close (N k : ℕ) (hk : 0 < k) (h : k ≤ N) :
    |LF (N/k) - (entropyMain ((N:ℝ)/k) + 1)| ≤ log N := by
  let n := N/k
  let x : ℝ := (N:ℝ)/k
  have hn : 1 ≤ n := (Nat.le_div_iff_mul_le hk).mpr (by simpa)
  have p : (1:ℝ) ≤ n := by exact_mod_cast hn
  have q : (n:ℝ) ≤ x := Nat.cast_div_le
  have kp : 0 < (k:ℝ) := by exact_mod_cast hk
  have u : x ≤ (n:ℝ) + 1 := by
    apply le_of_lt
    rw [show x = (N:ℝ)/k from rfl, div_lt_iff₀ kp]
    exact_mod_cast (Nat.div_lt_iff_lt_mul hk).mp (Nat.lt_succ_self (N/k))
  have v : x ≤ (N:ℝ) := div_le_self (by positivity) (by exact_mod_cast hk)
  have a := entropy_step (show 0 < (n:ℝ) by linarith) (show 0 < x by linarith)
  have b := entropy_step (show 0 < x by linarith) (show 0 < (n:ℝ) by linarith)
  have e := log_nonneg p
  have f := log_nonneg (p.trans q)
  have g := log_le_log (show 0 < x by linarith) v
  have i := log_le_log (show 0 < (n:ℝ) by linarith) q
  have ⟨l,r⟩ := LF_bounds n hn
  change |LF n - (entropyMain x + 1)| ≤ log N
  rw [abs_le]
  constructor
  · linarith [mul_nonneg (show 0 ≤ (n:ℝ)+1-x by linarith) f]
  · linarith [mul_nonneg (sub_nonneg.mpr q) e]

def entropyC : ℝ := log 2/2 + log 3/3 + log 5/5 - log 30/30

theorem entropyC_lower : 0.88 ≤ entropyC := by
  have a := log_le_log (x := (2:ℝ)^3) (y := 3^2) (by norm_num) (by norm_num)
  have b := log_le_log (x := (2:ℝ)^9) (y := 5^4) (by norm_num) (by norm_num)
  have c := log_le_log (x := (30:ℝ)) (y := 2^5) (by norm_num) (by norm_num)
  simp only [log_pow] at a b c
  norm_num at a b c
  unfold entropyC
  linarith [log_two_gt_d9]

theorem entropy_log {N : ℕ} (hN : 100000 ≤ N) : log N ≤ 0.00012 * N := by
  have h : (100000:ℝ) ≤ N := by exact_mod_cast hN
  have a := log_le_log (x := (100000:ℝ)) (y := 2^17) (by norm_num) (by norm_num)
  rw [log_pow] at a
  norm_num at a
  have b := log_le_sub_one_of_pos (show (0:ℝ) < (N:ℝ)/100000 by linarith)
  rw [log_div (by linarith) (by norm_num)] at b
  linarith [log_two_lt_d9]

theorem entropy_eq (x : ℝ) (hx : 0 < x) :
    entropyMain x + entropyMain (x/30) - entropyMain (x/2) -
      entropyMain (x/3) - entropyMain (x/5) = x*entropyC := by
  unfold entropyMain entropyC
  rw [log_div hx.ne' (by norm_num), log_div hx.ne' (by norm_num),
      log_div hx.ne' (by norm_num), log_div hx.ne' (by norm_num)]
  ring

def entropyH (n : ℕ) : ℝ :=
  LF n + LF (n/30) - LF (n/2) - LF (n/3) - LF (n/5)

theorem entropy_near {N j : ℕ} (hN : 100000 ≤ N) (hj : 0 < j) (h : j ≤ 42) :
    |entropyH (N/j) - (N:ℝ)/j*entropyC| ≤ 0.00061 * N := by
  have b (k : ℕ) (hk : 0 < k) (u : k ≤ 30) :
      |LF (N/j/k) - (entropyMain ((N:ℝ)/j/k) + 1)| ≤ log N := by
    have w := LF_close N (j*k) (by positivity)
      (le_trans (Nat.mul_le_mul h u) (by omega))
    rw [Nat.div_div_eq_div_mul] -- division by a product
    simpa only [Nat.cast_mul,div_mul_eq_div_div] using w
  have b1 := abs_le.mp (b 1 (by decide) (by decide))
  have b2 := abs_le.mp (b 2 (by decide) (by decide))
  have b3 := abs_le.mp (b 3 (by decide) (by decide))
  have b5 := abs_le.mp (b 5 (by decide) (by decide))
  have b30 := abs_le.mp (b 30 (by decide) (by decide))
  norm_num at b1 b2 b3 b5 b30
  have t := entropy_eq ((N:ℝ)/j) (by have : 0 < N := by omega
                                     exact div_pos (by positivity) (by positivity))
  have hlarge : (100000:ℝ) ≤ N := by exact_mod_cast hN
  unfold entropyH
  rw [abs_le]
  constructor <;> linarith [entropy_log hN]

end
end Erdos708.IntegralBound.CapShift

/-! ## Scalar Chebyshev -/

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

/-! ## Entropy Tail -/

/-! Truncating a factorial combination to its large prime terms.
The coefficient of every prime power lies between zero and one. -/
namespace Erdos708.IntegralBound.CapShift
open Finset Real
open ArithmeticFunction (vonMangoldt vonMangoldt_apply_prime vonMangoldt_nonneg)

noncomputable def chiPrimes (N j : ℕ) : ℝ :=
  ∑ p ∈ (Ioc (N/301) N).filter Nat.Prime, (chi (N/p/j) : ℝ) * Real.log p

private theorem chi_cast (t : ℕ) :
    (chi t : ℝ) = (t:ℝ) + ↑(t/30) - ↑(t/2) - ↑(t/3) - ↑(t/5) := by
  have h : t/2 + t/3 + t/5 ≤ t + t/30 := by omega
  rw [chi, Nat.cast_sub h]
  push_cast
  ring

private theorem chi_unit (t : ℕ) : (chi t : ℝ) ≤ 1 := by
  have h : chi t ≤ 1 := by unfold chi; omega
  exact_mod_cast h

private theorem chi_div_comm (N p j : ℕ) : N/p/j = N/j/p := by
  rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, Nat.mul_comm p j]

private theorem entropy_expansion (n : ℕ) :
    entropyH n = ∑ d ∈ Ioc 0 n, (chi (n/d) : ℝ) * vonMangoldt d := by
  rw [entropyH, LF_widen (Nat.div_le_self n 30), LF_widen (Nat.div_le_self n 2),
    LF_widen (Nat.div_le_self n 3), LF_widen (Nat.div_le_self n 5), LF,
    ← sum_add_distrib, ← sum_sub_distrib, ← sum_sub_distrib, ← sum_sub_distrib]
  apply sum_congr rfl
  intro d _
  rw [chi_div_comm n 30 d, chi_div_comm n 2 d, chi_div_comm n 3 d,
    chi_div_comm n 5 d, chi_cast]
  ring

private theorem entropy_split (N j : ℕ) (small : N/301 ≤ N/j) :
    entropyH (N/j) =
      ((∑ p ∈ (Ioc 0 (N/301)).filter Nat.Prime,
        (chi (N/j/p) : ℝ) * log p) + chiPrimes N j) +
      ∑ d ∈ (Ioc 0 (N/j)).filter (fun d => ¬Nat.Prime d),
        (chi (N/j/d) : ℝ) * vonMangoldt d := by
  have large : chiPrimes N j =
      ∑ p ∈ (Ioc (N/301) (N/j)).filter Nat.Prime, (chi (N/j/p) : ℝ) * log p := by
    unfold chiPrimes
    simp only [chi_div_comm N _ j]
    symm
    apply sum_subset (filter_subset_filter _ (Ioc_subset_Ioc_right (Nat.div_le_self N j)))
    intro p hp hn
    have z : N/j < p := by
      obtain ⟨hp,pr⟩ := mem_filter.mp hp
      by_contra! hle
      exact hn (mem_filter.mpr ⟨mem_Ioc.mpr ⟨(mem_Ioc.mp hp).1,hle⟩,pr⟩)
    simp [Nat.div_eq_of_lt z, chi]
  rw [entropy_expansion, ← sum_filter_add_sum_filter_not _ Nat.Prime, large]
  congr 1
  rw [sum_filter _ (fun p => (chi (N/j/p) : ℝ) * log p),
      sum_filter _ (fun p => (chi (N/j/p) : ℝ) * log p),
      sum_Ioc_consecutive _ (Nat.zero_le _) small]
  rw [← sum_filter]
  apply sum_congr rfl
  intro d hd
  rw [vonMangoldt_apply_prime (mem_filter.mp hd).2]

private theorem chiPrimes_bounds {N j : ℕ} (hN : 100000 ≤ N) (hj : 0 < j) (h : j ≤ 42) :
    chiPrimes N j ≤ entropyH (N/j) ∧
    entropyH (N/j) - (1.4 * N / 301 + 2.6 * Real.sqrt ((N:ℝ)/j)) ≤ chiPrimes N j := by
  have small : N/301 ≤ N/j := Nat.div_le_div_left (by omega) hj
  have big : 1000 ≤ N/j := (Nat.le_div_iff_mul_le hj).mpr (by omega)
  let a := ∑ p ∈ (Ioc 0 (N/301)).filter Nat.Prime, (chi (N/j/p) : ℝ) * log p
  let b := ∑ d ∈ (Ioc 0 (N/j)).filter (fun d => ¬Nat.Prime d),
      (chi (N/j/d) : ℝ) * vonMangoldt d
  have pa : 0 ≤ a := by
    apply sum_nonneg
    intro p hp
    have pos : 1 ≤ (p:ℝ) := by exact_mod_cast (mem_filter.mp hp).2.one_le
    exact mul_nonneg (by positivity) (Real.log_nonneg pos)
  have pb : 0 ≤ b := sum_nonneg fun _ _ => mul_nonneg (by positivity) vonMangoldt_nonneg
  have ua : a ≤ 1.4 * N / 301 := calc
    a ≤ Chebyshev.theta (N/301:ℕ) := by
      rw [Chebyshev.theta, Nat.floor_natCast]
      apply sum_le_sum
      intro p hp
      have pos : 1 ≤ (p:ℝ) := by exact_mod_cast (mem_filter.mp hp).2.one_le
      exact mul_le_of_le_one_left (Real.log_nonneg pos) (chi_unit _)
    _ ≤ 1.4 * (↑(N/301) : ℝ) := theta_bound _ (by positivity)
    _ ≤ 1.4 * N / 301 := by
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast
        (Nat.cast_div_le (m := N) (n := 301) (α := ℝ))) (by norm_num)
  have ub : b ≤ 2.6 * Real.sqrt ((N:ℝ)/j) := calc
    b ≤ Chebyshev.psi (N/j:ℕ) - Chebyshev.theta (N/j:ℕ) := by
      rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast]
      apply sum_le_sum
      intro d _
      exact mul_le_of_le_one_left vonMangoldt_nonneg (chi_unit _)
    _ ≤ 2.6 * Real.sqrt (↑(N/j):ℝ) := prime_power_tail _ (by exact_mod_cast big)
    _ ≤ 2.6 * Real.sqrt ((N:ℝ)/j) := mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt Nat.cast_div_le) (by norm_num)
  rw [entropy_split N j small]
  change chiPrimes N j ≤ (a + chiPrimes N j) + b ∧
    a + chiPrimes N j + b - _ ≤ chiPrimes N j
  constructor <;> linarith

theorem chiPrimes_le {N j : ℕ} (hN : 100000 ≤ N) (hj : 0 < j) (h : j ≤ 42) :
    chiPrimes N j ≤ entropyH (N/j) :=
  (chiPrimes_bounds hN hj h).1

theorem chiPrimes_ge {N j : ℕ} (hN : 100000 ≤ N) (hj : 0 < j) (h : j ≤ 42) :
    entropyH (N/j) - (1.4 * N / 301 + 2.6 * Real.sqrt ((N:ℝ)/j)) ≤ chiPrimes N j :=
  (chiPrimes_bounds hN hj h).2

#print axioms chiPrimes_le
#print axioms chiPrimes_ge
end Erdos708.IntegralBound.CapShift

/-! ## Entropy Combination -/

/-! Sum the 17 estimates with their signs. The floor square roots used for
the error terms suffice with room to spare. -/
namespace Erdos708.IntegralBound.CapShift
open Finset Real
noncomputable section

theorem entropy_sqrt {N j s : ℕ} (hN : 100000 ≤ N) (hs : 0 < s) (h : s^2 ≤ j) :
    √((N:ℝ)/j) ≤ (N:ℝ)/(316*s) := by
  have H : (100000:ℝ) ≤ N := by exact_mod_cast hN
  have S : 0 < (s:ℝ) := by exact_mod_cast hs
  have J : (s:ℝ)^2 ≤ j := by exact_mod_cast h
  have J' : (0:ℝ) < j := lt_of_lt_of_le (by positivity) J
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  rw [div_pow, div_le_div_iff₀ J' (by positivity)]
  calc
    _ = (N:ℝ)*99856*s^2 := by ring
    _ ≤ (N:ℝ)*N*j := by gcongr; linarith
    _ = _ := by ring

set_option maxHeartbeats 1400000 in
theorem entropy_combination (N : ℕ) (hN : 100000 ≤ N) (f : ℕ → ℝ)
    (lo : ∀ j : ℕ, 0 < j → j ≤ 42 →
      entropyH (N/j) - (1.4 * N / 301 + 2.6 * √((N:ℝ)/j)) ≤ f j)
    (hi : ∀ j : ℕ, 0 < j → j ≤ 42 → f j ≤ entropyH (N/j)) :
    0 ≤ (coeffs.map (fun a => (a.2:ℝ) * f a.1)).sum := by
  have pos (j s : ℕ) (hs : 0 < s) (hj : s^2 ≤ j) (hu : j ≤ 42) :
      (N:ℝ)/j * entropyC - 0.00061*N -
        (1.4*N/301 + 2.6*((N:ℝ)/(316*s))) ≤ f j := by
    have jp : 0 < j := lt_of_lt_of_le (by positivity) hj
    linarith [(abs_le.mp (entropy_near hN jp hu)).1,
      entropy_sqrt hN hs hj, lo j jp hu]
  have neg (j : ℕ) (hj : 0 < j) (hu : j ≤ 42) :
      f j ≤ (N:ℝ)/j * entropyC + 0.00061*N := by
    linarith [(abs_le.mp (entropy_near hN hj hu)).2, hi j hj hu]
  have j1 := neg 1 (by decide) (by decide)
  have j2 := pos 2 1 (by decide) (by decide) (by decide)
  have j3 := pos 3 1 (by decide) (by decide) (by decide)
  have j5 := pos 5 2 (by decide) (by decide) (by decide)
  have j6 := neg 6 (by decide) (by decide)
  have j7 := pos 7 2 (by decide) (by decide) (by decide)
  have j8 := neg 8 (by decide) (by decide)
  have j9 := pos 9 3 (by decide) (by decide) (by decide)
  have j10 := neg 10 (by decide) (by decide)
  have j11 := pos 11 3 (by decide) (by decide) (by decide)
  have j13 := pos 13 3 (by decide) (by decide) (by decide)
  have j16 := neg 16 (by decide) (by decide)
  have j17 := pos 17 4 (by decide) (by decide) (by decide)
  have j22 := neg 22 (by decide) (by decide)
  have j29 := pos 29 5 (by decide) (by decide) (by decide)
  have j41 := pos 41 6 (by decide) (by decide) (by decide)
  have j42 := pos 42 6 (by decide) (by decide) (by decide)
  have nc := mul_le_mul_of_nonneg_left entropyC_lower (Nat.cast_nonneg (α := ℝ) N)
  have nn : (0:ℝ) ≤ N := by positivity
  norm_num [coeffs] at j1 j2 j3 j5 j6 j7 j8 j9 j10 j11 j13 j16 j17 j22 j29 j41 j42 ⊢
  linarith only [nn, nc, j1, j2, j3, j5, j6, j7, j8, j9, j10, j11, j13, j16, j17, j22, j29, j41, j42]

theorem entropy_sum (N : ℕ) (P : Finset ℕ) (cs : List (ℕ × ℤ)) :
    (∑ p ∈ P, (((cs.map (fun a => a.2 * (chi (N/p/a.1) : ℤ))).sum : ℤ) : ℝ) *
      log p) = (cs.map (fun a => (a.2:ℝ) * ∑ p ∈ P, (chi (N/p/a.1):ℝ)*log p)).sum := by
  induction cs with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, Int.cast_add, Int.cast_mul, Int.cast_natCast,
      add_mul, sum_add_distrib, ih, mul_assoc, mul_sum]

theorem score_eq_sum (N : ℕ) (P : Finset ℕ) :
    (∑ p ∈ P, (score (N/p):ℝ)*log p) =
      (coeffs.map (fun a => (a.2:ℝ) * ∑ p ∈ P, (chi (N/p/a.1):ℝ)*log p)).sum / 128 := by
  rw [← entropy_sum, Finset.sum_div]
  refine sum_congr rfl (fun p _ => ?_)
  unfold score
  rw [Rat.cast_div, Rat.cast_intCast, Rat.cast_ofNat]
  ring

end
end Erdos708.IntegralBound.CapShift

/-! ## Cap Shift Weighted -/

/-! Only the first two quotient lengths can contribute negatively. At longer
quotient lengths the previous bound pays the entire tail independently of
the signed table. This permits removing the logarithmic weight. -/
namespace Erdos708.IntegralBound.CapShift
open Finset

def SmallArithmetic : Prop :=
  ∀ N : Nat, 9 ≤ N → N ≤ 100000 →
    let b := (scalarPrimes (N/3)).card + 2
    b ≤ (scalarPrimes N).card → ∃ k : Nat, 1 ≤ k ∧ scalarLine N b k

def credit (N p : Nat) : ℚ :=
  if N/301 < p then (if p ≤ N/3 then max 0 (score (N/p)) else score (N/p)) else 0

def tip (N p : Nat) : ℚ :=
  credit N p - if p ≤ 3 then 1/2 else 0

def Weighted : Prop :=
  ∀ N : Nat, 100000 ≤ N →
    0 ≤ ∑ p ∈ (Ioc (N/301) N).filter Nat.Prime, (score (N/p) : ℝ) * Real.log p

theorem credit_sum (hl : Weighted) (N r : Nat) (hn : 100000 ≤ N) (lo : N/3 < r)
    (hi : r ≤ N) : 0 ≤ ∑ p ∈ (below r).toFinset, credit N p := by
  let S := (Ioc (N/301) N).filter Nat.Prime
  let L := Real.log (↑(N/3 : Nat) : ℝ)
  have pos : (1 : ℝ) < ↑(N/3 : Nat) := by exact_mod_cast (show 1 < N/3 by omega)
  have pl : 0 < L := Real.log_pos pos
  have bound : 0 ≤ (↑(∑ p ∈ (below r).toFinset, credit N p) : ℝ) * L := by
    have cut : (S.filter (fun p => p < r)) ⊆ (below r).toFinset := by
      intro p hp
      obtain ⟨mem,lt⟩ := mem_filter.mp hp
      exact List.mem_toFinset.mpr ((mem_below _ _).mpr ⟨(mem_filter.mp mem).2,lt⟩)
    have split : ∑ p ∈ S with p < r, credit N p =
        ∑ p ∈ (below r).toFinset, credit N p := by
      apply sum_subset cut
      intro p hp miss
      obtain ⟨pp,lt⟩ := (mem_below _ _).mp (List.mem_toFinset.mp hp)
      have : ¬ N/301 < p := fun gt => miss (mem_filter.mpr
        ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨gt,by omega⟩,pp⟩,lt⟩)
      simp [credit,this]
    rw [← split,sum_filter,Rat.cast_sum,sum_mul]
    apply le_trans (hl N hn)
    apply sum_le_sum
    intro p hp
    obtain ⟨mem,pp⟩ := mem_filter.mp hp
    obtain ⟨gt,le⟩ := mem_Ioc.mp mem
    have pp' := pp.pos
    have np : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast pp')

    by_cases small : p ≤ N/3
    · rw [if_pos (show p < r by omega),credit,if_pos gt,if_pos small,
        Rat.cast_max,Rat.cast_zero]
      have lp : Real.log p ≤ L := Real.log_le_log (by positivity) (by exact_mod_cast small)
      exact (mul_le_mul_of_nonneg_right (le_max_right _ _) np).trans
        (mul_le_mul_of_nonneg_left lp (le_max_left _ _))
    · have div : 1 ≤ N/p := Nat.div_pos le pp'
      have div3 : N/p < 3 := (Nat.div_lt_iff_lt_mul pp').mpr (by omega)
      have neg : (score (N/p) : ℝ) ≤ 0 := by
        rcases (by omega : N/p = 1 ∨ N/p = 2) with e|e
        · norm_num [e,score_one]
        · norm_num [e,score_two]
      by_cases pr : p < r
      · rw [if_pos pr,credit,if_pos gt,if_neg small]
        have leL : L ≤ Real.log p := Real.log_le_log (by linarith)
          (by exact_mod_cast (show N/3 ≤ p by omega))
        exact mul_le_mul_of_nonpos_left leL neg
      · rw [if_neg pr,Rat.cast_zero,zero_mul]
        exact mul_nonpos_of_nonpos_of_nonneg neg np
  exact_mod_cast nonneg_of_mul_nonneg_left bound pl

theorem tip_sum (hl : Weighted) (N r : Nat) (hn : 100000 ≤ N) (lo : N/3 < r)
    (hi : r ≤ N) : 0 ≤ 1 + ((below r).map (tip N)).sum := by
  have pos := credit_sum hl N r hn lo hi
  have low : ((below r).toFinset.filter (fun p => p ≤ 3)) ⊆ {2,3} := by
    intro p hp
    obtain ⟨hp,le⟩ := mem_filter.mp hp
    have two := ((mem_below _ _).mp (List.mem_toFinset.mp hp)).1.two_le
    simp only [mem_insert,mem_singleton]
    omega
  have bill : (∑ p ∈ (below r).toFinset, if p ≤ 3 then (1/2 : ℚ) else 0) ≤ 1 := by
    rw [← sum_filter]
    apply le_trans (sum_le_sum_of_subset_of_nonneg low (fun _ _ _ => by norm_num))
    norm_num
  rw [← List.sum_toFinset (tip N) (below_nd r)]
  simp only [tip,sum_sub_distrib]
  linarith

end Erdos708.IntegralBound.CapShift

/-! ## Entropy Weighted -/

/-! No external prime-counting estimate is needed in the infinite range. -/
namespace Erdos708.IntegralBound.CapShift
open Finset

/-- The signed score has nonnegative logarithmic mass on the full range
of primes that can affect the large-length argument. -/
theorem gain_weighted (N : Nat) (hN : 100000 ≤ N) :
    0 ≤ ∑ p ∈ (Ioc (N/301) N).filter Nat.Prime, (score (N/p) : ℝ) * Real.log p := by
  rw [score_eq_sum]
  exact div_nonneg (entropy_combination N hN (chiPrimes N)
    (fun _ hj h => chiPrimes_ge hN hj h)
    (fun _ hj h => chiPrimes_le hN hj h)) (by norm_num)

theorem weighted_proved : Weighted := gain_weighted

#print axioms gain_weighted
end Erdos708.IntegralBound.CapShift
