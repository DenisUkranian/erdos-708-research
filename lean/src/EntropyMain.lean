import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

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
