import SiftCount

namespace Erdos708.IntegralBound.Root
open Finset Filter Real
noncomputable section

theorem vol_diff (t z : ℕ) (h : t ≤ z) :
    volume t - volume z ≤ volume t * ∑ p ∈ Nat.primesLE z \ Nat.primesLE t, (1:ℝ)/p := by
  induction z,h using Nat.le_induction with
  | base => simp
  | succ z h ih =>
    by_cases p : (z+1).Prime
    · have out : z+1 ∉ Nat.primesLE t := by simp [Nat.mem_primesLE];omega
      rw [vol_step z p,Nat.primesLE_succ,if_pos p,insert_sdiff_of_notMem _ out,
        sum_insert (by simp [Nat.notMem_primesLE])]
      have a := mul_le_mul_of_nonneg_right (vol_anti h) (by positivity : 0 ≤ 1/((z+1:ℕ):ℝ))
      linarith
    · simpa [volume,Nat.primesLE_succ,p] using ih

theorem err_add (t z s N : ℕ) (h : t ≤ z) (A : ℝ)
    (step : ∀ p, t < p → p ≤ z → Nat.Prime p →
      err (p-1) (s/p) (lengthQ s N p) + volume (p-1) ≤ A * (1/(p:ℝ))) :
    err z s N ≤ err t s N + A * ∑ p ∈ Nat.primesLE z \ Nat.primesLE t, (1:ℝ)/p := by
  induction z,h using Nat.le_induction with
  | base => simp
  | succ z h ih =>
    have prev := ih (fun p l u => step p l (by omega))
    by_cases p : (z+1).Prime
    · have out : z+1 ∉ Nat.primesLE t := by simp [Nat.mem_primesLE];omega
      rw [Nat.primesLE_succ,if_pos p,insert_sdiff_of_notMem _ out,
        sum_insert (by simp [Nat.notMem_primesLE])]
      have a := step (z+1) (by omega) le_rfl p
      rw [Nat.add_sub_cancel] at a
      linarith [err_step z s N p]
    · simpa [err,sift,avoids,volume,Nat.primesLE_succ,p] using prev

theorem err_fixed (z s N : ℕ) : err z s N ≤ 3^z := by
  induction z generalizing s N with
  | zero =>
    have e : sift 0 s N = Ioc s (s+N) := by simp [sift,avoids]
    simp [err,e,volume]
  | succ z ih =>
    have a := ih s N
    rw [pow_succ]
    have b : (1:ℝ) ≤ 3^z := one_le_pow₀ (by norm_num)
    by_cases p : (z+1).Prime
    · linarith [err_step z s N p,ih (s/(z+1)) (lengthQ s N (z+1)),vol_one z]
    · have e : err (z+1) s N = err z s N := by simp [err,sift,avoids,volume,Nat.primesLE_succ,p]
      rw [e]
      linarith

theorem short_block :
    ∀ᶠ z : ℕ in atTop, ∃ t : ℕ, 2 ≤ t ∧ t < z ∧ t^10 ≤ z^9 ∧
      (∑ p ∈ Nat.primesLE z \ Nat.primesLE t, (1:ℝ)/p) ≤ 1/5 := by
  obtain ⟨B,b⟩ := eventually_atTop.mp cheb
  have tl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop (B^10),eventually_ge_atTop (2^80),
    tl.eventually (eventually_ge_atTop 400)] with z zb big high
  change 400 ≤ log (z:ℝ) at high
  have zp : 1 < z := by omega
  have zp' : (1:ℝ) < z := by exact_mod_cast zp
  let t := Nat.findGreatest (fun n => n^10 ≤ z^9) z
  have up : t^10 ≤ z^9 := Nat.findGreatest_spec (P := fun n => n^10 ≤ z^9) (m := 0) (Nat.zero_le _) (by simp)
  have lt : t < z := by
    by_contra! no
    exact (Nat.pow_lt_pow_right zp (by decide : 9 < 10)).not_ge
      ((Nat.pow_le_pow_left no 10).trans up)
  have nxt : z^9 < (t+1)^10 := by
    by_contra! neg
    have e : t+1 ≤ t := Nat.le_findGreatest (by omega) neg
    omega
  have low : B ≤ t := Nat.le_findGreatest
    ((Nat.le_self_pow (by decide : 10 ≠ 0) B).trans zb) (zb.trans (Nat.le_self_pow (by decide) z))
  have two : 2 ≤ t := Nat.le_findGreatest (by omega) (by
    apply le_trans _ (Nat.le_self_pow (by decide) z)
    omega)
  have tv : (1:ℝ) < t := by exact_mod_cast two
  have sl : 8 * log (t:ℝ) ≥ 7 * log (z:ℝ) := by
    have h : (z:ℝ)^9 ≤ (2*(t:ℝ))^10 := by
      exact_mod_cast nxt.le.trans (Nat.pow_le_pow_left (by omega : t+1 ≤ 2*t) 10)
    have a := log_le_log (by positivity) h
    rw [log_pow,log_pow,log_mul (by norm_num) (by positivity)] at a
    push_cast at a
    linarith [Real.log_two_lt_d9]
  refine ⟨t,two,lt,up,?_⟩
  apply (harmonic_aux t z two lt.le (fun n m => b n (low.trans m))).trans
  have l := log_le_log (by positivity : 0 < (z:ℝ)) (le_add_of_nonneg_right zero_le_one)
  have c : ((Nat.primesLE z).card:ℝ)/z ≤ 1/250 := by
    apply le_trans (div_le_div_of_nonneg_right (b z (low.trans lt.le)) (by positivity))
    have pos : 0 < log ((z:ℝ)+1) := by linarith
    field_simp
    linarith
  have r := log_le_log (log_pos zp') (by linarith : log (z:ℝ) ≤ 8/7 * log (t:ℝ))
  rw [log_mul (by norm_num) (log_pos tv).ne'] at r
  have a := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 8/7)
  have a' : log (8/7) ≤ 1/8 + 14/1000 := by
    have v := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 16/15)
    have w := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 15/14)
    rw [show (8/7:ℝ) = (16/15)*(15/14) by norm_num,log_mul (by norm_num) (by norm_num)]
    linarith
  linarith

end
end Erdos708.IntegralBound.Root
