import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

namespace Erdos708.IntegralBound.Root
open Finset Filter Real
noncomputable section

private theorem step_log (x : ℝ) (hx : 1 < x) :
    1 / ((x+1)*log (x+1)) ≤ log (log (x+1)) - log (log x) := by
  have xp : 0 < x := by linarith
  have a := Real.log_pos hx
  have b := Real.log_pos (by linarith : 1 < x+1)
  have l := log_le_sub_one_of_pos (div_pos xp (by linarith : 0 < x+1))
  rw [log_div xp.ne' (by linarith)] at l
  have m := log_le_sub_one_of_pos (div_pos a b)
  rw [log_div a.ne' b.ne'] at m
  have u : 1/(x+1) ≤ log (x+1) - log x := by
    have eq : 1/(x+1) = 1-x/(x+1) := by field_simp;ring
    linarith
  rw [← div_div]
  apply le_trans (div_le_div_of_nonneg_right u b.le)
  rw [sub_div,div_self b.ne']
  linarith

private theorem cheb :
    ∀ᶠ k : ℕ in atTop, ((Nat.primesLE k).card:ℝ) ≤ 1.41 * k / log ((k:ℝ)+1) := by
  have a : 0 < 1.4 - log 4 := by
    rw [show (4:ℝ) = 2*2 by norm_num,log_mul (by norm_num) (by norm_num)]
    linarith [Real.log_two_lt_d9]
  have b := Chebyshev.eventually_primeCounting_le a
  have t : Tendsto (fun k : ℕ => (k:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (f := fun k : ℕ => (k:ℝ)) (fun k => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  filter_upwards [t.eventually b,eventually_ge_atTop 140] with k hk big
  simp only [add_sub_cancel,← Nat.cast_add_one,Nat.floor_natCast] at hk
  rw [Nat.primesLE_card_eq_primeCounting]
  have kl : (140:ℝ) ≤ k := by exact_mod_cast big
  apply le_trans (Nat.cast_le (α := ℝ) |>.mpr (Nat.monotone_primeCounting (Nat.le_succ k)))
  push_cast at hk
  apply hk.trans
  apply div_le_div_of_nonneg_right _ (Real.log_nonneg (by linarith))
  nlinarith

private theorem harmonic_aux (t m : ℕ) (ht : 1 < t) (hm : t ≤ m)
    (h : ∀ k ≥ t, ((Nat.primesLE k).card:ℝ) ≤ 1.41 * k / log ((k:ℝ)+1)) :
    (∑ p ∈ Nat.primesLE m \ Nat.primesLE t, (1:ℝ)/p) ≤
      ((Nat.primesLE m).card:ℝ)/m + 1.41*(log (log m) - log (log t)) := by
  induction m,hm using Nat.le_induction with
  | base => simp; positivity
  | succ k hk ih =>
    have kp : (1:ℝ) < k := by exact_mod_cast ht.trans_le hk
    have lk := log_pos (by linarith : 1 < (k:ℝ)+1)
    have a : ((Nat.primesLE k).card:ℝ)/k - ((Nat.primesLE k).card:ℝ)/((k:ℝ)+1)
        ≤ 1.41 * (log (log ((k:ℝ)+1)) - log (log k)) := by
      apply le_trans _ (mul_le_mul_of_nonneg_left (step_log _ kp) (by norm_num))
      have c := (le_div_iff₀ lk).mp (h k hk)
      have kpos : 0 < (k:ℝ) := by linarith
      field_simp
      nlinarith
    rw [Nat.primesLE_succ]
    split
    · have out : k+1 ∉ Nat.primesLE t := by simp [Nat.mem_primesLE];omega
      rw [card_insert_of_notMem (Nat.notMem_primesLE k),insert_sdiff_of_notMem _ out,
        sum_insert (by simp [Nat.notMem_primesLE])]
      push_cast
      rw [add_div]
      linarith
    · push_cast
      linarith

theorem harmonic_tail :
    ∀ᶠ t : ℕ in atTop, (∑ p ∈ Nat.primesLE (t*t) \ Nat.primesLE t, (1:ℝ)/p) ≤ 99/100 := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp cheb
  have tl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop N,eventually_ge_atTop 2,tl.eventually (eventually_ge_atTop 200)] with t hn ht l
  change 200 ≤ log (t:ℝ) at l
  have tt := Nat.le_mul_of_pos_left t (by omega : 0 < t)
  apply (harmonic_aux t (t*t) (by omega) tt (fun k hk => hN _ (hn.trans hk))).trans
  have h := hN (t*t) (hn.trans tt)
  have tp : 0 < (t:ℝ) := by positivity
  have lp := Real.log_le_log (by positivity : (0:ℝ) < ↑(t*t:ℕ)) (le_add_of_nonneg_right zero_le_one)
  push_cast at lp h ⊢
  rw [log_mul tp.ne' tp.ne'] at lp ⊢
  have sm : ((Nat.primesLE (t*t)).card:ℝ) / ((t:ℝ)*t) ≤ 1/100 := by
    apply le_trans (div_le_div_of_nonneg_right h (by positivity))
    have pos : 0 < log ((t:ℝ)*t+1) := by linarith
    field_simp
    rw [sq,div_le_iff₀ pos]; linarith
  rw [← two_mul, log_mul (by norm_num) (by linarith : log (t:ℝ) ≠ 0)]
  linarith [Real.log_two_lt_d9]

end
end Erdos708.IntegralBound.Root
