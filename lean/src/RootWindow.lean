import RootAllowance

namespace Erdos708.IntegralBound.Root
open Finset Filter Real
noncomputable section

variable {C n M s T : ℕ} {A : Finset ℕ} {b : ℕ → ℕ} {z : ℕ → ℝ} {D : ℤ} {u : ℕ → ℕ}

def window (n R d : ℕ) :=
  (Nat.primesLE R).filter fun (p : ℕ) => (R:ℝ) - (p:ℝ) ≤ 20 * (d:ℝ) * log (2*n)

theorem Data.in_window (a : Data n A M s T b z D u) (r : Record C n A M s)
    (hc : 600 ≤ C) (p : ℕ) (hp : p ∈ fringe T M) :
    M.sqrt ≤ 4*n ∧ p ∈ window n M.sqrt (deficit n) := by
  obtain ⟨m,ep,le⟩ := mem_filter.mp hp
  have pr := (Nat.mem_primeFactors.mp m).1
  have mp := (r.bound M r.top).1
  have v := a.demand.window r hc p m
  rw [ep,mul_one] at v
  obtain ⟨gn,h⟩ := r.margin hc
  have np := r.pos
  have mn : 1 ≤ M^(deficit n+1) := Nat.one_le_pow _ _ (by omega)
  have f := (Nat.pow_le_pow_right mn (show 1 ≤ 19 by decide)).trans h
  rw [pow_one] at f
  have gg := v.trans_le (Nat.mul_le_mul_left _ f)
  rw [← mul_pow] at gg
  have ps := Nat.le_sqrt.mpr le
  have fit : M.sqrt ≤ 4*n := by
    have low : M < p^2*2 := lt_of_not_ge (fun no => gg.not_ge (Nat.pow_le_pow_left no _))
    have up := a.private_le r (by omega) p m ep
    have sqt := Nat.sqrt_le M
    nlinarith
  refine ⟨fit,mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨ps,pr⟩,?_⟩⟩
  have rp : (0:ℝ) < M.sqrt := by exact_mod_cast pr.pos.trans_le ps
  have pp : (0:ℝ) < p := by exact_mod_cast pr.pos
  have pm : (0:ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have step := Real.log_le_sub_one_of_pos (div_pos pp rp)
  rw [log_div pp.ne' rp.ne'] at step
  have l := (le_div_iff₀ rp).mp (show log (p:ℝ)-log (M.sqrt:ℝ)+1 ≤ (p:ℝ)/M.sqrt by linarith)
  have vs : (M:ℝ)^(g n-1) < ((p:ℝ)^2)^(g n-1) * (M:ℝ)^(deficit n+1) := by exact_mod_cast v
  have vl := Real.log_lt_log (by positivity) vs
  rw [log_mul (by positivity) (by positivity),log_pow,log_pow,log_pow,log_pow] at vl
  have top := log_le_log pm (show (M:ℝ) ≤ (2*(n:ℝ))^5 by exact_mod_cast (r.narrow (by omega)).le)
  rw [log_pow] at top
  have bot := log_le_log (mul_pos rp rp) (show (M.sqrt:ℝ)*M.sqrt ≤ M by exact_mod_cast Nat.sqrt_le M)
  rw [log_mul rp.ne' rp.ne'] at bot
  have diff := sub_nonneg.mpr (log_le_log pp (by exact_mod_cast ps : (p:ℝ) ≤ M.sqrt))
  have dp := deficit_pos n np
  have hh : ((deficit n+1:ℕ):ℝ) ≤ 2*(deficit n:ℝ) := by exact_mod_cast (by omega : deficit n+1 ≤ 2*deficit n)
  have posn : 0 < (n:ℝ) := by exact_mod_cast np
  have high := mul_le_mul_of_nonneg_left bot (Nat.cast_nonneg (α := ℝ) (g n-1))
  have mid := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr gn) diff
  have maxLog := mul_le_mul hh top (log_nonneg (by exact_mod_cast (by omega : 1 ≤ M))) (by positivity)
  have upper := mul_le_mul_of_nonneg_right
    (show (M.sqrt:ℝ) ≤ 4*(n:ℝ) by exact_mod_cast fit) diff
  norm_num only [Nat.cast_ofNat] at vl maxLog
  linarith

end
end Erdos708.IntegralBound.Root
