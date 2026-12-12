import EntropyMain
import CapShiftGain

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
