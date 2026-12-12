import SiftStep
namespace Erdos708.IntegralBound.Root
open Finset Filter Real
noncomputable section
open scoped Classical

theorem large_k (A : ℝ) (k z t s N : ℕ) (a : 1 ≤ A) (hk : 200 ≤ k)
    (growth : 10 * (k:ℝ)^10 ≤ (2:ℝ)^k) (n : z^k ≤ N)
    (ht : 2 ≤ t) (tz : t < z) (b : t^10 ≤ z^9)
    (sum : (∑ p ∈ Nat.primesLE z \ Nat.primesLE t, (1:ℝ)/p) ≤ 1/5)
    (ih : ∀ u < z, 2 ≤ u → Valid A u) : err z s N ≤ errorCap A k z N := by
  let j := k+k/10+1
  have jj : 11*k ≤ 10*j := by unfold j; omega
  have h : t^j ≤ z^k := by
    apply le_of_pow_le_pow_left₀ (by omega : 10 ≠ 0) (Nat.zero_le _)
    rw [← pow_mul,mul_comm, pow_mul]
    refine (Nat.pow_le_pow_left b _).trans ?_
    rw [← pow_mul,← pow_mul]
    exact Nat.pow_le_pow_right (by omega) (by unfold j; omega)
  have l := ih t tz ht j s N (by omega) (h.trans n)
  have v := vol_pos t
  have r : A/(j:ℝ)^10 ≤ 2/5*(A/(k:ℝ)^10) := by
    apply cap_ratio A _ (11/10) k _ a (by norm_num) (by norm_num) _ (by norm_num) (by omega) (by omega)
    linarith [(show (11:ℝ)*k ≤ 10*j by exact_mod_cast jj)]
  have q := err_add t z s N tz.le (2*errorCap A k t N) (fun p tp pz _ =>
    step_aux A k z t s N p a hk growth n ht tp pz (ih _ (by omega) (by omega)))
  have u := (vol_diff t z tz.le).trans (mul_le_mul_of_nonneg_left sum v.le)
  have f := mul_le_mul_of_nonneg_left u (show 0 ≤ A/(k:ℝ)^10*N by positivity)
  have o := mul_le_mul_of_nonneg_left sum (show 0 ≤ 2*errorCap A k t N by unfold errorCap; positivity)
  have i := mul_le_mul_of_nonneg_right r (show 0 ≤ (N:ℝ)*volume t by positivity)
  unfold errorCap at *
  linarith

theorem uniform_error : ∃ A : ℝ, 1 ≤ A ∧ ∀ z : ℕ, 2 ≤ z → Valid A z := by
  obtain ⟨K,hK,g⟩ := growth_constants
  obtain ⟨Z,hZ⟩ := eventually_atTop.mp (vol_sqrt.and short_block)
  let A := max (400*(K:ℝ)^10) ((K:ℝ)^10*3^Z/volume Z)
  have ak : 400*(K:ℝ)^10 ≤ A := le_max_left _ _
  have a : 1 ≤ A := by
    have l : (1:ℝ) ≤ K := by exact_mod_cast (show 1 ≤ K by omega)
    linarith [one_le_pow₀ l (n := 10)]
  refine ⟨A,a,?_⟩
  intro z
  induction z using Nat.strongRecOn with
  | ind z ih =>
    intro hz k s N kp n
    by_cases big : Z ≤ z
    · obtain ⟨⟨two,lt,vol⟩,t,ht,tz,b,sum⟩ := hZ z big
      by_cases h : K ≤ k
      · exact large_k A k z t s N a (by omega) (g k h) n ht tz b sum ih
      have e : z.sqrt^(2*k) ≤ N := by
        rw [pow_mul,sq]
        exact (Nat.pow_le_pow_left (Nat.sqrt_le z) _).trans n
      exact small_k A k z s N kp (le_trans (by gcongr; omega) ak) vol
        (ih _ lt two _ _ _ (by omega) e)
    have l : (k:ℝ)^10 ≤ (K:ℝ)^10 * N := by
      by_cases h : K ≤ k
      · have w : (2:ℝ)^k ≤ N := by exact_mod_cast (Nat.pow_le_pow_left hz k).trans n
        have r := one_le_pow₀ (show (1:ℝ) ≤ K by exact_mod_cast (show 1 ≤ K by omega)) (n := 10)
        linarith [g k h,mul_le_mul_of_nonneg_right r (Nat.cast_nonneg (α := ℝ) N)]
      have p : 1 ≤ N := (Nat.one_le_pow k z (by omega)).trans n
      exact le_trans (by gcongr; omega : (k:ℝ)^10 ≤ (K:ℝ)^10)
        (le_mul_of_one_le_right (by positivity) (by exact_mod_cast p))
    have u := (div_le_iff₀ (vol_pos Z)).mp (show (K:ℝ)^10*3^Z/volume Z ≤ A from le_max_right _ _)
    have v := u.trans (mul_le_mul_of_nonneg_left (vol_anti (by omega : z ≤ Z)) (by linarith))
    refine (err_fixed z s N).trans (le_trans (show (3:ℝ)^z ≤ 3^Z by gcongr; norm_num; omega) ?_)
    unfold errorCap
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_right l (by positivity : (0:ℝ) ≤ 3^Z),
      mul_le_mul_of_nonneg_right v (Nat.cast_nonneg (α := ℝ) N)]

end
end Erdos708.IntegralBound.Root
