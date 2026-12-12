import SiftBase
namespace Erdos708.IntegralBound.Root
open Finset Filter Real
noncomputable section
open scoped Classical

theorem cap_ratio (A c r : ℝ) (k j : ℕ) (a : 1 ≤ A) (cp : 0 ≤ c)
    (h : 1 ≤ c*r^10) (b : r*k ≤ j) (rp : 0 ≤ r) (kp : 1 ≤ k) (jp : 1 ≤ j) :
    A/(j:ℝ)^10 ≤ c*(A/(k:ℝ)^10) := by
  have l := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) b 10) cp
  rw [mul_pow] at l
  have u := mul_le_mul_of_nonneg_right h (pow_nonneg (Nat.cast_nonneg (α := ℝ) k) 10)
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  have v : (k:ℝ)^10 ≤ c*(j:ℝ)^10 := by linarith
  linarith [mul_le_mul_of_nonneg_left v (by linarith : 0 ≤ A)]

def Valid (A : ℝ) (z : ℕ) := ∀ k s N : ℕ, 1 ≤ k → z^k ≤ N → err z s N ≤ errorCap A k z N

theorem step_aux (A : ℝ) (k z t s N p : ℕ) (a : 1 ≤ A) (hk : 200 ≤ k)
    (growth : 10 * (k:ℝ)^10 ≤ (2:ℝ)^k) (n : z^k ≤ N)
    (ht : 2 ≤ t) (tp : t < p) (pz : p ≤ z) (ih : Valid A (p-1)) :
    err (p-1) (s/p) (lengthQ s N p) + volume (p-1) ≤ 2*errorCap A k t N * (1/(p:ℝ)) := by
  have hp : 0 < p := by omega
  have e : k-1+1=k := by omega
  have f : z^(k-1) ≤ N/p := by
    apply (Nat.le_div_iff_mul_le hp).mpr
    exact (Nat.mul_le_mul_left _ pz).trans (by rw [← pow_succ,e]; exact n)
  have g := ih (k-1) (s/p) _ (by omega)
    ((Nat.pow_le_pow_left (show p-1 ≤ z by omega) _).trans (f.trans (lengthQ_bounds s N p hp).1))
  let x := (N:ℝ)/p
  let y := A/(k:ℝ)^10
  have b : (2:ℝ)^k ≤ (z:ℝ)^(k-1)*2 := by
    calc
      _ = (2:ℝ)^(k-1)*2 := by rw [← pow_succ,e]
      _ ≤ _ := by gcongr; exact_mod_cast (show 2 ≤ z by omega)
  have u : (z:ℝ)^(k-1) ≤ x := by
    apply (le_div_iff₀ (by positivity)).mpr
    exact_mod_cast (Nat.le_div_iff_mul_le hp).mp f
  have w : 5*(k:ℝ)^10 ≤ x := by linarith
  have xx : 5 ≤ x := by linarith [one_le_pow₀ (show (1:ℝ) ≤ k by exact_mod_cast (show 1 ≤ k by omega)) (n := 10)]
  have yy : 5 ≤ y*x := by
    unfold y
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    nlinarith
  have r : A/((k-1:ℕ):ℝ)^10 ≤ 6/5*y := by
    apply cap_ratio A _ (99/100) k _ a (by norm_num) (by norm_num) _ (by norm_num) (by omega) (by omega)
    rw [Nat.cast_sub (by omega : 1 ≤ k),Nat.cast_one]
    linarith [(show (200:ℝ) ≤ k by exact_mod_cast hk)]
  have l : (lengthQ s N p:ℝ) ≤ 6/5*x := by
    have v := (abs_le.mp (lengthQ_real s N p hp)).2
    change _ - x ≤ _ at v
    linarith
  have o := mul_le_mul r l (Nat.cast_nonneg _) (by unfold y; positivity)
  have q : A/((k-1:ℕ):ℝ)^10 * lengthQ s N p + 1 ≤ 2*y*x := by linarith
  unfold errorCap at *
  refine (add_le_add g (le_refl _)).trans ?_
  rw [← add_one_mul]
  calc
    _ ≤ 2*y*x*volume t := mul_le_mul q (vol_anti (by omega)) (vol_pos _).le (by linarith)
    _ = _ := by unfold y x; ring

end
end Erdos708.IntegralBound.Root
