import RoughFinal

/-!
# The unrestricted theorem and its integral consequences
-/

namespace Erdos708.IntegralBound.Root
open Filter Asymptotics Real

theorem unrestricted :
    (fun n : ℕ => 2*(n:ℝ) - (g n:ℝ)) =Θ[atTop] (fun n => √(n:ℝ)) :=
  squareRootLaw

theorem uniform_deficit :
    ∃ K : ℕ, ∀ n : ℕ, 0 < n → n ≤ K * (2*n - g n)^2 :=
  squareRootLaw_iff.mp squareRootLaw

theorem uniform_saving :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ n : ℕ, 0 < n → g n + n.sqrt / C ≤ 2*n := by
  obtain ⟨K,h⟩ := uniform_deficit
  refine ⟨K+1,by omega,?_⟩
  intro n hn
  have b : n.sqrt ≤ (K+1)*(2*n-g n) := by
    apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (Nat.zero_le _)
    rw [mul_pow,sq n.sqrt]
    exact (Nat.sqrt_le n).trans ((h n hn).trans
      (Nat.mul_le_mul_right _ (show K ≤ (K+1)^2 by nlinarith)))
  have u := Nat.div_le_div_right (c := K+1) b
  rw [Nat.mul_div_cancel_left _ (by omega)] at u
  have := g_lt_two_mul_unconditional n hn
  omega

theorem eventual_saving :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ᶠ n : ℕ in atTop, g n + max 2 (n.sqrt / C) ≤ 2*n := by
  obtain ⟨C,cp,h⟩ := uniform_saving
  refine ⟨C,cp,?_⟩
  filter_upwards [eventually_ge_atTop ((2*C)*(2*C)),eventually_ge_atTop 1] with n big hn
  have low := (Nat.le_div_iff_mul_le cp).mpr (Nat.le_sqrt.mpr big)
  rw [max_eq_right low]
  exact h n hn

end Erdos708.IntegralBound.Root
