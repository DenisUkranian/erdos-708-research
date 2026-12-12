import BandCount

/-! Unconditional quantitative lower bound and the exact remaining direction
of the square-root asymptotic. All asymptotic statements use the same g
as StrictResult, with no external asymptotic theorem in the imports. -/
namespace Erdos708.IntegralBound
open Filter Asymptotics Real

theorem cast_deficit (n : ℕ) (hn : 0 < n) :
    (deficit n : ℝ) = 2*(n:ℝ) - (g n:ℝ) := by
  unfold deficit
  rw [Nat.cast_sub (g_lt_two_mul_unconditional n hn).le]
  push_cast
  rfl

theorem deficit_sqrt (n : ℕ) (hn : 0 < n) :
    (deficit n:ℝ) + 1/2 < √(6*(n:ℝ)) := by
  have sq : deficit n * (deficit n + 1) + 1 ≤ 6*n := deficit_product n hn
  have q : (deficit n:ℝ)*((deficit n:ℝ)+1) + 1 ≤ 6*(n:ℝ) := by exact_mod_cast sq
  apply (Real.lt_sqrt (by positivity)).mpr
  nlinarith

theorem g_sqrt_lower (n : ℕ) (hn : 0 < n) :
    2*(n:ℝ) - √(6*(n:ℝ)) + 1/2 < (g n:ℝ) := by
  linarith [cast_deficit n hn, deficit_sqrt n hn]

theorem error_bound (n : ℕ) (hn : 0 < n) :
    ‖2*(n:ℝ) - (g n:ℝ)‖ < √6 * √(n:ℝ) := by
  rw [← cast_deficit n hn, Real.norm_of_nonneg (by positivity), ← sqrt_mul (by norm_num)]
  linarith [deficit_sqrt n hn]

theorem error_bigO :
    (fun n : ℕ => 2*(n:ℝ) - (g n:ℝ)) =O[atTop] (fun n => √(n:ℝ)) := by
  apply IsBigO.of_bound √6
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [Real.norm_of_nonneg (sqrt_nonneg _)]
  exact (error_bound n hn).le

theorem ratio_error {ε : ℝ} (he : 0 < ε) (n : ℕ) (hn : 6 ≤ ε^2 * (n:ℝ)) :
    0 < 2 - (g n:ℝ) / n ∧ 2 - (g n:ℝ) / n < ε := by
  have np : 0 < (n:ℝ) := by
    by_contra! ha
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg ε) ha]
  have nn : 0 < n := by exact_mod_cast np
  have sq : √(6*(n:ℝ)) ≤ ε*n := by
    apply (Real.sqrt_le_iff).mpr
    exact ⟨by positivity,by nlinarith [mul_le_mul_of_nonneg_right hn np.le]⟩
  have lt : (g n:ℝ) < 2*(n:ℝ) := by exact_mod_cast g_lt_two_mul_unconditional n nn
  constructor
  · exact sub_pos.mpr ((div_lt_iff₀ np).mpr lt)
  · apply sub_lt_comm.mp
    exact (lt_div_iff₀ np).mpr (by nlinarith [g_sqrt_lower n nn])

theorem tendsto_ratio : Tendsto (fun n : ℕ => (g n:ℝ) / n) atTop (nhds 2) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  obtain ⟨k,hk⟩ := exists_nat_gt (6 / ε^2)
  filter_upwards [eventually_ge_atTop k] with n hn
  have hl : 6 ≤ ε^2 * (n:ℝ) := by
    rw [mul_comm]
    exact (div_le_iff₀ (by positivity : 0 < ε^2)).mp (hk.le.trans (by exact_mod_cast hn))
  have ⟨a,b⟩ := ratio_error he n hl
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- The strong assertion has two directions. Only error_bigO has been
established unconditionally for unrestricted sources in this file. -/
def SquareRootLaw : Prop :=
  (fun n : ℕ => 2*(n:ℝ) - (g n:ℝ)) =Θ[atTop] (fun n => √(n:ℝ))

/-- The exact integer content of the missing estimate. Small n can be
included by increasing K, because the deficit is always positive. -/
theorem squareRootLaw_iff :
    SquareRootLaw ↔ ∃ K : ℕ, ∀ n : ℕ, 0 < n → n ≤ K * (deficit n)^2 := by
  constructor
  · intro h
    obtain ⟨c,hc,ev⟩ := isBigO_iff'.mp h.2
    obtain ⟨N,hN⟩ := eventually_atTop.mp ev
    obtain ⟨k,hk⟩ := exists_nat_gt (c^2)
    refine ⟨max N k, fun n hn => ?_⟩
    by_cases big : N ≤ n
    · have a := hN n big
      rw [Real.norm_of_nonneg (sqrt_nonneg _), ← cast_deficit n hn,
        Real.norm_of_nonneg (by positivity)] at a
      have hi : (n:ℝ) ≤ (k:ℝ)*(deficit n:ℝ)^2 := calc
        _ = (√(n:ℝ))^2 := (Real.sq_sqrt (by positivity)).symm
        _ ≤ (c*(deficit n:ℝ))^2 := by gcongr
        _ ≤ _ := by rw [mul_pow]; gcongr
      exact (show n ≤ k*(deficit n)^2 by exact_mod_cast hi).trans
        (Nat.mul_le_mul_right _ (le_max_right _ _))
    · exact le_trans ((le_of_not_ge big).trans (le_max_left _ _))
        (Nat.le_mul_of_pos_right _ (pow_pos (deficit_pos _ hn) _))
  · rintro ⟨K,hK⟩
    refine ⟨error_bigO,IsBigO.of_bound √(K:ℝ) ?_⟩
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [Real.norm_of_nonneg (sqrt_nonneg _), ← cast_deficit n hn,
      Real.norm_of_nonneg (by positivity)]
    have h : (n:ℝ) ≤ (K:ℝ)*(deficit n:ℝ)^2 := by exact_mod_cast hK n hn
    exact (Real.sqrt_le_iff).mpr ⟨by positivity,by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      exact h⟩

def requestedSaving (n : ℕ) := max 2 (n.sqrt / 20000000)

theorem requestedSaving_eq (n : ℕ) :
    requestedSaving n = max 2 ⌊√(n:ℝ) / 20000000⌋₊ := by
  have eq : ⌊√(n:ℝ)⌋₊ = n.sqrt := by
    have le (k : ℕ) : k ≤ ⌊√(n:ℝ)⌋₊ ↔ k ≤ n.sqrt := by
      rw [Nat.le_floor_iff (by positivity), Nat.le_sqrt,
        Real.le_sqrt (by positivity) (by positivity), pow_two]
      norm_cast
    exact le_antisymm ((le _).mp le_rfl) ((le _).mpr le_rfl)
  rw [Nat.floor_div_ofNat,eq]
  rfl

def RequestedBound : Prop := ∀ᶠ n : ℕ in atTop, g n + requestedSaving n ≤ 2*n

theorem squareRootLaw_of_requested (h : RequestedBound) : SquareRootLaw := by
  apply squareRootLaw_iff.mpr
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  refine ⟨max N (40000000^2), fun n hn => ?_⟩
  have dp := deficit_pos n hn
  by_cases big : N ≤ n
  · have h1 := hN n big
    unfold requestedSaving at h1
    have up : n.sqrt + 1 ≤ 40000000 * deficit n := by
      unfold deficit at dp ⊢
      omega
    calc
      n ≤ (n.sqrt+1)^2 := by rw [pow_two]; exact (Nat.lt_succ_sqrt n).le
      _ ≤ (40000000 * deficit n)^2 := Nat.pow_le_pow_left up 2
      _ ≤ _ := by rw [mul_pow]; exact Nat.mul_le_mul_right _ (le_max_right _ _)
  · exact le_trans ((le_of_not_ge big).trans (le_max_left _ _))
      (Nat.le_mul_of_pos_right _ (pow_pos dp _))

#print axioms g_sqrt_lower
#print axioms tendsto_ratio
#print axioms squareRootLaw_iff
#print axioms squareRootLaw_of_requested
end Erdos708.IntegralBound
