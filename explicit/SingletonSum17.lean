import LargeSingleton17

/-! # Summing the exceptional rows

Choose one singleton witness for each exceptional input. Different
inputs cannot use the same singleton. Only the witnesses below or at
the square root can contribute a positive amount.
-/
namespace Erdos708.IntegralBound.Explicit
open Finset Root Erdos708.Endgame17

theorem singleton_sum {n M s T : ℕ} {A : Finset ℕ} {b : ℕ → ℕ} {z : ℕ → ℝ}
    {D : ℤ} {u : ℕ → ℕ} (r : Obstruction n A M s) (a : Data n A M s T b z D u)
    (hm : 2304 ≤ M)
    (hmult : ∀ p ∈ T.primeFactors, (24/25:ℝ) * Real.sqrt M < (p:ℝ)*T.factorization p)
    (L : ℝ) (hl : 0 ≤ L)
    (hs : ∀ i ∈ A, ∀ p ∈ T.primeFactors, T.factorization p = 1 → p ≤ M.sqrt → p ∣ b i →
      share T M z (b i) - missing T.primeFactors z (b i) ≤ L) :
    (∑ i ∈ A \ nonSingleton A T b, (share T M z (b i) - missing T.primeFactors z (b i))) ≤
      ((T.primeFactors.filter (fun p => T.factorization p = 1 ∧ p ≤ M.sqrt)).card:ℝ)*L := by
  let U := A \ nonSingleton A T b
  let S := T.primeFactors.filter (fun p => T.factorization p = 1 ∧ p ≤ M.sqrt)
  have witness : ∀ i ∈ U, ∃ p ∈ T.primeFactors, p ∣ b i ∧ T.factorization p = 1 := by
    intro i hi
    obtain ⟨hi,h⟩ := mem_sdiff.mp hi
    by_contra! bad
    exact h (mem_filter.mpr ⟨hi,bad⟩)
  choose! f hf div single using witness
  let B := U.filter fun i => f i ≤ M.sqrt
  have card : B.card ≤ S.card := by
    apply card_le_card_of_injOn f
    · intro i hi
      obtain ⟨hu,low⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨hf i hu,single i hu,low⟩
    · intro i hi j hj eq
      have iu := (mem_filter.mp hi).1
      have ju := (mem_filter.mp hj).1
      exact a.singleton_unique r.toRecord (hf i iu) (single i iu) (mem_sdiff.mp iu).1
        (mem_sdiff.mp ju).1 (div i iu) (by rw [eq]; exact div j ju)
  calc
    _ ≤ ∑ i ∈ U, (if f i ≤ M.sqrt then L else 0) := by
      apply sum_le_sum
      intro i hi
      have ia := (mem_sdiff.mp hi).1
      split
      · next low => exact hs i ia (f i) (hf i hi) (single i hi) low (div i hi)
      · next big =>
        have pos := (show 0 < 2 by decide).trans_le (r.bound i ia).1
        have dv := a.alloc.divides i ia
        exact sub_nonpos.mpr (large_singleton hm hmult a.prices.unit (hf i hi)
          (single i hi) (lt_of_not_ge big) (div i hi) (Nat.pos_of_dvd_of_pos dv pos)
          ((Nat.le_of_dvd pos dv).trans (r.bound i ia).2))
    _ = (B.card:ℝ) * L := by rw [← sum_filter, sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast card) hl

/-- The sum of the prime factors of v, counted with multiplicity, is at
most v. Apply the multiplicity estimate at each prime in the support. -/
theorem rho_linear {T M v : ℕ} (hm : 2304 ≤ M)
    (hmult : ∀ p ∈ T.primeFactors, (24/25:ℝ) * Real.sqrt M < (p:ℝ)*T.factorization p)
    (hv : 0 < v) : rho T v ≤ v / ((24/25)*Real.sqrt M) := by
  let R := (24/25:ℝ)*Real.sqrt M
  have hr : 0 < R := by unfold R; linarith only [radius48 hm]
  apply (le_div_iff₀ hr).mpr
  induction v using Nat.strong_induction_on with
  | h v ih =>
    by_cases one : v = 1
    · subst v
      simp [rho,mass]
    by_cases pr : v.Prime
    · by_cases mem : v ∈ T.primeFactors
      · rw [rho_prime mem,one_div,inv_mul_eq_div]
        have pos : 0 < T.factorization v := by
          rw [Nat.pos_iff_ne_zero,← Finsupp.mem_support_iff,Nat.support_factorization]
          exact mem
        exact (div_le_iff₀ (by positivity : (0:ℝ) < T.factorization v)).mpr (hmult v mem).le
      · rw [rho,prime_mass _ _ pr,if_neg mem,zero_mul]
        exact Nat.cast_nonneg _
    have lt := (Nat.not_prime_iff_minFac_lt (by omega : 2 ≤ v)).mp pr
    have pp := Nat.minFac_prime one
    obtain ⟨b,eq⟩ := Nat.minFac_dvd v
    have hb : 2 ≤ b := by
      by_contra! hu
      interval_cases b <;> simp only [mul_zero,mul_one] at eq <;> omega
    have bl : b < v := by nlinarith [pp.two_le]
    have plus : v.minFac + b ≤ v := by nlinarith [pp.two_le]
    have split : rho T v = rho T v.minFac + rho T b := by
      conv => lhs; rw [eq]
      exact rho_mul T pp.pos (by omega)
    rw [split,add_mul]
    exact (add_le_add (ih v.minFac lt pp.pos) (ih b bl (by omega))).trans
      (by exact_mod_cast plus)

end Erdos708.IntegralBound.Explicit
