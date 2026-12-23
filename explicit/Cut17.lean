import Bridge17
import Chi17

/-! # Passing from the score integral to small-divisor bounds
The same count of multiples handles the prime-indexed fees and the
cutoff for divisors up to the square root of the maximum.
-/

namespace Erdos708.Endgame17
open Finset Finite17 Records17 Erdos708.IntegralBound

theorem multiples_threshold {M d k : ℕ} {P : Finset ℕ} {z : ℕ → ℝ}
    (s : ℕ) (nn : ∀ p ∈ P, 0 ≤ z p) (hd : 0 < d) (hk : k*d ≤ M)
    {t : ℝ} (ht : t ≤ score P z d) :
    k ≤ N P z s M t := by
  let x := fun j => s/d*d + (j+1)*d
  apply le_card_of_inj_on_range x
  · intro j hj
    have hs : s < x j := by
      have h := (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self (s/d))
      rw [Nat.succ_mul] at h
      dsimp [x]
      rw [Nat.add_mul,one_mul]
      omega
    have he : x j ≤ s+M :=
      Nat.add_le_add (Nat.div_mul_le_self s d) ((Nat.mul_le_mul_right d hj).trans hk)
    have hv : d ∣ x j := Nat.dvd_add (dvd_mul_left _ _) (dvd_mul_left _ _)
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hs,he⟩,
      ht.trans (score_mono P z nn d (x j) hv (by omega))⟩
  · intro a _ b _ hab
    have h : (a+1)*d = (b+1)*d := Nat.add_left_cancel hab
    exact Nat.succ.inj (Nat.eq_of_mul_eq_mul_right hd h)

theorem cut_range (δ : ℕ) (b : Bool) :
    0 < cut δ b ∧ cut δ b < 1/3 := by
  unfold cut
  split
  · exact eta_pos (row_mem b)
  norm_num

theorem allowance_pos {δ : ℕ} (hδ : 1 ≤ δ) (b : Bool) : 0 < allowance δ b := by
  unfold allowance
  split
  · next h =>
    rw [budget_eq hδ h b]
    split <;> positivity
  positivity

theorem cut_covers {δ n M : ℕ} (hδ : 1 ≤ δ) (b : Bool)
    (hn : 289*δ*δ < n) (hM : 2*n - δ ≤ M) (hwide : δ = 1 → 2400 < M)
    {j : ℕ} (hj : M.sqrt ≤ j) :
    allowance δ b ≤ cut δ b * χ j := by
  by_cases h : δ ≤ 5
  · simp only [allowance,cut,if_pos h]
    exact eta_works (row_mem b)
      ((radius_le hδ h b hn hM hwide (Nat.lt_succ_sqrt M)).trans hj)
  have hd : 6 ≤ δ := by omega
  have hsq : 24*δ ≤ M.sqrt := by
    rw [Nat.le_sqrt]
    have hm : 2*n ≤ M + δ := by omega
    nlinarith
  have hq := χ_quarter (j := j) (by omega)
  have hj' : 24*(δ:ℝ) ≤ j := by exact_mod_cast hsq.trans hj
  have hd' : (6:ℝ) ≤ δ := by exact_mod_cast hd
  simp only [allowance,cut,if_neg h]
  linarith

/-- The input `h` is the one-threshold consequence of `Layers.rounding`. -/
theorem small_cap {δ n s M : ℕ} {P : Finset ℕ} {z : ℕ → ℝ}
    (hδ : 1 ≤ δ) (b : Bool) (hn : 289*δ*δ < n) (hM : 2*n - δ ≤ M)
    (hwide : δ = 1 → 2400 < M) (nn : ∀ p ∈ P, 0 ≤ z p)
    (h : ∀ u c : ℝ, u ≤ 1 → 0 ≤ c → (∀ j ≥ N P z s M u, c ≤ χ j) → u*c ≤ allowance δ b) :
    ∀ d, 0 < d → d < M.sqrt+1 → hotCapped P z d ≤ 1 + cut δ b := by
  intro d hd hR
  have h1 : score P z d ≤ 1 := min_le_left _ _
  have h2 : M.sqrt ≤ N P z s M (score P z d) :=
    multiples_threshold s nn hd ((Nat.mul_le_mul_left M.sqrt (show d ≤ M.sqrt by omega)).trans
      (Nat.sqrt_le M)) le_rfl
  obtain ⟨hp,hs⟩ := cut_range δ b
  have ha := allowance_pos hδ b
  have he : score P z d * (allowance δ b / cut δ b) ≤ allowance δ b := by
    apply h _ _ h1 (by positivity)
    intro j hj
    rw [div_le_iff₀ hp, mul_comm]
    exact cut_covers hδ b hn hM hwide (h2.trans hj)
  rw [← mul_div_assoc,div_le_iff₀ hp,mul_comm (allowance δ b)] at he
  have hl := le_of_mul_le_mul_right he ha
  unfold score Root.layer at hl
  rcases min_le_iff.mp hl with h|h
  · linarith
  linarith [(max_le_iff.mp h).1]

end Erdos708.Endgame17
