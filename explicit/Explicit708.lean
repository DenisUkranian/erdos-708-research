import Conclusion17
import SmallCost17
import Ordinary17
import SingletonSum17
import SingletonLoss17
import Spacing17

/-! # The explicit coefficient on all signed intervals -/
namespace Erdos708.IntegralBound.Explicit
open Finset Root Article Real Erdos708.Endgame17

theorem shares : ShareEstimate := by
  intro n M s T A b z D u r a hm mult hl
  refine ⟨ordinary_shares r a hm mult,?_⟩
  let S := T.primeFactors.filter (fun p => T.factorization p = 1 ∧ p ≤ M.sqrt)
  have hn : (290:ℝ) ≤ n := by exact_mod_cast r.size_lb
  have gl : 0 ≤ (g n:ℝ)-1 := by linarith only [hn,padding r]
  have hlog : 0 ≤ log (√(M:ℝ)/(6*(24/25))) :=
    log_nonneg (by rw [le_div_iff₀ (by norm_num : (0:ℝ) < 6*(24/25))]; linarith [radius48 hm])
  have positive : 0 ≤ lossLimit n M := by
    have : 0 ≤ log 5 := log_nonneg (by norm_num)
    unfold lossLimit
    dsimp only
    positivity
  apply (singleton_sum r a hm mult _ positive (small_cost r a hm mult
    (fun _ hv => rho_linear hm mult hv))).trans
  change (S.card:ℝ)*lossLimit n M ≤ _
  by_cases ne : S.Nonempty
  · have yes : flag T M = true := by
      apply decide_eq_true
      obtain ⟨p,hp⟩ := ne
      exact ⟨p,mem_filter.mp hp⟩
    rw [if_pos yes]
    have odd (p : ℕ) (h : p ∈ S) : Odd p := by
      obtain ⟨hp,ep,_⟩ := mem_filter.mp h
      apply (Nat.prime_of_mem_primeFactors hp).odd_of_ne_two
      have u := mult p hp
      rw [ep,Nat.cast_one,mul_one] at u
      rintro rfl
      norm_num at u
      linarith [radius48 hm]
    have low (p : ℕ) (h : p ∈ S) : (p:ℝ) ≤ √(M:ℝ) := by
      apply Real.le_sqrt_of_sq_le
      rw [sq]
      exact_mod_cast Nat.le_sqrt.mp (mem_filter.mp h).2.2
    have sp := spacing ne odd low (fun p h =>
      (near r a hm (mem_filter.mp h).1 (mem_filter.mp h).2.1 (mem_filter.mp h).2.2).2)
    obtain ⟨p,hp⟩ := ne
    obtain ⟨pr,ep,sm⟩ := mem_filter.mp hp
    have ub : √(M:ℝ) ≤ 2*n/(24/25) := by
      have e := mult p pr
      rw [ep,Nat.cast_one,mul_one] at e
      have l : (p:ℝ) ≤ 2*n := by exact_mod_cast a.private_le r.toRecord (by decide) p pr ep
      rw [le_div_iff₀ (by norm_num : (0:ℝ) < 24/25)]
      linarith
    have hr : 95 < √(M:ℝ) := by
      apply Real.lt_sqrt_of_sq_lt
      exact_mod_cast hl yes
    have hf : (S.card:ℝ) = 1 ∨ (2:ℝ) ≤ S.card := by
      have u := card_pos.mpr (show S.Nonempty from ⟨p,hp⟩)
      exact_mod_cast (by omega : S.card = 1 ∨ 2 ≤ S.card)
    have hd : (1:ℝ) ≤ deficit n := by exact_mod_cast deficit_pos n r.pos
    have hg : (g n:ℝ) < 2*n := by exact_mod_cast g_lt_two_mul_unconditional n r.pos
    apply small_singleton_loss (m := (g n:ℝ)-1) hn (by linarith [padding r]) hd hr ub
      (near r a hm pr ep sm).1 _ hf (by linarith)
    rwa [show (g n:ℝ)-1-1 = (g n:ℝ)-2 by ring]
  · rw [not_nonempty_iff_eq_empty.mp ne,card_empty,Nat.cast_zero,zero_mul]
    split <;> positivity

/-- Uniform square-root saving in the exact integer form. -/
theorem all_n (n : ℕ) (hn : 0 < n) :
    signedG n + ⌈√(n:ℝ)/17⌉₊ ≤ 2*n :=
  uniform_of_shares shares n hn

theorem all_real (n : ℕ) (hn : 0 < n) :
    √(n:ℝ)/17 ≤ 2*(n:ℝ) - (signedG n:ℝ) :=
  saving_of_shares shares n hn

theorem integral (n : ℕ) (hn : 0 < n) :
    n ≤ (17 * (2*n - signedG n))^2 := by
  have u := (integer_iff n hn).mp (all_n n hn)
  rw [signedG_eq n hn]
  exact u

theorem all_intervals (A : Finset ℕ) (s : ℤ) (hn : 0 < A.card) (ha : ∀ a ∈ A, 2 ≤ a) :
    ∃ B ⊆ Ioc s (s + (A.sup id : ℕ)), B.card + ⌈√(A.card:ℝ)/17⌉₊ ≤ 2*A.card ∧
      (↑(∏ a ∈ A, a) : ℤ) ∣ ∏ b ∈ B, b := by
  obtain ⟨B,sub,h,d⟩ := (signed_least A.card hn).1 A rfl ha s
  have ub := all_n A.card hn
  rw [signedG_eq A.card hn] at ub
  exact ⟨B,sub,by omega,d⟩

theorem starting_at_290 (n : ℕ) (h : 290 ≤ n) : signedG n + 2 ≤ 2*n := by
  have p : 0 < n := by omega
  have t := integral n p
  by_contra! neg
  have u : 2*n - signedG n ≤ 1 := by omega
  have := Nat.pow_le_pow_left (Nat.mul_le_mul_left 17 u) 2
  omega

end Erdos708.IntegralBound.Explicit
