import Endgame17
import Proposition17

/-!
# From the weighted inequalities to a contradiction

The inputs concern the score distribution, remainder budget, partner
count and the number of retained rows. The proof constructs a finite set
of actual records before applying the finite and large-deficit endgames.
-/

namespace Erdos708.Endgame17
open Finset Finite17 Records17 Erdos708.IntegralBound

noncomputable def cut (δ : ℕ) (b : Bool) : ℝ :=
  if δ ≤ 5 then eta (row δ b) else 201/1000

theorem allowance_le {δ : ℕ} (hδ : 1 ≤ δ) (b : Bool) :
    allowance δ b ≤ 28/25*(δ:ℝ)+1/2 := by
  unfold allowance
  split
  · next h =>
    rw [budget_eq hδ h b]
    split
    · next hc => rw [hc.1]; norm_num
    · exact le_rfl
  · exact le_rfl

theorem factor_ge (δ : ℕ) (b : Bool) : (80:ℝ) ≤ factor δ b := by
  unfold factor
  split
  · exact_mod_cast (table_facts (row_mem (δ := δ) b)).2.2.2.2.2.2.2.2.1
  · next h =>
    have hd : (6:ℝ) ≤ δ := by exact_mod_cast (show 6 ≤ δ by omega)
    linarith

theorem factor_estimate {δ : ℕ} (b : Bool) {F : ℝ} (hF : F ≤ 3*allowance δ b+7/2) :
    4 + 8/5*(2*F/(7/8-2*cut δ b)+4/5*allowance δ b) ≤ factor δ b := by
  by_cases h : δ ≤ 5
  · simp only [cut,allowance,factor,if_pos h] at hF ⊢
    exact coefficient_bound (row_mem b) hF
  · simp only [cut,allowance,factor,if_neg h] at hF ⊢
    have hd : (6:ℝ) ≤ δ := by exact_mod_cast (show 6 ≤ δ by omega)
    norm_num
    linarith only [hd,hF]

theorem fullJ_nonneg (P : Finset ℕ) (M : ℕ) (z : ℕ → ℝ) :
    0 ≤ fullJ P M z :=
  sum_nonneg fun _ _ => le_max_right _ _

theorem shortfall_nonneg (A P : Finset ℕ) (z : ℕ → ℝ) (d : ℕ → ℕ) :
    0 ≤ Records17.shortfall A P z d :=
  div_nonneg (sum_nonneg fun _ _ => le_max_right _ _) (by norm_num)

private theorem combine_costs {δ : ℕ} {b : Bool} {X Y J T F a u : ℝ}
    (hx : 0 ≤ X) (hy : 0 ≤ Y) (hj : 0 ≤ J)
    (hc : X + Y + J + T ≤ allowance δ b) (hF : F ≤ 3*allowance δ b+7/2)
    (ha : a ≤ u + 18 + 80*Y + 40*X +
      (4 + 8/5*(2*F/(7/8-2*cut δ b)+4/5*allowance δ b))*J) :
    a ≤ 18 + u + factor δ b * (allowance δ b - T) := by
  have hk := factor_ge δ b
  have hk' : 40 ≤ factor δ b := by linarith
  have hk0 : 0 ≤ factor δ b := by linarith
  linarith only [ha,mul_le_mul_of_nonneg_right (factor_estimate b hF) hj,
    mul_le_mul_of_nonneg_right hk hy, mul_le_mul_of_nonneg_right hk' hx,
    mul_le_mul_of_nonneg_left hc hk0]

theorem bridge {δ n M s : ℕ} {A P : Finset ℕ} {z : ℕ → ℝ}
    (b : Bool) (d : ℕ → ℕ)
    (hδ : 1 ≤ δ) (hn : 289*δ*δ < n) (hM : 2304 ≤ M)
    (pr : ∀ p ∈ P, Nat.Prime p) (hz : ∀ p ∈ P, 0 ≤ z p ∧ z p ≤ 1)
    (aM : A ⊆ Ioc 0 M) (mono : ∀ a ∈ A, Root.mass P z (d a) ≤ Root.mass P z a)
    {jx jy jz : ℕ} (hx : N P z s M (1/4) ≤ jx) (hy : N P z s M (1/2) ≤ jy)
    (hz' : N P z s M (5/8) ≤ jz) {T F : ℝ}
    (ht : χ jx / 4 + (if δ ≤ 5 then χ jy / 4 else 0) +
          (if δ = 1 then χ jz / 8 else 0) ≤ T)
    (hc : (∑ a ∈ residual P M, Root.loss P z a) + Records17.shortfall A P z d +
          fullJ P M z + T ≤ allowance δ b)
    (hF : F ≤ 3*allowance δ b+7/2)
    (hq : ((partners M P z).card : ℝ) ≤ 2*F/(7/8-2*cut δ b))
    (hl : n - Nat.primeCounting (2*n) +
          (if δ ≤ 5 then (row δ b).excluded else 0) ≤ A.card) : False := by
  have hx0 : 0 ≤ ∑ a ∈ residual P M, Root.loss P z a :=
    sum_nonneg fun a _ => Root.loss_nonneg P z a
  have hy0 := shortfall_nonneg A P z d
  have hj0 := fullJ_nonneg P M z
  have ht0 : 0 ≤ T := by
    apply le_trans _ ht
    split_ifs <;> linarith only [χ_nonneg jx,χ_nonneg jy,χ_nonneg jz]
  have he : fullJ P M z ≤ allowance δ b := by linarith only [hx0,hy0,ht0,hc]
  obtain ⟨U,hU,cnt⟩ := proposition_one d hδ hM pr hz aM mono le_rfl he (allowance_le hδ b) hq
  exact close hδ hn b (fun p hp => (hz p hp).1) hU hx hy hz' ht
    (by linarith only [hx0,hy0,hj0,hc]) (combine_costs hx0 hy0 hj0 hc hF cnt) hl

end Erdos708.Endgame17
