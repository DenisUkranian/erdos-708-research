import CapShiftInduction
import ScalarLargeArithmetic
import CapShiftGain
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Only the first two quotient lengths can contribute negatively. At longer
quotient lengths the previous bound pays the entire tail independently of
the signed table. This permits removing the logarithmic weight. -/
namespace Erdos708.IntegralBound.CapShift
open Finset

def SmallArithmetic : Prop :=
  ∀ N : Nat, 9 ≤ N → N ≤ 100000 →
    let b := (scalarPrimes (N/3)).card + 2
    b ≤ (scalarPrimes N).card → ∃ k : Nat, 1 ≤ k ∧ scalarLine N b k

def credit (N p : Nat) : ℚ :=
  if N/301 < p then (if p ≤ N/3 then max 0 (score (N/p)) else score (N/p)) else 0

def tip (N p : Nat) : ℚ :=
  credit N p - if p ≤ 3 then 1/2 else 0

def Weighted : Prop :=
  ∀ N : Nat, 100000 ≤ N →
    0 ≤ ∑ p ∈ (Ioc (N/301) N).filter Nat.Prime, (score (N/p) : ℝ) * Real.log p

theorem credit_sum (hl : Weighted) (N r : Nat) (hn : 100000 ≤ N) (lo : N/3 < r)
    (hi : r ≤ N) : 0 ≤ ∑ p ∈ (below r).toFinset, credit N p := by
  let S := (Ioc (N/301) N).filter Nat.Prime
  let L := Real.log (↑(N/3 : Nat) : ℝ)
  have pos : (1 : ℝ) < ↑(N/3 : Nat) := by exact_mod_cast (show 1 < N/3 by omega)
  have pl : 0 < L := Real.log_pos pos
  have bound : 0 ≤ (↑(∑ p ∈ (below r).toFinset, credit N p) : ℝ) * L := by
    have cut : (S.filter (fun p => p < r)) ⊆ (below r).toFinset := by
      intro p hp
      obtain ⟨mem,lt⟩ := mem_filter.mp hp
      exact List.mem_toFinset.mpr ((mem_below _ _).mpr ⟨(mem_filter.mp mem).2,lt⟩)
    have split : ∑ p ∈ S with p < r, credit N p =
        ∑ p ∈ (below r).toFinset, credit N p := by
      apply sum_subset cut
      intro p hp miss
      obtain ⟨pp,lt⟩ := (mem_below _ _).mp (List.mem_toFinset.mp hp)
      have : ¬ N/301 < p := fun gt => miss (mem_filter.mpr
        ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨gt,by omega⟩,pp⟩,lt⟩)
      simp [credit,this]
    rw [← split,sum_filter,Rat.cast_sum,sum_mul]
    apply le_trans (hl N hn)
    apply sum_le_sum
    intro p hp
    obtain ⟨mem,pp⟩ := mem_filter.mp hp
    obtain ⟨gt,le⟩ := mem_Ioc.mp mem
    have pp' := pp.pos
    have np : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast pp')

    by_cases small : p ≤ N/3
    · rw [if_pos (show p < r by omega),credit,if_pos gt,if_pos small,
        Rat.cast_max,Rat.cast_zero]
      have lp : Real.log p ≤ L := Real.log_le_log (by positivity) (by exact_mod_cast small)
      exact (mul_le_mul_of_nonneg_right (le_max_right _ _) np).trans
        (mul_le_mul_of_nonneg_left lp (le_max_left _ _))
    · have div : 1 ≤ N/p := Nat.div_pos le pp'
      have div3 : N/p < 3 := (Nat.div_lt_iff_lt_mul pp').mpr (by omega)
      have neg : (score (N/p) : ℝ) ≤ 0 := by
        rcases (by omega : N/p = 1 ∨ N/p = 2) with e|e
        · norm_num [e,score_one]
        · norm_num [e,score_two]
      by_cases pr : p < r
      · rw [if_pos pr,credit,if_pos gt,if_neg small]
        have leL : L ≤ Real.log p := Real.log_le_log (by linarith)
          (by exact_mod_cast (show N/3 ≤ p by omega))
        exact mul_le_mul_of_nonpos_left leL neg
      · rw [if_neg pr,Rat.cast_zero,zero_mul]
        exact mul_nonpos_of_nonpos_of_nonneg neg np
  exact_mod_cast nonneg_of_mul_nonneg_left bound pl

theorem tip_sum (hl : Weighted) (N r : Nat) (hn : 100000 ≤ N) (lo : N/3 < r)
    (hi : r ≤ N) : 0 ≤ 1 + ((below r).map (tip N)).sum := by
  have pos := credit_sum hl N r hn lo hi
  have low : ((below r).toFinset.filter (fun p => p ≤ 3)) ⊆ {2,3} := by
    intro p hp
    obtain ⟨hp,le⟩ := mem_filter.mp hp
    have two := ((mem_below _ _).mp (List.mem_toFinset.mp hp)).1.two_le
    simp only [mem_insert,mem_singleton]
    omega
  have bill : (∑ p ∈ (below r).toFinset, if p ≤ 3 then (1/2 : ℚ) else 0) ≤ 1 := by
    rw [← sum_filter]
    apply le_trans (sum_le_sum_of_subset_of_nonneg low (fun _ _ _ => by norm_num))
    norm_num
  rw [← List.sum_toFinset (tip N) (below_nd r)]
  simp only [tip,sum_sub_distrib]
  linarith

end Erdos708.IntegralBound.CapShift
