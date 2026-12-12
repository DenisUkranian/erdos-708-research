import WeightedCount

namespace Erdos708.IntegralBound.Root
open Finset
open scoped Classical
noncomputable section

def layer (t : ℝ) := min 1 (max (t-1) 0)

def pure (p M : ℕ) (w : ℝ) :=
  ∑ j ∈ (Icc 1 M).filter (fun j => p^j ≤ M), layer (w*j)

def remainder (P : Finset ℕ) (z : ℕ → ℝ) (M : ℕ) :=
  ∑ p ∈ P, max (pure p M (z p) - (1-z p)) 0

theorem consecutive (p M j : ℕ) (w : ℝ) (pr : p.Prime)
    (hi : w ≤ 1) (fit : p^j ≤ M) (h : 33/20 < w*j) :
    3/10 ≤ pure p M w - (1-w) := by
  have j2 : 2 ≤ j := by
    by_contra! l
    rcases (show j = 0 ∨ j = 1 by omega) with rfl|rfl <;> norm_num at h; linarith
  have jm := (Nat.lt_two_pow_self (n := j)).le.trans
    ((Nat.pow_le_pow_left pr.two_le j).trans fit)
  let S := (Icc 1 M).filter (fun i => p^i ≤ M)
  have sub : ({j-1,j} : Finset ℕ) ⊆ S := by
    simp only [insert_subset_iff,singleton_subset_iff,S,mem_filter,mem_Icc]
    exact ⟨⟨⟨by omega,by omega⟩,(Nat.pow_le_pow_right pr.pos (by omega : j-1 ≤ j)).trans fit⟩,
      ⟨⟨by omega,jm⟩,fit⟩⟩
  have a : (∑ i ∈ ({j-1,j} : Finset ℕ), layer (w*i)) ≤ pure p M w :=
    sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ =>
      le_min (by norm_num) (le_max_right _ _))
  rw [sum_pair (by omega : j-1 ≠ j), Nat.cast_sub (by omega : 1 ≤ j), Nat.cast_one] at a
  have wp : 0 ≤ w := by
    by_contra! l
    linarith [mul_nonpos_of_nonpos_of_nonneg l.le (Nat.cast_nonneg (α := ℝ) j)]
  have b : 13/20 ≤ layer (w*j) := le_min (by norm_num)
    (le_trans (by linarith) (le_max_left _ _))
  have c : 13/20 - w ≤ layer (w*(j-1:ℝ)) := le_min (by linarith)
    (le_trans (by linarith) (le_max_left _ _))
  linarith

theorem charge_count (P : Finset ℕ) (z : ℕ → ℝ) (M : ℕ)
    (pr : ∀ p ∈ P, Nat.Prime p) (hi : ∀ p ∈ P, z p ≤ 1) :
    3/10 * ((powers P z M).card : ℝ) ≤ remainder P z M := by
  calc
    _ = ∑ _p ∈ powers P z M, (3/10 : ℝ) := by simp [mul_comm]
    _ ≤ ∑ p ∈ powers P z M, max (pure p M (z p) - (1-z p)) 0 := by
      apply sum_le_sum
      intro p hp
      obtain ⟨m,j,f,h⟩ := mem_filter.mp hp
      exact (consecutive p M j _ (pr p m) (hi p m) f h).trans (le_max_left _ _)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => le_max_right _ _)

theorem lights_subset (P : Finset ℕ) (z : ℕ → ℝ) (M : ℕ) :
    lights P z M ⊆ powers P z M := by
  intro p hp
  obtain ⟨m,h⟩ := mem_filter.mp hp
  obtain ⟨i,f⟩ := mem_filter.mp m
  exact mem_filter.mpr ⟨i,2,by rwa [sq],by push_cast; linarith⟩
end
end Erdos708.IntegralBound.Root
