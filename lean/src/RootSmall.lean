import RootLists

namespace Erdos708.IntegralBound.Root
open Finset Filter
noncomputable section

def Local (P : Finset ℕ) (z : ℕ → ℝ) (M k : ℕ) :=
  ∀ p ∈ P, ∀ j : ℕ, 1001/1000 < z p * j → M/p^j ≤ k

theorem cap_small (P : Finset ℕ) (z : ℕ → ℝ) (M s d : ℕ)
    (nn : ∀ p ∈ P, 0 ≤ z p) (dp : 0 < d) :
    ((M/d:ℕ):ℝ) * layer (hotCapped P z d) ≤ cost P z M s := by
  let I := Ioc s (s+M)
  let B := I.filter fun x => d ∣ x
  have h := Erdos708.ForcedMultiples.forced_divisor_count s M d dp B
    (fun x hx h => mem_filter.mpr ⟨hx,h⟩)
  apply (mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr h)
    (show 0 ≤ layer (hotCapped P z d) from le_min zero_le_one (le_max_right _ _))).trans
  rw [← nsmul_eq_mul,← sum_const]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (f := fun x => layer (hotCapped P z x))
    (show B ⊆ I from filter_subset _ _) (fun _ _ _ => le_min zero_le_one (le_max_right _ _)))
  apply sum_le_sum
  intro x m
  obtain ⟨i,v⟩ := mem_filter.mp m
  have a := hotCapped_mono P z nn d x dp ((Nat.zero_le s).trans_lt (mem_Ioc.mp i).1) v
  exact min_le_min le_rfl (max_le_max (sub_le_sub a le_rfl) le_rfl)

theorem small_mass_bound (P : Finset ℕ) (z : ℕ → ℝ) (M s k d : ℕ)
    (pr : ∀ p ∈ P, Nat.Prime p) (nn : ∀ p ∈ P, 0 ≤ z p) (loc : Local P z M k) (dp : 0 < d) (sm : d*d ≤ M)
    (le : k < M.sqrt) (cheap : 1000 * cost P z M s ≤ (M.sqrt:ℝ)) :
    mass P z d ≤ 1.01 := by
  have h : M.sqrt ≤ M/d := by
    apply (Nat.le_div_iff_mul_le dp).mpr
    exact (Nat.mul_le_mul_left _ (Nat.le_sqrt.mpr sm)).trans (Nat.sqrt_le M)
  have bound : mass P z d ≤ 1.001 * hotCapped P z d := by
    unfold mass hotCapped
    rw [mul_sum]
    apply sum_le_sum
    intro p m
    have up : z p * (d.factorization p:ℝ) ≤ 1001/1000 := by
      by_contra! high
      have b := loc p m _ high
      have f := Nat.le_of_dvd dp (Nat.ordProj_dvd d p)
      have := (Nat.div_le_div_left f (pow_pos (pr p m).pos _ : 0 < p^d.factorization p) : M/d ≤ M/p^d.factorization p)
      omega
    rw [mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 1.001)]
    have zero := mul_nonneg (nn p m) (Nat.cast_nonneg (α := ℝ) (d.factorization p))
    exact le_min (by linarith) (by linarith)
  have w := cap_small P z M s d nn dp
  have c := Nat.cast_le (α := ℝ) |>.mpr h
  have pos : (0:ℝ) < ((M/d:ℕ):ℝ) := by exact_mod_cast (show 0 < M/d by omega)
  have a : layer (hotCapped P z d) ≤ 1/1000 :=
    le_of_mul_le_mul_left (by linarith) pos
  rcases min_le_iff.mp a with a|a
  · norm_num at a
  · linarith [le_trans (le_max_left _ _) a]

theorem mass_power (P : Finset ℕ) (z : ℕ → ℝ) (d j : ℕ) (dp : 0 < d) :
    mass P z (d^j) = j * mass P z d := by
  induction j with
  | zero => simp [mass]
  | succ j ih =>
    rw [pow_succ,mass_mul P z (pow_pos dp j).ne' dp.ne',ih]
    push_cast
    ring
end
end Erdos708.IntegralBound.Root
