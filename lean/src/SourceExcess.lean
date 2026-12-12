import PriceReduction

namespace Erdos708.IntegralBound

/-- A prime divisor of the chosen divisor occurs in some source entry. -/
theorem prime_source_le (A : List Nat) (M T p : Nat)
    (bound : ∀ a ∈ A, 2 ≤ a ∧ a ≤ M) (hd : T ∣ product A)
    (hp : Nat.Prime p) (ht : p ∣ T) : p ≤ M := by
  have div := ht.trans hd
  clear ht hd
  induction A with
  | nil => exact (hp.not_dvd_one div).elim
  | cons a as ih =>
    rw [product] at div
    rcases hp.dvd_mul.mp div with ha | hs
    · obtain ⟨lo, hi⟩ := bound a (by simp)
      exact (Nat.le_of_dvd (by omega) ha).trans hi
    · exact ih (fun b hb => bound b (by simp [hb])) hs

private theorem aligned_excess (M : Nat) (D : Int) (A ps : List Nat) (z : Nat → Nat)
    (rs : List (List Nat)) (bound : ∀ a ∈ A, 2 ≤ a ∧ a ≤ M)
    (pd : ps.Nodup) (pr : ∀ p ∈ ps, Nat.Prime p) (sub : rs.flatten ⊆ ps)
    (align : List.Forall₂ (fun r a => product r ∣ a) rs A) :
    excessPrice D z rs ≤ (A.map (fun i => max (totalPrice ps z i - 2*D) 0)).sum := by
  induction align with
  | nil => exact le_rfl
  | @cons r a rs as div _ ih =>
    have ha : 0 < a := by have := (bound a (by simp)).1; omega
    have hr : 0 < product r := Nat.pos_of_dvd_of_pos div ha
    have head : r ⊆ ps := fun _ h => sub (by simp [h])
    have tail : rs.flatten ⊆ ps := fun _ h => sub (by simp [h])
    have prime : ∀ p ∈ r, Nat.Prime p := fun p h => pr p (head h)
    have row : (↑(r.map z).sum : Int) ≤ totalPrice ps z a := by
      rw [← price_count_sum ps z r pd head]
      apply sum_le
      intro p _
      rw [count_valuation r prime]
      exact Int.mul_le_mul_of_nonneg_right
        (Int.ofNat_le.mpr ((Nat.factorization_le_iff_dvd hr.ne' ha.ne').mpr div p))
        (Int.natCast_nonneg _)
    have rest := ih (fun b hb => bound b (by simp [hb])) tail
    simp only [excessPrice, List.map_cons, List.sum_cons] at rest ⊢
    exact add_le_add (max_le_max_right _ (by omega)) rest

/-- The sum of excesses over aligned source rows is dominated by that over
all integers from 1 through M, because the source entries are distinct. -/
theorem source_excess (M : Nat) (D : Int) (A ps : List Nat) (z : Nat → Nat)
    (rs : List (List Nat)) (nd : A.Nodup) (bound : ∀ a ∈ A, 2 ≤ a ∧ a ≤ M)
    (pd : ps.Nodup) (pr : ∀ p ∈ ps, Nat.Prime p) (sub : rs.flatten ⊆ ps)
    (align : List.Forall₂ (fun r a => product r ∣ a) rs A) :
    excessPrice D z rs ≤
      ((List.range' 1 M).map (fun i => max (totalPrice ps z i - 2*D) 0)).sum := by
  refine (aligned_excess M D A ps z rs bound pd pr sub align).trans ?_
  rw [← List.sum_toFinset _ nd, ← List.sum_toFinset _ (List.nodup_range' 1)]
  apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => le_max_right _ _)
  intro a ha
  have b := bound a (List.mem_toFinset.mp ha)
  exact List.mem_toFinset.mpr (List.mem_range'.mpr ⟨a - 1, by omega, by omega⟩)

end Erdos708.IntegralBound
