import ProductCover

/-! Full interval supply and the range M < 2n. No LP hypotheses. -/
namespace Erdos708.IntegralBound

theorem product_perm {xs ys : List Nat} (h : xs.Perm ys) : product xs = product ys := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [product, ih]
  | swap => simp only [product, Nat.mul_left_comm]
  | trans _ _ ih hj => exact ih.trans hj

theorem product_subset {xs ys : List Nat} (nd : xs.Nodup) (h : xs ⊆ ys) :
    product xs ∣ product ys := by
  induction xs generalizing ys with
  | nil => exact Nat.one_dvd _
  | cons x xs ih =>
    obtain ⟨hx,hn⟩ := List.nodup_cons.mp nd
    have hy : x ∈ ys := h (by simp)
    rw [product_perm (List.perm_cons_erase hy), product, product]
    apply Nat.mul_dvd_mul_left
    apply ih hn
    intro y hm
    have ne : y ≠ x := by intro he; subst y; exact hx hm
    exact (List.mem_erase_of_ne ne).mpr (h (by simp [hm]))

theorem product_snoc (xs : List Nat) (a : Nat) :
    product (xs ++ [a]) = a * product xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.cons_append, product, product, ih, Nat.mul_left_comm]

/-- The product of any M consecutive positive integers is divisible by M!.
The induction uses the difference between adjacent interval products. -/
theorem interval_factorial (M start : Nat) :
    product (List.range' 1 M) ∣ product (List.range' (start+1) M) := by
  induction M generalizing start with
  | zero => simp [product]
  | succ m ih =>
    induction start with
    | zero => exact Nat.dvd_refl _
    | succ s hs =>
      have heq : product (List.range' (s+1+1) (m+1)) =
          product (List.range' (s+1) (m+1)) + (m+1) * product (List.range' (s+1+1) m) := by
        rw [List.range'_1_concat, product_snoc, List.range'_succ, product,
          ← Nat.add_mul, show s+1+1+m = s+1+(m+1) by omega]
      rw [heq]
      apply Nat.dvd_add hs
      rw [List.range'_1_concat, product_snoc, Nat.add_comm 1 m]
      exact Nat.mul_dvd_mul_left _ (ih (s+1))

theorem full_supply (A : List Nat) (M start : Nat) (nd : A.Nodup)
    (bound : ∀ a ∈ A, 2 ≤ a ∧ a ≤ M) :
    product A ∣ product (List.range' (start+1) M) := by
  apply Nat.dvd_trans _ (interval_factorial M start)
  apply product_subset nd
  intro a ha
  have := bound a ha
  exact List.mem_range'.mpr ⟨a-1, by omega, by simp; omega⟩

end Erdos708.IntegralBound

