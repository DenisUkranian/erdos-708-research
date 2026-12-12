import WideRangeBridge

namespace Erdos708.IntegralBound

private theorem source_product_eq_prod (A : List Nat) : product A = A.prod := by
  induction A with
  | nil => simp [product]
  | cons a as ih => simp [product, ih]

/-- Split a divisor of the source product across the original entries, keeping one
row per entry. Each assigned divisor is recorded as a list of prime factors. -/
theorem source_factor_rows_aligned (A : List Nat) (M T : Nat)
    (bound : ∀ a ∈ A, 2 ≤ a ∧ a ≤ M) (hd : T ∣ product A) :
    ∃ rs : List (List Nat), rs.length = A.length ∧
      (∀ r ∈ rs, product r ≤ M) ∧
      (∀ p ∈ rs.flatten, Nat.Prime p ∧ p ∣ T) ∧
      (∀ p, rs.flatten.count p = T.factorization p) ∧
      List.Forall₂ (fun r a => product r ∣ a) rs A := by
  induction A generalizing T with
  | nil =>
    have ht : T = 1 := Nat.dvd_one.mp hd
    subst T
    exact ⟨[], by simp⟩
  | cons a as ih =>
    obtain ⟨ha, hm⟩ := bound a (by simp)
    have tail : ∀ b ∈ as, 2 ≤ b ∧ b ≤ M := fun b hb => bound b (by simp [hb])
    rw [product] at hd
    obtain ⟨u, v, hu, hv, rfl⟩ := Nat.dvd_mul.mp hd
    have un : u ≠ 0 := (Nat.pos_of_dvd_of_pos hu (by omega)).ne'
    have vn : v ≠ 0 := by
      apply (Nat.pos_of_dvd_of_pos hv ?_).ne'
      rw [source_product_eq_prod]
      exact List.prod_pos fun b hb => Nat.lt_of_lt_of_le (by decide) (tail b hb).1
    obtain ⟨rs, len, size, primes, counts, aligned⟩ := ih v tail hv
    refine ⟨u.primeFactorsList :: rs, by simp [len], ?_, ?_, ?_, ?_⟩
    · intro r hr
      rcases List.mem_cons.mp hr with rfl | hr
      · rw [source_product_eq_prod, Nat.prod_primeFactorsList un]
        exact (Nat.le_of_dvd (by omega) hu).trans hm
      · exact size r hr
    · intro p hp
      rw [List.flatten_cons, List.mem_append] at hp
      rcases hp with hp | hp
      · obtain ⟨pp, pd⟩ := (Nat.mem_primeFactorsList un).mp hp
        exact ⟨pp, pd.trans (Nat.dvd_mul_right u v)⟩
      · obtain ⟨pp, pd⟩ := primes p hp
        exact ⟨pp, pd.trans (Nat.dvd_mul_left v u)⟩
    · intro p
      rw [List.flatten_cons, List.count_append, Nat.primeFactorsList_count_eq,
        counts p, Nat.factorization_mul un vn, Finsupp.add_apply]
    · refine .cons ?_ aligned
      rwa [source_product_eq_prod, Nat.prod_primeFactorsList un]

theorem source_factor_rows (A : List Nat) (M T : Nat)
    (bound : ∀ a ∈ A, 2 ≤ a ∧ a ≤ M) (hd : T ∣ product A) :
    ∃ rs : List (List Nat), rs.length = A.length ∧
      (∀ r ∈ rs, product r ≤ M) ∧
      (∀ p ∈ rs.flatten, Nat.Prime p ∧ p ∣ T) ∧
      (∀ p, rs.flatten.count p = T.factorization p) := by
  obtain ⟨rs, len, size, primes, counts, _⟩ := source_factor_rows_aligned A M T bound hd
  exact ⟨rs, len, size, primes, counts⟩

end Erdos708.IntegralBound
