import WideRangeBridge

namespace Erdos708.IntegralBound

private theorem valuation_product (xs : List Nat) : product xs = xs.prod := by
  induction xs with
  | nil => simp [product]
  | cons x xs ih => simp [product, ih]

private theorem valuation_factors (ps : List Nat) (nd : ps.Nodup) (i : Nat) :
    factors ps (fun p => i.factorization p) = ∏ p ∈ ps.toFinset, p ^ i.factorization p := by
  rw [factors, valuation_product, List.prod_toFinset _ nd]

/-- Restricting the prime factorization of a number to any list of distinct
primes produces a divisor of the number. -/
theorem factors_of_primes (ps : List Nat) (nd : ps.Nodup)
    (pr : ∀ p ∈ ps, Nat.Prime p) (i : Nat) :
    factors ps (fun p => i.factorization p) ∣ i := by
  by_cases hi : i = 0
  · rw [hi]
    exact dvd_zero _
  rw [valuation_factors ps nd]
  let s := ps.toFinset.filter (fun p => p ∣ i)
  have hs : s ⊆ i.primeFactors := by
    intro p hp
    obtain ⟨hp, hd⟩ := Finset.mem_filter.mp hp
    exact Nat.mem_primeFactors.mpr ⟨pr p (List.mem_toFinset.mp hp), hd, hi⟩
  have eq : (∏ p ∈ s, p ^ i.factorization p) =
      ∏ p ∈ ps.toFinset, p ^ i.factorization p := by
    apply Finset.prod_subset (Finset.filter_subset _ _)
    intro p hp hn
    have hnd : ¬ p ∣ i := fun hd => hn (Finset.mem_filter.mpr ⟨hp, hd⟩)
    rw [Nat.factorization_eq_zero_of_not_dvd hnd, pow_zero]
  rw [← eq]
  exact (Finset.prod_dvd_prod_of_subset s i.primeFactors
    (fun p => p ^ i.factorization p) hs).trans (dvd_of_eq (Nat.prod_factorization_pow_eq_self hi))

/-- If the list contains precisely the prime divisors, the partial product is exact. -/
theorem factors_of_support (ps : List Nat) (nd : ps.Nodup) (T : Nat) (pos : 0 < T)
    (allp : ∀ p, p ∈ ps ↔ Nat.Prime p ∧ p ∣ T) :
    factors ps (fun p => T.factorization p) = T := by
  have eq : ps.toFinset = T.primeFactors := by
    ext p
    rw [List.mem_toFinset, allp p, Nat.mem_primeFactors_of_ne_zero pos.ne']
  rw [valuation_factors ps nd, eq]
  exact Nat.prod_factorization_pow_eq_self pos.ne'

/-- Counting prime entries computes the valuation of their product. -/
theorem count_valuation (ys : List Nat) (pr : ∀ p ∈ ys, Nat.Prime p) (p : Nat) :
    ys.count p = (product ys).factorization p := by
  have perm := Nat.primeFactorsList_unique (valuation_product ys).symm pr
  exact (perm.count_eq p).trans Nat.primeFactorsList_count_eq

end Erdos708.IntegralBound
