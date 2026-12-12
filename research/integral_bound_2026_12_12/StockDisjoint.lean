import StockIndex

namespace Erdos708.IntegralBound

/-- The repeated base has valuation j. Any other base can occur only once,
and then it must be the prime indexing the stock. -/
theorem stock_factorization {q p : Nat} (hq : Nat.Prime q) (hp : Nat.Prime p) (j r : Nat) :
    (stockIndex q p j).factorization r = if p = r then j else if q = r then 1 else 0 := by
  unfold stockIndex
  split
  · rename_i h
    subst q
    rw [hp.factorization_pow, Finsupp.single_apply]
    split <;> rfl
  · rename_i h
    rw [Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) hq.ne_zero, hp.factorization_pow,
      hq.factorization, Finsupp.add_apply, Finsupp.single_apply, Finsupp.single_apply]
    by_cases e : p = r
    · subst r
      simp [Ne.symm h]
    · simp [e]

theorem stock_repeated {q p j : Nat} (hq : Nat.Prime q) (hp : Nat.Prime p)
    (hj : 2 ≤ j) (r : Nat) : 2 ≤ (stockIndex q p j).factorization r ↔ p = r := by
  rw [stock_factorization hq hp]
  by_cases e : p = r <;> simp [e, hj]
  split <;> omega

/-- A stock index determines its repeated prime and exponent. The remaining
factor identifies the stock, including the pure-power case. -/
theorem stock_inj {q p j a b i : Nat} (hq : Nat.Prime q) (hp : Nat.Prime p)
    (ha : Nat.Prime a) (hb : Nat.Prime b) (hj : 2 ≤ j) (hi : 2 ≤ i)
    (eq : stockIndex q p j = stockIndex a b i) : q = a ∧ p = b ∧ j = i := by
  have hpb : p = b := by
    rw [← stock_repeated hq hp hj, eq, stock_repeated ha hb hi]
  subst b
  have hval (r : Nat) := congrArg (fun n : Nat => n.factorization r) eq
  simp only [stock_factorization hq hp, stock_factorization ha hb] at hval
  refine ⟨?_, rfl, by simpa using hval p⟩
  by_cases ep : p = q
  · by_contra h
    have ea : p ≠ a := ep.symm ▸ h
    simpa [ea, h] using hval a
  · by_contra h
    simpa [ep, Ne.symm h] using hval q

/-- The auxiliary integer 4 P^k has two distinct repeated prime factors. -/
theorem four_disjoint {q p j P k : Nat} (hq : Nat.Prime q) (hp : Nat.Prime p)
    (hP : Nat.Prime P) (hne : P ≠ 2) (hj : 2 ≤ j) (hk : 2 ≤ k) :
    stockIndex q p j ≠ 4 * P^k := by
  intro eq
  have hn : 4 * P^k ≠ 0 := mul_ne_zero (by decide) (pow_ne_zero _ hP.ne_zero)
  have two : p = 2 := by
    rw [← stock_repeated hq hp hj, eq]
    exact (Nat.prime_two.pow_dvd_iff_le_factorization hn).mp (Nat.dvd_mul_right 4 _)
  have other : p = P := by
    rw [← stock_repeated hq hp hj, eq]
    exact hk.trans ((hP.pow_dvd_iff_le_factorization hn).mp (Nat.dvd_mul_left _ _))
  exact hne (other.symm.trans two)

end Erdos708.IntegralBound
