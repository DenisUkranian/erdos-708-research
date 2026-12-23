import PriceTests17
import Rho17

/-! # From local cap tests to the share of a divisor -/

namespace Erdos708.Endgame17
open Finset IntegralBound

theorem share_mul (T M : ℕ) (z : ℕ → ℝ) {x y : ℕ} (hx : 0 < x) (hy : 0 < y) :
    share T M z (x*y) = share T M z x + share T M z y :=
  Root.mass_mul _ _ hx.ne' hy.ne'

theorem share_prime {T p : ℕ} (M : ℕ) (z : ℕ → ℝ) (hp : p ∈ T.primeFactors) :
    share T M z p = unpaid T.primeFactors M z p / T.factorization p :=
  price_prime hp (Nat.prime_of_mem_primeFactors hp) _

variable {T M x b : ℕ} {z : ℕ → ℝ}

/-- No assumption about the support of x is needed. All its contributions
are charged to primes in the support of the price system. -/
theorem share_le_rho_of {u : ℝ}
    (test : ∀ p ∈ T.primeFactors, p ∣ x → unpaid T.primeFactors M z p ≤ u) :
    share T M z x ≤ rho T x * u := by
  unfold share rho Root.mass
  rw [sum_mul]
  apply sum_le_sum
  intro p hp
  by_cases dv : p ∣ x
  · calc
      _ ≤ u / T.factorization p * x.factorization p := mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (test p hp dv) (by positivity)) (by positivity)
      _ = _ := by ring
  · simp only [Nat.factorization_eq_zero_of_not_dvd dv, Nat.cast_zero, mul_zero, zero_mul, le_refl]

theorem share_le_rho (hz : ∀ q ∈ T.primeFactors, 0 ≤ z q ∧ z q ≤ 1)
    (hx : x ∣ b) (hb : 0 < b) (hM : b ≤ M) :
    share T M z x ≤ rho T x * missing T.primeFactors z b :=
  share_le_rho_of fun _ hp dv => unpaid_missing
    (fun _ h => Nat.prime_of_mem_primeFactors h) hz hp (dv.trans hx) hb hM

theorem share_le_rho_one (hz : ∀ q ∈ T.primeFactors, 0 ≤ z q ∧ z q ≤ 1) :
    share T M z x ≤ rho T x := by
  simpa only [mul_one] using (share_le_rho_of (u:=1) (T:=T) (x:=x) (M:=M) (z:=z)
    fun p hp _ => (unpaid_base (fun _ h => Nat.prime_of_mem_primeFactors h) hz hp).trans
      (sub_le_self _ (hz p hp).1))

theorem share_le_nine_tenths (hz : ∀ q ∈ T.primeFactors, 0 ≤ z q ∧ z q ≤ 1)
    (hx : 0 < x) (hM : x ≤ M) (h : rho T x ≤ 9/10) :
    share T M z x ≤ 9/10 * missing T.primeFactors z x :=
  (share_le_rho hz (dvd_refl _) hx hM).trans (mul_le_mul_of_nonneg_right h (le_max_right _ _))

/-- If only a divisor carries nonzero prices, it is enough to bound the
multiplicity sum of that divisor. -/
theorem share_le_active (hz : ∀ q ∈ T.primeFactors, 0 ≤ z q ∧ z q ≤ 1)
    {y : ℕ} (hx : 0 < x) (hy : 0 < y) (hM : x*y ≤ M)
    (free : share T M z y = 0) (h : rho T x ≤ 9/10) :
    share T M z (x*y) ≤ 9/10 * missing T.primeFactors z (x*y) := by
  rw [share_mul _ _ _ hx hy, free, add_zero]
  exact (share_le_rho hz (dvd_mul_right _ _) (Nat.mul_pos hx hy) hM).trans
    (mul_le_mul_of_nonneg_right h (le_max_right _ _))

theorem square_share (hz : ∀ q ∈ T.primeFactors, 0 ≤ z q ∧ z q ≤ 1)
    (hx : 0 < x) (hM : x*x ≤ M) :
    share T M z x ≤ rho T x * (2*max (1-Root.mass T.primeFactors z x) 0) :=
  share_le_rho_of fun _ hp dv => unpaid_square
    (fun _ h => Nat.prime_of_mem_primeFactors h) hz hp dv hx hM

end Erdos708.Endgame17
