import EntropyTail
import EntropyCombination
import CapShiftWeighted

/-! No external prime-counting estimate is needed in the infinite range. -/
namespace Erdos708.IntegralBound.CapShift
open Finset

/-- The signed score has nonnegative logarithmic mass on the full range
of primes that can affect the large-length argument. -/
theorem gain_weighted (N : Nat) (hN : 100000 ≤ N) :
    0 ≤ ∑ p ∈ (Ioc (N/301) N).filter Nat.Prime, (score (N/p) : ℝ) * Real.log p := by
  rw [score_eq_sum]
  exact div_nonneg (entropy_combination N hN (chiPrimes N)
    (fun _ hj h => chiPrimes_ge hN hj h)
    (fun _ hj h => chiPrimes_le hN hj h)) (by norm_num)

theorem weighted_proved : Weighted := gain_weighted

#print axioms gain_weighted
end Erdos708.IntegralBound.CapShift
