import Erdos708BinomialSparse
import WitnessRank

namespace Erdos708.RoundingPrimeCount
open Finset WitnessRank

theorem small_prime_rows (δ : ℝ) (hd : 0 < δ) : ∃ M : ℕ, ∀ m ≥ M,
    ((primesTo (4*m)).card:ℝ) ≤ δ*m := BinomialSparse.small_prime_rows δ hd

end Erdos708.RoundingPrimeCount
