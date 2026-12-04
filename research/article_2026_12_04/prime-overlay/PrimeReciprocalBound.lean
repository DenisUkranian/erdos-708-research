import Erdos708BinomialSparse
import WitnessRank

namespace Erdos708.PrimeReciprocalBound
open Finset WitnessRank SparsePairTransfer

theorem mono {n m : ℕ} (h : n ≤ m) : primesTo n ⊆ primesTo m :=
  BinomialSparse.prime_mono h

theorem dyadic_step (j : ℕ) (hj : 0 < j) :
    reciprocal (primesTo (2^(j+1))) ≤ reciprocal (primesTo (2^j)) + 4/j := by
  have h := BinomialSparse.dyadic_step j hj
  change reciprocal (primesTo (2^(j+1))) ≤ reciprocal (primesTo (2^j)) + 2/j at h
  have jp : (0:ℝ) < j := by exact_mod_cast hj
  refine h.trans ?_
  gcongr
  norm_num

theorem prime_reciprocal (X : ℕ) (hx : 2 ≤ X) :
    reciprocal (primesTo X) ≤ 5 + 4*Real.log (Real.log X/Real.log 2) := by
  have pos : 0 < Real.log (2:ℝ) := Real.log_pos (by norm_num)
  have ge := Real.log_le_log (by norm_num : (0:ℝ)<2) (by exact_mod_cast hx : (2:ℝ)≤X)
  have lognn := Real.log_nonneg ((one_le_div pos).mpr ge)
  have h := BinomialSparse.prime_reciprocal X hx
  change reciprocal (primesTo X) ≤ 3 + 2*Real.log (Real.log X/Real.log 2) at h
  linarith

end Erdos708.PrimeReciprocalBound
