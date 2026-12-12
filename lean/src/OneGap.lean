import StrictBound
import LPTable
import BaseBlocks4
import CapShiftInduction
import ScalarLargeArithmetic

/-!
For a separate route using only the arithmetic criterion, two arguments of `g_lt_two_mul` are theorems. The third follows
from one arithmetic inequality about prime counts and factorial valuations.
For n ≤ 10 the base and wide ranges already overlap. See StrictResult for the
unconditional proof for all n using the signed Chebyshev estimate.
-/
namespace Erdos708.IntegralBound
open Finset

theorem capped_of_arithmetic (h : CapShift.ScalarArithmetic) : CappedGap :=
  CapShift.capped_of_large (CapShift.largeCutoff_of_arithmetic h)

theorem interval_of_arithmetic (h : CapShift.ScalarArithmetic) : IntervalClaim :=
  interval_from_three narrow_base_proved scaled_vertex_existence (capped_of_arithmetic h)

theorem g_lt_of_arithmetic (h : CapShift.ScalarArithmetic) (n : Nat) (hn : 0 < n) :
    g n < 2*n :=
  (g_bound_of_claim (interval_of_arithmetic h) n hn).2

/-- All shifts and all maxima, with no scalar hypothesis. -/
theorem g_lt_small (n : Nat) (hn : 0 < n) (hs : n ≤ 10) : g n < 2*n := by
  have upper : 2*n-1 ∈ upperBounds (gValues n) := by
    rintro k ⟨A,M,start,card,hmax,bound,rfl⟩
    have hAM : A ⊆ Ioc 0 M := by
      intro a ha
      have := bound a ha
      exact mem_Ioc.mpr ⟨by omega, this.2⟩
    have cover : ∃ B ⊆ Ioc start (start+M), B.card < 2*A.card ∧
        (∏ a ∈ A, a) ∣ ∏ b ∈ B, b := by
      by_cases short : M ≤ 2400
      · exact base_cover_of_hall A M start (by omega) hAM
          (base_hall_all M (bound M hmax).1 short)
      · have := Nat.pow_le_pow_left (show A.card ≤ 10 by omega) 3
        exact Erdos708.WideIntervalUpper.cover_wide_interval_strict hAM (by omega) (by omega)
    obtain ⟨B,sub,size,div⟩ := cover
    exact le_trans (Nat.sInf_le (s := coverSizes A M start) (m := B.card)
      ⟨B,sub,rfl,div⟩) (by omega)
  exact lt_of_le_of_lt (csSup_le' upper) (by omega)

#check g_lt_of_arithmetic
#check g_lt_small
#print axioms g_lt_of_arithmetic
#print axioms g_lt_small
end Erdos708.IntegralBound
