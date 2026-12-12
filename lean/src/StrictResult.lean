import StrictBound
import LPTable
import BaseBlocks4
import EntropyWeighted
import ScalarBelow
import CapShiftScored

/-!
The strict product-cover bound in the at-most formulation.
The interval statement permits a length larger than the maximum.
Both extrema in the definition of g are attained for positive n.
-/
namespace Erdos708.IntegralBound
open Finset

theorem capped_gap_proved : CappedGap :=
  CapShift.capped_of_scored CapShift.scalarBelow CapShift.weighted_proved CapShift.scored_proved

theorem interval_proved : IntervalClaim :=
  interval_from_three narrow_base_proved scaled_vertex_existence capped_gap_proved

theorem strict_cover (A : Finset Nat) (M start : Nat) (hn : 0 < A.card)
    (bound : ∀ a ∈ A, 2 ≤ a ∧ a ≤ M) :
    ∃ B ⊆ Ioc start (start+M), B.card < 2*A.card ∧
      (∏ a ∈ A, a) ∣ ∏ b ∈ B, b :=
  positive_cover_of_claim interval_proved A M start hn bound

theorem strict_cover_signed (A : Finset Nat) (M : Nat) (s : Int) (hn : 0 < A.card)
    (bound : ∀ a ∈ A, 2 ≤ a ∧ a ≤ M) :
    ∃ B ⊆ Ioc s (s+M), B.card < 2*A.card ∧
      (↑(∏ a ∈ A, a) : Int) ∣ ∏ b ∈ B, b :=
  signed_cover_of_claim interval_proved A M s hn bound

theorem g_isGreatest (n : Nat) (hn : 0 < n) : IsGreatest (gValues n) (g n) := by
  have nonempty : (gValues n).Nonempty := by
    refine ⟨_, Ioc 1 (n+1), n+1, 0, ?_, mem_Ioc.mpr ⟨by omega, le_rfl⟩, ?_, rfl⟩
    · rw [Nat.card_Ioc]
      omega
    · intro a ha
      rw [mem_Ioc] at ha
      omega
  have hb := (g_bound_of_claim interval_proved n hn).1
  exact ⟨Nat.sSup_mem nonempty hb, fun _ h => le_csSup hb h⟩

/-- Erdős–Surányi 708, strict upper bound. -/
theorem g_lt_two_mul_unconditional (n : Nat) (hn : 0 < n) : g n < 2*n :=
  g_lt_two_mul narrow_base_proved scaled_vertex_existence capped_gap_proved n hn

theorem g_le_two_mul_sub_one (n : Nat) (hn : 0 < n) : g n ≤ 2*n-1 := by
  have := g_lt_two_mul_unconditional n hn
  omega

#check g_lt_two_mul_unconditional
#print axioms capped_gap_proved
#print axioms strict_cover_signed
#print axioms g_isGreatest
#print axioms g_lt_two_mul_unconditional
#print axioms g_le_two_mul_sub_one
end Erdos708.IntegralBound
