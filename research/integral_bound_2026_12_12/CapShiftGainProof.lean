import CapShiftHalf
import CapShiftTruncBound
import CapShiftScore

/-! Lower bound for the G contribution at each quotient length 1 through 300.
The two extra primes are included by passing to intervals of quotients. -/
namespace Erdos708.IntegralBound.CapShift
open Finset

private theorem short_nn (x : Nat) : 0 ≤ shortWeight x := by
  unfold shortWeight
  positivity

private theorem half_nn (x : Nat) : 0 ≤ half 11 shortWeight x := by
  unfold half
  split
  · exact div_nonneg (short_nn _) (by norm_num)
  · exact short_nn _

private theorem eleven_eq (s n : Nat) :
    (∑ i ∈ Ioc s (s+n), half 11 shortWeight i) =
      (∑ i ∈ Ioc s (s+n), shortWeight i) -
      (∑ i ∈ Ioc (s/11) ((s+n)/11), shortWeight i) / 2 := by
  apply half_window _ _ _ _ (by decide)
  intro i
  unfold shortWeight
  rw [trunc_mul (by decide : Nat.Coprime 2520 11)]

private theorem eleven_hi (s n : Nat) (hn : n ≤ 301) :
    (∑ i ∈ Ioc s (s+n), half 11 shortWeight i) ≤
      (winHi n : ℚ)/128 - (winLo (n/11) : ℚ)/256 := by
  rw [eleven_eq]
  have h : (∑ i ∈ Ioc (s/11) (s/11+n/11), shortWeight i) ≤
      ∑ i ∈ Ioc (s/11) ((s+n)/11), shortWeight i :=
    sum_le_sum_of_subset_of_nonneg
      (Ioc_subset_Ioc le_rfl (by omega)) (fun i _ _ => short_nn i)
  have a := (windows (s/11) (n/11) (by omega)).1.trans h
  linarith [(windows s n hn).2]

private theorem eleven_lo (s n : Nat) (hn : n ≤ 301) :
    max 0 ((winLo n : ℚ)/128 - (winHi ((n+10)/11) : ℚ)/256) ≤
      ∑ i ∈ Ioc s (s+n), half 11 shortWeight i := by
  apply max_le (sum_nonneg (fun i _ => half_nn i))
  rw [eleven_eq]
  have h : (∑ i ∈ Ioc (s/11) ((s+n)/11), shortWeight i) ≤
      ∑ i ∈ Ioc (s/11) (s/11+(n+10)/11), shortWeight i :=
    sum_le_sum_of_subset_of_nonneg
      (Ioc_subset_Ioc le_rfl (by omega)) (fun i _ _ => short_nn i)
  have a := h.trans (windows (s/11) ((n+10)/11) (by omega)).2
  linarith [(windows s n hn).1]

theorem maxWindow_bound (s n p : Nat) (ps : List Nat)
    (pr : ∀ q, q ∈ ps ↔ Nat.Prime q ∧ q < p) (lo : 13 < p) (hn : n ≤ 301) :
    W ps s n ≤ maxWindow n := by
  have mul (i : Nat) : half 11 shortWeight (13*i) = half 11 shortWeight i := by
    simp only [half,shortWeight,trunc_mul (by decide : Nat.Coprime 2520 13),
      (show Nat.Coprime 11 13 by decide).dvd_mul_left]
  have u : W ps s n ≤ ∑ i ∈ Ioc s (s+n), half 13 (half 11 shortWeight) i :=
    sum_le_sum fun i hi => trunc_bound i p ps pr lo ((Nat.zero_le _).trans_lt (mem_Ioc.mp hi).1)
  have v : (∑ i ∈ Ioc (s/13) (s/13+n/13), half 11 shortWeight i) ≤
      ∑ i ∈ Ioc (s/13) ((s+n)/13), half 11 shortWeight i :=
    sum_le_sum_of_subset_of_nonneg
      (Ioc_subset_Ioc le_rfl (by omega)) (fun i _ _ => half_nn i)
  rw [half_window _ _ _ _ (by decide) mul] at u
  exact u.trans (sub_le_sub (eleven_hi s n hn) (div_le_div_of_nonneg_right
    ((eleven_lo (s/13) (n/13) (by omega)).trans v) (by norm_num)))

theorem score_g (s t p : Nat) (ps : List Nat) (nd : ps.Nodup)
    (pr : ∀ q, q ∈ ps ↔ Nat.Prime q ∧ q < p) (lo : 13 < p) (ltp : t < p)
    (ht : 1 ≤ t) (hu : t ≤ 300) :
    1 + 2 * score t ≤ G ps s t := by
  unfold G
  have h := maxWindow_bound s (t+1) p ps pr lo (by omega)
  linarith [score_at t ht hu,exact_A t p ps nd pr ltp hu,exact_B t p ps nd pr ltp hu]

#print axioms score_g
end Erdos708.IntegralBound.CapShift
