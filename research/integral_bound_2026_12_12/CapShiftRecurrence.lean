import CapShiftWeight
import CapShiftSmooth

/-! Two simultaneous scalar recurrences, with all layers retained through L.
The zero-length G terms in F_step account for the tail at large powers. -/
namespace Erdos708.IntegralBound.CapShift
open Finset

theorem weight_mono (ps : List Nat) (s : Nat) {n m : Nat} (h : n ≤ m) :
    W ps s n ≤ W ps s m :=
  sum_le_sum_of_subset_of_nonneg (Ioc_subset_Ioc le_rfl (Nat.add_le_add_left h s))
    (fun i _ _ => prob_nn ps i)

theorem F_step (s N p L : Nat) (ps : List Nat) (pp : Nat.Prime p)
    (miss : p ∉ ps) (pr : ∀ q ∈ ps, Nat.Prime q) (hi : s+N+1 ≤ L) :
    F ps s N + (∑ j ∈ Finset.range L, (1/2:ℚ)^(j+1) * G ps (s/p^(j+1)) (N/p^(j+1))) ≤
      F (p::ps) s N := by
  unfold F
  rw [smooth_extension N p L ps pp miss (by omega),
      weight_extension 0 N p L ps pp miss pr (by omega),
      weight_extension s N p L ps pp miss pr (by omega)]
  have rearrange (a b c x y z : ℚ) :
      a + x - (b-y) + (c-z) = (a-b+c) + (x+y-z) := by ring
  rw [rearrange, ← sum_add_distrib, ← sum_sub_distrib]
  apply add_le_add_right
  apply sum_le_sum
  intro j _
  rw [weight_quotient 0 N p (j+1) ps pp miss pr,
      weight_quotient s N p (j+1) ps pp miss pr, Nat.zero_div, zero_add,
      Nat.sub_zero, ← mul_add, ← mul_sub, G]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply sub_le_sub_left
  apply weight_mono
  rw [Nat.add_div (pow_pos pp.pos (j+1))]
  rw [add_assoc, Nat.add_sub_cancel_left]
  apply Nat.add_le_add_left
  split <;> decide

theorem G_step (s N p L : Nat) (ps : List Nat) (pp : Nat.Prime p)
    (miss : p ∉ ps) (pr : ∀ q ∈ ps, Nat.Prime q) (hi : s+N+1 ≤ L) :
    G ps s N + (∑ j ∈ Finset.range L, (1/2:ℚ)^(j+1) * F ps (s/p^(j+1)) (N/p^(j+1))) ≤
      G (p::ps) s N := by
  unfold G
  rw [smooth_extension N p L ps pp miss (by omega),
      weight_extension 0 N p L ps pp miss pr (by omega),
      weight_extension s (N+1) p L ps pp miss pr (by omega)]
  have rearrange (a b c x y z : ℚ) :
      a + x + (b-y) - (c-z) = (a+b-c) + (x-y+z) := by ring
  rw [rearrange, ← sum_sub_distrib, ← sum_add_distrib]
  apply add_le_add_right
  apply sum_le_sum
  intro j _
  rw [weight_quotient 0 N p (j+1) ps pp miss pr,
      weight_quotient s (N+1) p (j+1) ps pp miss pr, Nat.zero_div, zero_add,
      Nat.sub_zero, ← mul_sub, ← mul_add, F]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply add_le_add_right
  apply weight_mono
  have h := Nat.add_div_le_add_div s (N+1) (p^(j+1))
  have up := Nat.div_le_div_right (c := p^(j+1)) (Nat.le_succ N)
  exact Nat.le_sub_of_add_le (by rw [add_comm]; exact (Nat.add_le_add_left up _).trans h)

#print axioms F_step
#print axioms G_step
end Erdos708.IntegralBound.CapShift
