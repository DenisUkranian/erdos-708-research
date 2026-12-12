import CapShiftTrunc

/-! Summing a halving step removes half the weight of the interval of quotients. -/
namespace Erdos708.IntegralBound.CapShift
open Finset

theorem half_window (s n q : Nat) (f : Nat → ℚ) (pos : 0 < q)
    (mul : ∀ i, f (q*i) = f i) :
    (∑ i ∈ Ioc s (s+n), half q f i) = (∑ i ∈ Ioc s (s+n), f i) -
      (∑ i ∈ Ioc (s/q) ((s+n)/q), f i) / 2 := by
  let J := Ioc (s/q) ((s+n)/q)
  have bij : multiples s n q = J.image (fun i => q*i) := by
    ext y
    simp only [multiples,J,mem_filter,mem_Ioc,mem_image]
    constructor
    · rintro ⟨⟨lo,up⟩,i,rfl⟩
      rw [mul_comm] at lo up
      exact ⟨i,⟨(Nat.div_lt_iff_lt_mul pos).mpr lo,(Nat.le_div_iff_mul_le pos).mpr up⟩,rfl⟩
    · rintro ⟨i,⟨lo,up⟩,rfl⟩
      refine ⟨?_,dvd_mul_right _ _⟩
      rw [mul_comm]
      exact ⟨(Nat.div_lt_iff_lt_mul pos).mp lo,(Nat.le_div_iff_mul_le pos).mp up⟩
  have inj : Set.InjOn (fun i => q*i) ↑J :=
    fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left pos h
  have eq : tally s n q f = ∑ i ∈ Ioc (s/q) ((s+n)/q), f i := by
    rw [tally,bij,sum_image inj]
    exact sum_congr rfl fun i _ => mul i
  rw [← eq,tally,multiples,sum_filter,sum_div,← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  unfold half
  split <;> ring

#print axioms half_window
end Erdos708.IntegralBound.CapShift
