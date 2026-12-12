import CapShiftFG

/-! Exact scalar recurrences for one newly included prime. -/
namespace Erdos708.IntegralBound.CapShift
open Finset

/-- Telescope the half-power contribution one valuation layer at a time.
The special case d = 1 of the level identity requires no restriction on
the old list of bases. -/
theorem weight_extension (s N p L : Nat) (ps : List Nat) (pp : Nat.Prime p)
    (_miss : p ∉ ps) (_pr : ∀ q ∈ ps, Nat.Prime q) (hi : s+N ≤ L) :
    W (p::ps) s N = W ps s N -
      ∑ j ∈ Finset.range L, (1/2 : ℚ)^(j+1) * tally s N (p^(j+1)) (prob ps) := by
  have h := tally_levels s N 1 p L hi pp (Nat.coprime_one_left _)
    (fun i k => (1/2 : ℚ)^k * prob ps i)
  simp only [tally_one, pow_zero, one_mul] at h
  change (∑ i ∈ Ioc s (s+N), (1/2 : ℚ)^(i.factorization p) * prob ps i) = _
  rw [h,sub_eq_add_neg,← sum_neg_distrib]
  apply congrArg (fun v => W ps s N + v)
  apply sum_congr rfl
  intro j _
  unfold tally
  rw [mul_sum, ← sum_neg_distrib]
  apply sum_congr rfl
  intro i _
  rw [pow_succ]
  ring

/-- Multiples in the shifted interval correspond bijectively to a full
interval of consecutive quotients. Removing the indicated prime power
leaves every previously included valuation unchanged. -/
theorem weight_quotient (s N p j : Nat) (ps : List Nat) (pp : Nat.Prime p)
    (miss : p ∉ ps) (_pr : ∀ q ∈ ps, Nat.Prime q) :
    tally s N (p^j) (prob ps) =
      W ps (s / p^j) ((s + N) / p^j - s / p^j) := by
  have pos : 0 < p^j := pow_pos pp.pos _
  have clean : prob ps (p^j) = 1 := by
    apply List.prod_eq_one
    intro v hv
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hv
    have ne : q ≠ p := fun e => miss (e ▸ hq)
    rw [pp.factorization_pow,Finsupp.single_eq_of_ne ne,pow_zero]
  let J := Ioc (s / p^j) ((s+N) / p^j)
  have bij : multiples s N (p^j) = J.image (fun i => p^j*i) := by
    ext y
    simp only [multiples,J,mem_filter,mem_Ioc,mem_image]
    constructor
    · rintro ⟨⟨lo,up⟩,i,rfl⟩
      rw [mul_comm] at lo up
      exact ⟨i,⟨(Nat.div_lt_iff_lt_mul pos).mpr lo, (Nat.le_div_iff_mul_le pos).mpr up⟩,rfl⟩
    · rintro ⟨i,⟨lo,up⟩,rfl⟩
      refine ⟨?_,dvd_mul_right _ _⟩
      rw [mul_comm]
      exact ⟨(Nat.div_lt_iff_lt_mul pos).mp lo,(Nat.le_div_iff_mul_le pos).mp up⟩
  have inj : Set.InjOn (fun i => p^j*i) ↑J :=
    fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left pos h
  rw [tally,bij,sum_image inj,W,
    Nat.add_sub_of_le (Nat.div_le_div_right (Nat.le_add_right s N))]
  apply sum_congr rfl
  intro i hi
  have lo := (mem_Ioc.mp hi).1
  rw [prob_mul _ _ _ pos (Nat.zero_le _ |>.trans_lt lo),clean,one_mul]

#print axioms weight_extension
#print axioms weight_quotient
end Erdos708.IntegralBound.CapShift
