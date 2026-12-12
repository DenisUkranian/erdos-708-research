import ScalarLargeSource
import CapShiftFG

/-! Arithmetic input for the larger cutoffs in Appendix A.
Its arguments involve only prime counts and the total exponents of N!.
No sum on an arbitrary shift occurs in this remaining inequality. -/
namespace Erdos708.IntegralBound.CapShift
open Finset

/-- After paying for the omitted prime and double-prime contributions
to Ω(N!), the two tail coefficients each decrease by one. -/
def scalarLine (N b k : Nat) : Prop :=
  scalarOmega N + ((k+2)*b + (2^(k+1)-1)*((scalarPrimes N).card-b)) +
    (2^k-1)*((scalarPrimes (N/2)).card-b) ≤ (k+2)*N

/-- One purely arithmetic test per length, at the least admissible
number of included primes. Only its finite restriction is needed in StrictResult. -/
def ScalarArithmetic : Prop :=
  ∀ N : Nat, 9 ≤ N →
    let b := (scalarPrimes (N/3)).card + 2
    b ≤ (scalarPrimes N).card → ∃ k : Nat, 1 ≤ k ∧ scalarLine N b k

private theorem pow_slope (k : Nat) (hk : 1 ≤ k) : k+2 ≤ 2^(k+1)-1 := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k _ ih =>
    rw [pow_succ 2 (k+1)]
    omega

/-- The same line suffices at every larger cutoff. -/
theorem scalarLine_mono {N a b k : Nat} (hk : 1 ≤ k) (ab : a ≤ b)
    (up : b ≤ (scalarPrimes N).card) (ok : scalarLine N a k) :
    scalarLine N b k := by
  have slope := pow_slope k hk
  have h : (k+2)*b + (2^(k+1)-1)*((scalarPrimes N).card-b) ≤
      (k+2)*a + (2^(k+1)-1)*((scalarPrimes N).card-a) := by
    have move := Nat.mul_le_mul_right (b-a) slope
    have eq : (scalarPrimes N).card-a = ((scalarPrimes N).card-b) + (b-a) := by omega
    rw [eq, Nat.mul_add (2^(k+1)-1)]
    have split : (k+2)*b = (k+2)*a + (k+2)*(b-a) := by
      rw [← Nat.mul_add, Nat.add_sub_of_le ab]
    rw [split]
    omega
  exact le_trans (Nat.add_le_add (Nat.add_le_add_left h _)
    (Nat.mul_le_mul_left _ (Nat.sub_le_sub_left ab _))) ok

theorem line_shift (s N r : Nat) (ps : List Nat) (k : Nat)
    (nd : ps.Nodup) (seg : ∀ p, p ∈ ps ↔ Nat.Prime p ∧ p < r)
    (big : 9 ≤ N) (cut : r ≤ N) (hi : N/3 < r)
    (ok : scalarLine N ps.length k) :
    (∑ i ∈ Ioc 0 N, mask (large r) (prob ps) i) ≤
      ∑ i ∈ Ioc s (s+N), prob ps i := by
  have w := weight_lower s N k ps (by omega) nd (fun p hp => ((seg p).mp hp).1)
  have exp := exponent_allowance N seg cut
  have src := large_source N nd seg big hi
  unfold scalarLine at ok
  rw [← above_card N nd seg, ← above_card (N/2) nd seg] at ok
  have eq : (↑(scalarOmega N) : ℚ) +
      (((k : ℚ)+2)*ps.length + ((2 : ℚ)^(k+1)-1)*(above N ps).card) +
      ((2 : ℚ)^k-1)*(above (N/2) ps).card ≤ ((k : ℚ)+2)*N := by
    have h1 : 1 ≤ (2 : Nat)^(k+1) := Nat.one_le_pow _ _ (by decide)
    have h2 : 1 ≤ (2 : Nat)^k := Nat.one_le_pow _ _ (by decide)
    have h := (Nat.cast_le (α := ℚ)).mpr ok
    simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_sub h1,Nat.cast_sub h2,
      Nat.cast_pow,Nat.cast_one,Nat.cast_ofNat] using h
  have rem : (↑(∑ p ∈ ps.toFinset, ∑ i ∈ Ioc 0 N, i.factorization p) : ℚ) +
      (above N ps).card + (above (N/2) ps).card ≤ (scalarOmega N : ℚ) := by
    exact_mod_cast exp
  apply src.trans
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (2 : ℚ)^(k+1))
  rw [pow_succ] at w eq ⊢
  linarith only [w,eq,rem]

theorem largeCutoff_of_arithmetic (h : ScalarArithmetic) : LargeCutoff := by
  intro s N r ps nd seg big count has
  obtain ⟨q,_,qr,qn⟩ := has
  have cut : r ≤ N := qr.trans qn
  have lt : N/3 < r := by
    by_contra! small
    have inc : ps.toFinset ⊆ scalarPrimes (N/3) := by
      intro p hp
      obtain ⟨pp,pr⟩ := (seg p).mp (List.mem_toFinset.mp hp)
      exact scalarPrimes_mem.mpr ⟨pp,by omega⟩
    have le := card_le_card inc
    rw [List.toFinset_card_of_nodup nd] at le
    change (scalarPrimes (N/3)).card + 2 ≤ ps.length at count
    omega
  have inc : ps.toFinset ⊆ scalarPrimes N := by
    intro p hp
    obtain ⟨pp,pr⟩ := (seg p).mp (List.mem_toFinset.mp hp)
    exact scalarPrimes_mem.mpr ⟨pp,by omega⟩
  have le := card_le_card inc
  rw [List.toFinset_card_of_nodup nd] at le
  obtain ⟨k,hk,ok⟩ := h N big (count.trans le)
  exact line_shift s N r ps k nd seg big cut lt (scalarLine_mono hk count le ok)

#print ScalarArithmetic
#print axioms scalarLine_mono
#print axioms largeCutoff_of_arithmetic
end Erdos708.IntegralBound.CapShift
