import ScalarLargeArithmetic

/-! A block certificate for the purely arithmetic part. The test uses
the lower endpoint for the prime cutoff, and the upper endpoint for all
three cumulative counts. Its soundness does not assume any sieve. -/
namespace Erdos708.IntegralBound.CapShift
open Finset

theorem scalarOmega_factorial (N : Nat) :
    scalarOmega N = ∑ p ∈ scalarPrimes N, N.factorial.factorization p := by
  have fact : N.factorial = ∏ i ∈ Ioc 0 N, i := by
    induction N with
    | zero => simp
    | succ n ih =>
      have eq : Ioc 0 (n+1) = insert (n+1) (Ioc 0 n) := by
        ext i
        simp only [mem_Ioc,mem_insert]
        omega
      rw [eq,prod_insert (by simp),Nat.factorial_succ,ih]
  unfold scalarOmega
  rw [fact]
  apply sum_congr rfl
  intro p _
  exact (Nat.factorization_prod_apply (g := fun i : Nat => i)
    (fun i hi => (mem_Ioc.mp hi).1.ne')).symm

theorem scalarPrimes_mono : Monotone scalarPrimes := by
  intro a b h
  exact filter_subset_filter _ (range_mono (Nat.succ_le_succ h))

theorem scalarOmega_mono : Monotone scalarOmega := by
  intro a b h
  unfold scalarOmega
  apply le_trans _ (sum_le_sum_of_subset (scalarPrimes_mono h))
  exact sum_le_sum (fun _ _ => sum_le_sum_of_subset (Ioc_subset_Ioc_right h))

/-- One line at the two endpoints covers the full block. The vacuous
case covers blocks with too few primes for the large-cutoff hypothesis. -/
def scalarBlock (L U k : Nat) : Prop :=
  let b := (scalarPrimes (L/3)).card + 2
  (scalarPrimes U).card < b ∨
    1 ≤ k ∧ scalarOmega U + ((k+2)*b + (2^(k+1)-1)*((scalarPrimes U).card-b)) +
      (2^k-1)*((scalarPrimes (U/2)).card-b) ≤ (k+2)*L

theorem scalarBlock_sound {L U k N : Nat} (good : scalarBlock L U k)
    (lo : L ≤ N) (hi : N ≤ U)
    (avail : (scalarPrimes (N/3)).card + 2 ≤ (scalarPrimes N).card) :
    1 ≤ k ∧ scalarLine N ((scalarPrimes (N/3)).card+2) k := by
  have ab : (scalarPrimes (L/3)).card + 2 ≤ (scalarPrimes (N/3)).card + 2 :=
    Nat.add_le_add_right (card_le_card (scalarPrimes_mono (Nat.div_le_div_right lo))) 2
  have n := card_le_card (scalarPrimes_mono hi)
  have half := card_le_card (scalarPrimes_mono (Nat.div_le_div_right (c := 2) hi))
  rcases good with vac | ⟨hk,budget⟩
  · exact ((ab.trans (avail.trans n)).not_gt vac).elim
  refine ⟨hk,scalarLine_mono hk ab avail ?_⟩
  exact le_trans (Nat.add_le_add (Nat.add_le_add (scalarOmega_mono hi)
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right n _)) _))
    (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right half _)))
    (budget.trans (Nat.mul_le_mul_left _ lo))

#print axioms scalarOmega_factorial
#print axioms scalarBlock_sound
end Erdos708.IntegralBound.CapShift
