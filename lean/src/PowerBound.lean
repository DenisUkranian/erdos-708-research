import PowerLabels
import PowerLog

/-! Count rows with at most two distinct prime factors in terms of
the number of available prime bases. -/
namespace Erdos708.IntegralBound
open Finset

theorem label_bound (P : Finset ℕ) (M n : ℕ) (hM : M < (2*n)^5)
    (hp : ∀ p ∈ P, p.Prime) :
    (powerLabels P M).card ≤ 19*P.card + (2*n).sqrt.sqrt * Nat.log 2 M := by
  let X := P ×ˢ Icc 1 19
  let Y := Icc 1 (2*n).sqrt.sqrt ×ˢ Icc 1 (Nat.log 2 M)
  have sub : powerLabels P M ⊆ X ∪ Y := by
    rintro ⟨p,j⟩ hx
    obtain ⟨h,v⟩ := mem_filter.mp hx
    obtain ⟨ph,jh⟩ := mem_product.mp h
    dsimp at ph jh v
    by_cases small : j ≤ 19
    · exact mem_union_left _ (mem_product.mpr ⟨ph,mem_Icc.mpr ⟨(mem_Icc.mp jh).1,small⟩⟩)
    have pos := (hp p ph).pos
    have w : (p^4)^5 ≤ (2*n)^5 := by
      rw [← pow_mul]
      exact (Nat.pow_le_pow_right pos (by omega : 4*5 ≤ j)).trans (v.trans hM.le)
    have z := (Nat.pow_le_pow_iff_left (by decide : 5 ≠ 0)).mp w
    have le : p ≤ (2*n).sqrt.sqrt := by
      rw [Nat.le_sqrt,Nat.le_sqrt]
      convert z using 1
      ring
    exact mem_union_right _ (mem_product.mpr ⟨mem_Icc.mpr ⟨pos,le⟩,jh⟩)
  have card := (card_le_card sub).trans (card_union_le X Y)
  simp only [X,Y,card_product,Nat.card_Icc,Nat.add_sub_cancel] at card
  simpa [Nat.mul_comm 19] using card

theorem rank_two_few (B P : Finset ℕ) (M n : ℕ) (hn : 256 ≤ n.sqrt)
    (bound : ∀ a ∈ B, 2 ≤ a ∧ a ≤ M) (hM : M < (2*n)^5)
    (hlog : 16*(2*n).sqrt.sqrt * Nat.log 2 M ≤ n.sqrt)
    (rank : ∀ a ∈ B, a.primeFactors.card ≤ 2)
    (sub : B.biUnion Nat.primeFactors ⊆ P) (few : P.card ≤ 4*(n.sqrt/256)) :
    4 * B.card ≤ n := by
  have hp : ∀ p ∈ B.biUnion Nat.primeFactors, p.Prime := by
    intro p ph
    obtain ⟨a,_,ha⟩ := mem_biUnion.mp ph
    exact Nat.prime_of_mem_primeFactors ha
  have small : 2*((powerLabels (B.biUnion Nat.primeFactors) M).card + 1) ≤ n.sqrt := by
    have := label_bound _ M n hM hp
    have := card_le_card sub
    rw [Nat.mul_assoc] at hlog
    omega
  calc
    4*B.card ≤ 4*((powerLabels (B.biUnion Nat.primeFactors) M).card+1)^2 :=
      Nat.mul_le_mul_left 4 (power_labels B M bound rank)
    _ = (2*((powerLabels (B.biUnion Nat.primeFactors) M).card+1))^2 := by ring
    _ ≤ n.sqrt^2 := Nat.pow_le_pow_left small 2
    _ ≤ n := by rw [pow_two]; exact Nat.sqrt_le _

#print axioms rank_two_few
end Erdos708.IntegralBound
