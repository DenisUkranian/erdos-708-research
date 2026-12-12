import IntervalLevelCover

/-! A label stores a prime and its full exponent in a source row.
Adding the value one allows the same pair count for prime powers. -/
namespace Erdos708.IntegralBound
open Finset

def powerLabels (P : Finset ℕ) (M : ℕ) :=
  (P ×ˢ Icc 1 (Nat.log 2 M)).filter (fun x => x.1^x.2 ≤ M)

theorem power_labels (R : Finset ℕ) (M : ℕ)
    (bound : ∀ a ∈ R, 2 ≤ a ∧ a ≤ M) (rank : ∀ a ∈ R, a.primeFactors.card ≤ 2) :
    R.card ≤ ((powerLabels (R.biUnion Nat.primeFactors) M).card + 1) ^ 2 := by
  let L := powerLabels (R.biUnion Nat.primeFactors) M
  let val := fun x : ℕ × ℕ => x.1 ^ x.2
  let W := insert 1 (L.image val)
  have sub : R ⊆ (W ×ˢ W).image (fun x => x.1 * x.2) := by
    intro a ha
    obtain ⟨lo,hi⟩ := bound a ha
    have nz : a ≠ 0 := by omega
    have label (p : ℕ) (hp : p ∈ a.primeFactors) : p ^ a.factorization p ∈ W := by
      obtain ⟨pr,dvd,_⟩ := Nat.mem_primeFactors.mp hp
      have size : p ^ a.factorization p ≤ M :=
        (Nat.le_of_dvd (Nat.pos_of_ne_zero nz)
          ((pr.pow_dvd_iff_le_factorization nz).mpr le_rfl)).trans hi
      have exp : a.factorization p ≤ Nat.log 2 M :=
        Nat.le_log_of_pow_le (by decide) ((Nat.pow_le_pow_left pr.two_le _).trans size)
      apply mem_insert_of_mem
      refine mem_image.mpr ⟨(p,a.factorization p),?_,rfl⟩
      exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_biUnion.mpr ⟨a,ha,hp⟩,
        mem_Icc.mpr ⟨pr.factorization_pos_of_dvd nz dvd,exp⟩⟩,size⟩
    have prod := Nat.prod_factorization_pow_eq_self nz
    rw [Nat.prod_factorization_eq_prod_primeFactors] at prod
    have cases : a.primeFactors.card = 0 ∨ a.primeFactors.card = 1 ∨
        a.primeFactors.card = 2 := by have := rank a ha; omega
    rcases cases with h|h|h
    · rw [card_eq_zero.mp h,prod_empty] at prod
      omega
    · obtain ⟨p,eq⟩ := card_eq_one.mp h
      rw [eq,prod_singleton] at prod
      exact mem_image.mpr ⟨(p ^ a.factorization p,1),
        mem_product.mpr ⟨label p (by simp [eq]),mem_insert_self _ _⟩,
        (mul_one _).trans prod⟩
    · obtain ⟨p,q,ne,eq⟩ := card_eq_two.mp h
      rw [eq,prod_pair ne] at prod
      exact mem_image.mpr ⟨(p ^ a.factorization p,q ^ a.factorization q),
        mem_product.mpr ⟨label p (by simp [eq]),label q (by simp [eq])⟩,prod⟩
  have size : W.card ≤ L.card + 1 :=
    (card_insert_le _ _).trans (Nat.add_le_add_right card_image_le 1)
  refine (card_le_card sub).trans (card_image_le.trans ?_)
  rw [card_product,pow_two]
  exact Nat.mul_le_mul size size

#print axioms power_labels
end Erdos708.IntegralBound
