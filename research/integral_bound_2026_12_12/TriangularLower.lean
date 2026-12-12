import LowerIndependent
import Mathlib.Data.Finset.Sym

/-! The centered construction with the full set of unordered prime
pairs, including squares. A band of k primes supplies k(k+1)/2 sources. -/
namespace Erdos708.IntegralBound

open Finset Erdos708.LowerIndependent

theorem pair_product_injective (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime) :
    Set.InjOn Sym2.mul (↑P.sym2 : Set (Sym2 ℕ)) := by
  intro x hx y hy e
  obtain ⟨⟨p,q⟩,rfl⟩ := Sym2.mk_surjective x
  obtain ⟨⟨r,s⟩,rfl⟩ := Sym2.mk_surjective y
  have pp := hp p (mk_mem_sym2_iff.mp hx).1
  have pr := hp r (mk_mem_sym2_iff.mp hy).1
  have ps := hp s (mk_mem_sym2_iff.mp hy).2
  change p*q = r*s at e
  have d : p ∣ r*s := e ▸ dvd_mul_right p q
  apply Sym2.eq_iff.mpr
  rcases pp.dvd_mul.mp d with h | h
  · have eq := (Nat.prime_dvd_prime_iff_eq pp pr).mp h
    subst r
    exact Or.inl ⟨rfl,Nat.eq_of_mul_eq_mul_left pp.pos e⟩
  · have eq := (Nat.prime_dvd_prime_iff_eq pp ps).mp h
    subst s
    rw [Nat.mul_comm r p] at e
    exact Or.inr ⟨rfl,Nat.eq_of_mul_eq_mul_left pp.pos e⟩

/-- Centered examples for all n at most the k-th triangular number. -/
theorem triangular_lower (n k : ℕ) (hn : 0 < n) (hk : 2*n ≤ k*(k+1)) :
    ∃ A : Finset ℕ, A.card = n ∧ (∀ a ∈ A, 2 ≤ a) ∧
      ∃ s : ℕ, 1 ≤ s ∧ ∀ B : Finset ℕ, B ⊆ Ico s (s+A.sup id) →
        (∏ a ∈ A, a) ∣ (∏ b ∈ B, b) → 2*n+1 ≤ B.card+2*k := by
  obtain ⟨P,hPk,hPrime,hNarrow⟩ := narrow_prime_family k
  have enough : n ≤ (P.sym2.image Sym2.mul).card := by
    rw [card_image_of_injOn (pair_product_injective P hPrime),card_sym2,hPk,
      Nat.choose_two_right,Nat.add_sub_cancel,Nat.mul_comm (k+1)]
    omega
  obtain ⟨A,hA,hAc⟩ := exists_subset_card_eq enough
  have source (a : ℕ) (ha : a ∈ A) : ∃ p ∈ P, ∃ q ∈ P, a = p*q := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp (hA ha)
    obtain ⟨⟨p,q⟩,rfl⟩ := Sym2.mk_surjective x
    exact ⟨p,(mk_mem_sym2_iff.mp hx).1,q,(mk_mem_sym2_iff.mp hx).2,rfl⟩
  have diameter (p : ℕ) (hp : p ∈ P) (q : ℕ) (hq : q ∈ P) : A.sup id < 2*(p*q) := by
    have hpos := Nat.mul_pos (hPrime p hp).pos (hPrime q hq).pos
    have bound : A.sup id ≤ 2*(p*q)-1 := by
      apply Finset.sup_le
      intro a ha
      obtain ⟨u,hu,v,hv,rfl⟩ := source a ha
      have hm := Nat.mul_le_mul (hNarrow u hu p hp) (hNarrow v hv q hq)
      exact Nat.le_sub_one_of_lt (show u*v < 2*(p*q) by nlinarith)
    omega
  obtain ⟨s,hs,lo,lower⟩ := lower_from_centered_source P A n hn hAc hPrime source diameter
  rw [hPk] at lower
  exact ⟨A,hAc,lo,s,hs,lower⟩

#print axioms triangular_lower
end Erdos708.IntegralBound
