import SignedAndFinite
import TwoAnchor

namespace Erdos708.TwoAnchor
open Finset SignedAndFinite

/-- Strict trimmed rank bound with exactly the signed-interval convention of
Erdős–Surányi #708. The two named rows are permitted arbitrary exponents and
arbitrarily many prime divisors. -/
theorem strictOfTrimmedAverageSigned (A : Finset ℕ) (a b : ℕ)
    (hA : ∀ z ∈ A, 2 ≤ z) (ha : a ∈ A) (hb : b ∈ A) (hab : a ≠ b)
    (havg : ∑ z ∈ A \ {a,b}, z.primeFactors.card ≤ 2 * (A \ {a,b}).card) (s : ℤ) :
    ∃ C : Finset ℤ, C ⊆ Ico s (s + (A.sup id : ℕ)) ∧ C.card + 2 ≤ 2*A.card ∧
      (∏ z ∈ A, (z : ℤ)) ∣ (∏ z ∈ C, z) := by
  have hsub : ({a,b} : Finset ℕ) ⊆ A := insert_subset ha (singleton_subset_iff.mpr hb)
  have hn := card_le_card hsub
  simp [hab] at hn
  let k := 2*A.card - 2
  have lift := lift_positive_cover A (k := k) (by dsimp [k]; omega)
  have hpos (m : ℕ) (hm : 1 ≤ m) : ∃ B : Finset ℕ,
      B ⊆ Ico m (m+A.sup id) ∧ B.card ≤ k ∧ (∏ z ∈ A,z) ∣ ∏ z ∈ B,z := by
    have hAM : A ⊆ Ioc 0 (A.sup id) := by
      intro z hz
      exact mem_Ioc.mpr ⟨by have := hA z hz; omega,le_sup (f := id) hz⟩
    obtain ⟨B,hBI,hc,hd⟩ :=
      strictOfTrimmedAverage A a b (m-1) (A.sup id) hAM ha hb hab havg
    refine ⟨B,?_,by dsimp [k]; omega,hd⟩
    intro z hz
    have hh := mem_Ioc.mp (hBI hz)
    exact mem_Ico.mpr ⟨by omega,by omega⟩
  obtain ⟨C,hC,hc,hd⟩ := lift hpos s
  exact ⟨C,hC,by dsimp [k] at hc; omega,hd⟩

#print axioms strictOfTrimmedAverageSigned
end Erdos708.TwoAnchor
