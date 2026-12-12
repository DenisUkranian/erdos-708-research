import MinimalCoverSize

/-!
Removing the prime-capacity hypothesis from the "m sites" lemma:
if D=p*T divides the full target product, then its p-valuation is
automatically supplied by all sites of the target.  No analytic
assumption or interval shift restriction is introduced.
-/
namespace Erdos708.FullIntervalCapacity
open Finset Erdos708.MinimalCoverSize

theorem prime_capacity_of_product_divisibility
    (I : Finset ℕ) (D p : ℕ)
    (hD : 0 < D)
    (hIpos : ∀ x ∈ I, 0 < x)
    (hfull : D ∣ ∏ x ∈ I, x) :
    D.factorization p ≤ ∑ x ∈ I, x.factorization p := by
  have hProdPos : 0 < ∏ x ∈ I, x := Finset.prod_pos hIpos
  have hf : D.factorization ≤ (∏ x ∈ I, x).factorization :=
    (Nat.factorization_le_iff_dvd hD.ne' hProdPos.ne').mpr hfull
  have hpbound : D.factorization p ≤ (∏ x ∈ I, x).factorization p := hf p
  simpa only [Nat.factorization_prod_apply (fun x hx => (hIpos x hx).ne')]
    using hpbound

theorem smaller_divisor_cover_uses_exact_budget
    (I B : Finset ℕ) (p T m : ℕ) (hp : p.Prime)
    (hT : 0 < T)
    (hBI : B ⊆ I) (hIpos : ∀ x ∈ I, 0 < x)
    (hTcover : T ∣ ∏ b ∈ B, b)
    (hFull : p*T ∣ ∏ x ∈ I, x)
    (hBcard : B.card ≤ m)
    (hFailure : ∀ C : Finset ℕ, C ⊆ I → C.card ≤ m →
      ¬ p*T ∣ ∏ c ∈ C, c) :
    B.card = m := by
  have hc : (p*T).factorization p ≤ ∑ x ∈ I, x.factorization p :=
    prime_capacity_of_product_divisibility I (p*T) p
      (Nat.mul_pos hp.pos hT) hIpos hFull
  exact cover_of_smaller_divisor_uses_full_budget
    I B p T m hp hT hBI hIpos hTcover hc hBcard hFailure

#print axioms prime_capacity_of_product_divisibility
#print axioms smaller_divisor_cover_uses_exact_budget
end Erdos708.FullIntervalCapacity
