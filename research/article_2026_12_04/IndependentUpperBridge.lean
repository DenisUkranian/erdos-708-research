import BoxRounding
import IndependentRestoration
import BinomialSparse

namespace Erdos708.IndependentUpperBridge
open Finset IndependentRounding IndependentRestoration BinomialSparse

/-- The support-restricted valuation constraints suffice. The extra unit in the
rounding bound pays for preserving the fractional cost as an additional moment. -/
theorem round_core (A I P : Finset ℕ)
    (positiveSource : ∀ a ∈ A, a ≠ 0) (positiveTarget : ∀ b ∈ I, b ≠ 0)
    (support : ∀ a ∈ A, a.primeFactors ⊆ P)
    (y : I → ℝ) (box : ∀ i, 0 ≤ y i ∧ y i ≤ 1)
    (fractional : ∀ p ∈ P, (∑ a ∈ A, (a.factorization p : ℝ)) ≤
      ∑ b : I, y b * ((b:ℕ).factorization p : ℝ)) :
    ∃ B ⊆ I, (B.card:ℝ) ≤ (∑ b : I, y b) + P.card + 1 ∧
      (∏ a ∈ A,a) ∣ ∏ b ∈ B,b := by
  classical
  let V : P → I → ℝ := fun p b => (b:ℕ).factorization p
  obtain ⟨S,sCost,sPay⟩ := IndependentRounding.cover V y box (fun p b => by dsimp [V]; positivity)
  let B := S.image (fun b : I => b.val)
  have bI : B ⊆ I := by
    intro b hb
    obtain ⟨i,_,rfl⟩ := mem_image.mp hb
    exact i.property
  have sameSize : B.card = S.card := card_image_of_injective S Subtype.val_injective
  have feas : (∏ a ∈ A,a) ∣ ∏ b ∈ B,b := by
    apply (Nat.factorization_le_iff_dvd (prod_ne_zero_iff.mpr positiveSource)
      (prod_ne_zero_iff.mpr (fun b hb => positiveTarget b (bI hb)))).mp
    intro p
    rw [Nat.factorization_prod_apply positiveSource,
      Nat.factorization_prod_apply (fun b hb => positiveTarget b (bI hb))]
    by_cases hp : p ∈ P
    · have cov := (fractional p hp).trans (sPay ⟨p,hp⟩)
      change (∑ a ∈ A, (a.factorization p : ℝ)) ≤ ∑ b ∈ S, ((b:ℕ).factorization p : ℝ) at cov
      rw [show ∑ b ∈ B, b.factorization p = ∑ b ∈ S, (b:ℕ).factorization p from
        sum_image Subtype.val_injective.injOn]
      exact_mod_cast cov
    · have van (a : ℕ) (ha : a ∈ A) : a.factorization p = 0 := by
        exact Finsupp.notMem_support_iff.mp (fun h => hp (support a ha (by
          rw [←Nat.support_factorization]; exact h)))
      rw [sum_eq_zero van]
      positivity
  exact ⟨B,bI,by simpa only [sameSize,Fintype.card_coe] using sCost,feas⟩

/-- The exact sparse finishing step for the natural interval statement. The
only fractional premise concerns source rows supported on primes through 4n. -/
theorem cover_from_small_prime_fractional {A : Finset ℕ} {s M : ℕ} (δ : ℝ)
    (hA : A ⊆ Ioc 0 M) (hδ : 0 ≤ δ) (smallδ : δ ≤ 1 / 2)
    (roundBudget : ((primesTo (4*A.card)).card:ℝ) + 1 ≤ δ*A.card)
    (coreFractional :
      let P := primesTo (4*A.card)
      let G := A.filter (fun a => a.primeFactors ⊆ P)
      let I := Ioc s (s+M)
      ∃ y : I → ℝ, (∀ b, 0 ≤ y b ∧ y b ≤ 1) ∧
        (∀ p ∈ P, (∑ a ∈ G, (a.factorization p:ℝ)) ≤ ∑ b : I, y b * ((b:ℕ).factorization p:ℝ)) ∧
        ∑ b : I, y b ≤ (2+δ)*G.card) :
    ∃ B ⊆ Ioc s (s+M), (B.card:ℝ) ≤ (2+2*δ)*A.card ∧ (∏ a ∈ A,a) ∣ ∏ b ∈ B,b := by
  classical
  let P := primesTo (4*A.card)
  let G := A.filter (fun a => a.primeFactors ⊆ P)
  let I := Ioc s (s+M)
  obtain ⟨y,yBox,yPay,yCost⟩ := coreFractional
  have Gsub : G ⊆ A := filter_subset _ _
  have Gpos (a : ℕ) (ha : a ∈ G) : a ≠ 0 := (mem_Ioc.mp (hA (Gsub ha))).1.ne'
  have Ipos (b : ℕ) (hb : b ∈ I) : b ≠ 0 := (Nat.zero_le s |>.trans_lt (mem_Ioc.mp hb).1).ne'
  have GSupp (a : ℕ) (ha : a ∈ G) : a.primeFactors ⊆ P := (mem_filter.mp ha).2
  obtain ⟨S,sI,sCost,sPay⟩ := round_core G I P Gpos Ipos GSupp y yBox yPay
  have part : ((A \ G).card:ℝ) + G.card = A.card := by exact_mod_cast card_sdiff_add_card_eq_card Gsub
  have gLe : (G.card:ℝ) ≤ A.card := by exact_mod_cast card_le_card Gsub
  have roughBudget : S.card + (A \ G).card ≤ 4*A.card := by
    have rr : (S.card:ℝ) + (A \ G).card ≤ 4*A.card := by
      nlinarith only [part,gLe,sCost,yCost,roundBudget,
        mul_le_mul_of_nonneg_left gLe (show 0≤1+δ by linarith),
        mul_le_mul_of_nonneg_right smallδ (show (0:ℝ)≤A.card by positivity)]
    exact_mod_cast rr
  have large (a : ℕ) (ha : a ∈ A \ G) : ∃ p, p.Prime ∧ p ∣ a ∧ S.card+(A \ G).card ≤ p := by
    have bad : ¬(a.primeFactors ⊆ P) := fun h => (mem_sdiff.mp ha).2
      (mem_filter.mpr ⟨(mem_sdiff.mp ha).1,h⟩)
    obtain ⟨p,hap,hp⟩ := Finset.not_subset.mp bad
    obtain ⟨prime,dvd,_⟩ := Nat.mem_primeFactors.mp hap
    have gt : 4*A.card < p := lt_of_not_ge (fun h => hp (mem_filter.mpr
      ⟨mem_Icc.mpr ⟨prime.one_le,h⟩,prime⟩))
    exact ⟨p,prime,dvd,roughBudget.trans gt.le⟩
  obtain ⟨B,bI,_,bCost,bPay⟩ := peel_to_core hA Gsub sI sPay large
  have bCostR : (B.card:ℝ) ≤ S.card + 2*(A \ G).card := by exact_mod_cast bCost
  exact ⟨B,bI,by nlinarith only [bCostR,sCost,yCost,roundBudget,part,
    mul_le_mul_of_nonneg_left gLe hδ],bPay⟩

/-- Uniform sparse fractional input on a specified range of source sizes and lengths. -/
def SmallPrimeSparseFractionalOn (region : ℕ → ℕ → Prop) : Prop :=
  ∀ δ > (0:ℝ), ∃ ρ > (0:ℝ), ∃ N : ℕ, ∀ (A : Finset ℕ) (M s : ℕ),
    A ⊆ Ioc 0 M → N ≤ A.card → (A.card:ℝ) ≤ ρ*M → region A.card M →
    let P := primesTo (4*A.card)
    let G := A.filter (fun a => a.primeFactors ⊆ P)
    let I := Ioc s (s+M)
    ∃ y : I → ℝ, (∀ b, 0 ≤ y b ∧ y b ≤ 1) ∧
      (∀ p ∈ P, (∑ a ∈ G, (a.factorization p:ℝ)) ≤ ∑ b : I, y b * ((b:ℕ).factorization p:ℝ)) ∧
      ∑ b : I, y b ≤ (2+δ)*G.card

/-- The sparse integer upper bound on the range of the fractional estimate. -/
theorem sparse_upper_from_fractional_on {region : ℕ → ℕ → Prop}
    (fractional : SmallPrimeSparseFractionalOn region) :
    ∀ ε > (0:ℝ), ∃ ρ > (0:ℝ), ∃ N : ℕ, ∀ (A : Finset ℕ) (M s : ℕ),
      A ⊆ Ioc 0 M → N ≤ A.card → (A.card:ℝ) ≤ ρ*M → region A.card M →
      ∃ B ⊆ Ioc s (s+M), (B.card:ℝ) ≤ (2+ε)*A.card ∧ (∏ a ∈ A,a) ∣ ∏ b ∈ B,b := by
  intro ε ep
  let δ := min (1/2) (ε/2)
  have dp : 0 < δ := lt_min (by norm_num) (by positivity)
  obtain ⟨ρ,rp,N,frac⟩ := fractional δ dp
  obtain ⟨N',primes⟩ := small_prime_rows (δ/2) (by positivity)
  refine ⟨ρ,rp,max (max N N') ⌈2/δ⌉₊,?_⟩
  intro A M s hA hN hdense inRegion
  have n1 : N ≤ A.card := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have n2 : N' ≤ A.card := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have n3 : ⌈2/δ⌉₊ ≤ A.card := (le_max_right _ _).trans hN
  have rpCount := primes A.card n2
  have ceilN : 2/δ ≤ (A.card:ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast n3)
  have rounded : ((primesTo (4*A.card)).card:ℝ) + 1 ≤ δ*A.card := by
    linarith only [(div_le_iff₀ dp).mp ceilN,rpCount]
  obtain ⟨B,bI,bCost,bPay⟩ := cover_from_small_prime_fractional δ hA dp.le
    (min_le_left _ _) rounded (frac A M s hA n1 hdense inRegion)
  have t : 2+2*δ ≤ 2+ε := by linarith only [(min_le_right (1/2:ℝ) (ε/2))]
  exact ⟨B,bI,bCost.trans (mul_le_mul_of_nonneg_right t (Nat.cast_nonneg _)),bPay⟩

/-- Sparse fractional input to be supplied by a separate uniform comparison. -/
def SmallPrimeSparseFractional : Prop :=
  ∀ δ > (0:ℝ), ∃ ρ > (0:ℝ), ∃ N : ℕ, ∀ (A : Finset ℕ) (M s : ℕ),
    A ⊆ Ioc 0 M → N ≤ A.card → (A.card:ℝ) ≤ ρ*M →
    let P := primesTo (4*A.card)
    let G := A.filter (fun a => a.primeFactors ⊆ P)
    let I := Ioc s (s+M)
    ∃ y : I → ℝ, (∀ b, 0 ≤ y b ∧ y b ≤ 1) ∧
      (∀ p ∈ P, (∑ a ∈ G, (a.factorization p:ℝ)) ≤ ∑ b : I, y b * ((b:ℕ).factorization p:ℝ)) ∧
      ∑ b : I, y b ≤ (2+δ)*G.card

/-- The sparse bound with no restriction on source sizes and lengths. -/
theorem sparse_upper_from_fractional (fractional : SmallPrimeSparseFractional) :
    ∀ ε > (0:ℝ), ∃ ρ > (0:ℝ), ∃ N : ℕ, ∀ (A : Finset ℕ) (M s : ℕ),
      A ⊆ Ioc 0 M → N ≤ A.card → (A.card:ℝ) ≤ ρ*M →
      ∃ B ⊆ Ioc s (s+M), (B.card:ℝ) ≤ (2+ε)*A.card ∧ (∏ a ∈ A,a) ∣ ∏ b ∈ B,b := by
  have unrestricted : SmallPrimeSparseFractionalOn (fun _ _ => True) := by
    intro δ hd
    obtain ⟨ρ, hr, N, h⟩ := fractional δ hd
    exact ⟨ρ, hr, N, fun A M s hA hN hρ _ => h A M s hA hN hρ⟩
  intro ε hε
  obtain ⟨ρ, hr, N, h⟩ := sparse_upper_from_fractional_on unrestricted ε hε
  exact ⟨ρ, hr, N, fun A M s hA hN hρ => h A M s hA hN hρ trivial⟩

#print axioms round_core
#print axioms cover_from_small_prime_fractional
#print axioms sparse_upper_from_fractional_on
#print axioms sparse_upper_from_fractional
end Erdos708.IndependentUpperBridge
