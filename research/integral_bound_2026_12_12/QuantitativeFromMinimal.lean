import QuantitativeMultiplicity
import FactorAllocation
import MinimalSizeFromSource
import SelectedValuation
import MinAllocatedFactor
import SmallPrimeSource

/-!
The entire *integer quantitative* minimal-divisor multiplicity bound,
with factor allocations, exact selected size and selected p-adic
valuation all constructed rather than hypothesized.

Only the existence of a D/p-cover and nonexistence of a D-cover
for the m=2n-1 budget are assumed; divisor-minimality supplies the
former in the global counterexample argument.

No assumption p² ≤ M is needed for the quantitative inequality.
-/
namespace Erdos708.QuantitativeFromMinimal
open Finset Erdos708.FactorAllocation Erdos708.SelectedValuation
open Erdos708.MinAllocatedFactor Erdos708.MinimalSizeFromSource
open Erdos708.SmallPrimeSource Erdos708.QuantitativeMultiplicity
open Erdos708.ForcedReplacement

theorem integer_exponent_bound_of_minimal_failure
    (A B : Finset ℕ) (M start D p k : ℕ)
    (hp : p.Prime)
    (hA : ∀ a ∈ A, 2 ≤ a ∧ a ≤ M)
    (hAcard : A.card = k+1)
    (hDdiv : D ∣ ∏ a ∈ A, a)
    (hPdiv : p ∣ D)
    (hBI : B ⊆ Ioc start (start+M))
    (hBcard : B.card ≤ 2*k+1)
    (hTcover : D/p ∣ ∏ b ∈ B, b)
    (hFailure : ∀ C : Finset ℕ, C ⊆ Ioc start (start+M) →
      C.card ≤ 2*k+1 → ¬D ∣ ∏ c ∈ C, c) :
    M^k < (p*p)^k * (D.factorization p)^(2*k+1) := by
  have hprodApos : 0 < ∏ a ∈ A, a := by
    apply Finset.prod_pos
    intro a ha
    have h := hA a ha
    omega
  have hDpos : 0 < D := by
    by_contra h
    have hz : D = 0 := by omega
    subst D
    have hzero : (∏ a ∈ A, a) = 0 := by simpa using hDdiv
    omega
  have hTpPos : 0 < D/p :=
    Nat.div_pos (Nat.le_of_dvd hDpos hPdiv) hp.pos
  have hDfact : D = p*(D/p) := by
    calc
      D = (D/p)*p := (Nat.div_mul_cancel hPdiv).symm
      _ = p*(D/p) := Nat.mul_comm _ _
  have hEp : 0 < D.factorization p := by
    have hpPow : p^1 ∣ D := by simpa using hPdiv
    exact (hp.pow_dvd_iff_le_factorization hDpos.ne').mp hpPow
  have hBexact : B.card = 2*k+1 :=
    divisor_cover_has_exact_size A B M start D p (2*k+1)
      hp hA hDdiv hPdiv hBI hBcard hTcover hFailure
  have hBnonempty : B.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨w,hw⟩ := hBnonempty
  have hMpos : 0 < M := by
    have hbI := Finset.mem_Ioc.mp (hBI hw)
    omega
  have hBpos : ∀ b ∈ B, 0 < b := by
    intro b hb
    have h := Finset.mem_Ioc.mp (hBI hb)
    omega
  obtain ⟨allocated,halloc,hprod⟩ :=
    allocate_divisor_to_sites B (D/p) hTpPos hTcover
  have hallocpos : ∀ b ∈ B, 0 < allocated b := by
    intro b hb
    exact (halloc b hb).1
  have hallocDvd : ∀ b ∈ B, allocated b ∣ b := by
    intro b hb
    exact (halloc b hb).2
  have hfact : D = p * ∏ b ∈ B, allocated b := by
    rw [hprod]
    exact hDfact
  have hBadB : ¬D ∣ ∏ b ∈ B, b :=
    hFailure B hBI (by omega)
  have hexact : (∑ b ∈ B, b.factorization p) =
      D.factorization p - 1 :=
    exact_prime_deficit B p D hp allocated hBpos
      hallocpos hallocDvd hfact hBadB
  have hFailureB : ∀ C : Finset ℕ, C ⊆ Ioc start (start+M) →
      C.card ≤ B.card → ¬D ∣ ∏ c ∈ C, c := by
    intro C hc hcard
    apply hFailure C hc
    omega
  obtain ⟨b,hb,hmin,hpower⟩ :=
    exists_min_allocated_factor B allocated hBnonempty
  have hSourceBound : (∏ a ∈ A, a) ≤ M^(k+1) := by
    simpa only [hAcard] using source_product_le_power A M
      (fun a ha => (hA a ha).2)
  have hDle : D ≤ ∏ a ∈ A, a :=
    Nat.le_of_dvd hprodApos hDdiv
  have hbudget : p*allocated b^(2*k+1) ≤ M^(k+1) := by
    calc
      p*allocated b^(2*k+1) = p*allocated b^B.card := by rw [hBexact]
      _ ≤ p*(∏ x ∈ B, allocated x) := Nat.mul_le_mul_left p hpower
      _ = D := hfact.symm
      _ ≤ ∏ a ∈ A, a := hDle
      _ ≤ M^(k+1) := hSourceBound
  have hforce : M < (p*allocated b)*(D.factorization p) :=
    forced_integer_product_bound start M D (D.factorization p) p b
      hp hEp B hBI hb allocated (hallocpos b hb)
      hallocDvd (by rw [←hfact]) hFailureB hexact
  exact multiplicity_power_bound M p (allocated b)
    (D.factorization p) k hMpos hbudget (by simpa [Nat.mul_assoc] using hforce)

#print axioms integer_exponent_bound_of_minimal_failure
end Erdos708.QuantitativeFromMinimal
