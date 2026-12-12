import SmallPrimeFinal

/-!
Minimal-divisor Lemma 2 in its actual proof-application shape.
A divisor-minimal D which cannot be covered in m=2n-1 sites
must have every prime p with p*p <= M occurring at least twice.

No selected D/p-cover is passed as an extra hypothesis: it is obtained
from minimality because D/p is a strictly smaller divisor of D.
All allocations, p-adic exactness, full interval capacity, forced
multiples and the exact size m are derived by the supporting modules.
-/
namespace Erdos708.MinimalPrimeLemma
open Finset Erdos708.SmallPrimeFinal

def CoveredBy (m T : ℕ) (I : Finset ℕ) : Prop :=
  ∃ B : Finset ℕ, B ⊆ I ∧ B.card ≤ m ∧ T ∣ ∏ b ∈ B, b

theorem small_prime_multiplicity_of_minimal_failure
    (A : Finset ℕ) (M start D p k : ℕ)
    (hp : p.Prime) (hsmall : p*p ≤ M)
    (hA : ∀ a ∈ A, 2 ≤ a ∧ a ≤ M)
    (hAcard : A.card = k+1)
    (hDdiv : D ∣ ∏ a ∈ A, a)
    (hPdiv : p ∣ D)
    (hbad : ¬ CoveredBy (2*k+1) D (Ioc start (start+M)))
    (hminimal : ∀ u : ℕ, u < D → u ∣ D →
      CoveredBy (2*k+1) u (Ioc start (start+M))) :
    2 ≤ D.factorization p := by
  have hAprod : 0 < ∏ a ∈ A, a := by
    apply Finset.prod_pos
    intro a ha
    have h := hA a ha
    omega
  have hDpos : 0 < D := by
    by_contra hz
    have hzero : D = 0 := by omega
    subst D
    have he : (∏ a ∈ A, a) = 0 := by simpa using hDdiv
    omega
  have hlt : D/p < D := Nat.div_lt_self hDpos hp.one_lt
  have hDpDiv : D/p ∣ D := by
    refine ⟨p, ?_⟩
    exact (Nat.div_mul_cancel hPdiv).symm
  obtain ⟨B,hBsub,hBcard,hBcover⟩ := hminimal (D/p) hlt hDpDiv
  have hfailing : ∀ C : Finset ℕ, C ⊆ Ioc start (start+M) →
      C.card ≤ 2*k+1 → ¬D ∣ ∏ c ∈ C, c := by
    intro C hc hcard hd
    exact hbad ⟨C,hc,hcard,hd⟩
  exact forced_small_prime_multiplicity A B M start D p k hp hsmall
    hA hAcard hDdiv hPdiv hBsub hBcard hBcover hfailing

#print axioms small_prime_multiplicity_of_minimal_failure
end Erdos708.MinimalPrimeLemma
