import SmallPrimeMultiplicity

/-!
Discharging the abstract source-product budget from an actual bounded
source set A and a divisor of its product.
-/
namespace Erdos708.SmallPrimeSource
open Finset Erdos708.SmallPrimeMultiplicity

theorem source_product_le_power
    (A : Finset ℕ) (M : ℕ)
    (hA : ∀ a ∈ A, a ≤ M) :
    (∏ a ∈ A, a) ≤ M ^ A.card := by
  classical
  induction A using Finset.induction_on with
  | empty => simp
  | @insert a A ha ih =>
      have haM : a ≤ M := hA a (by simp)
      have ht : ∀ x ∈ A, x ≤ M := by
        intro x hx
        exact hA x (by simp [hx])
      have hr := ih ht
      rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ]
      simpa only [Nat.mul_comm] using Nat.mul_le_mul haM hr

theorem small_prime_exponent_from_source
    (A B : Finset ℕ) (s M D E p k : ℕ)
    (hp : p.Prime) (hE : 0 < E) (hsmall : p*p ≤ M)
    (hA : ∀ a ∈ A, 2 ≤ a ∧ a ≤ M)
    (hAcard : A.card = k + 1)
    (hDdiv : D ∣ ∏ a ∈ A, a)
    (hne : B.Nonempty) (hBcard : B.card = 2*k+1)
    (hBI : B ⊆ Ioc s (s+M))
    (allocated : ℕ → ℕ)
    (hallocpos : ∀ y ∈ B, 0 < allocated y)
    (halloc : ∀ y ∈ B, allocated y ∣ y)
    (hfact : D = p * ∏ y ∈ B, allocated y)
    (hfail : ∀ C : Finset ℕ, C ⊆ Ioc s (s+M) →
      C.card ≤ B.card → ¬ D ∣ ∏ y ∈ C, y)
    (hexact : (∑ y ∈ B, y.factorization p) = E-1) :
    2 ≤ E := by
  have haPos : 0 < ∏ a ∈ A, a :=
    Finset.prod_pos (fun a ha => by
      have h := hA a ha
      omega)
  have hDle : D ≤ ∏ a ∈ A, a :=
    Nat.le_of_dvd haPos hDdiv
  have hprodBound : (∏ a ∈ A, a) ≤ M^(k+1) := by
    simpa only [hAcard] using
      (source_product_le_power A M (fun a ha => (hA a ha).2))
  have hbudget : p * (∏ y ∈ B, allocated y) ≤ M^(k+1) := by
    calc
      p * (∏ y ∈ B, allocated y) = D := hfact.symm
      _ ≤ ∏ a ∈ A, a := hDle
      _ ≤ M^(k+1) := hprodBound
  have hcoverDiv : D ∣ p * (∏ y ∈ B, allocated y) := by
    rw [← hfact]
  exact exponent_at_least_two_of_minimal_failure
    s M D E p k hp hE hsmall B hne hBcard hBI
    allocated hallocpos halloc hcoverDiv hbudget hfail hexact

#print axioms source_product_le_power
#print axioms small_prime_exponent_from_source
end Erdos708.SmallPrimeSource
