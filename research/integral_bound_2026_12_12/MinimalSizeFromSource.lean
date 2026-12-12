import FullIntervalCapacity
import WideRangeBridge

/-!
The full cardinality of the minimal D/p covering is forced by the
actual interval-product supply. There is no independent prime-power
capacity assumption and no condition on the shift.

This is the "the D/p-cover must use exactly m sites" step of the
minimal failing divisor lemma, assuming such a cover already exists.
-/
namespace Erdos708.MinimalSizeFromSource
open Finset Erdos708.FullIntervalCapacity

theorem divisor_cover_has_exact_size
    (A B : Finset ℕ) (M start D p m : ℕ)
    (hp : p.Prime)
    (hA : ∀ a ∈ A, 2 ≤ a ∧ a ≤ M)
    (hDdiv : D ∣ ∏ a ∈ A, a)
    (hPdiv : p ∣ D)
    (hBsub : B ⊆ Ioc start (start+M))
    (hBsize : B.card ≤ m)
    (hTcover : D/p ∣ ∏ b ∈ B, b)
    (hFailure : ∀ C : Finset ℕ, C ⊆ Ioc start (start+M) →
      C.card ≤ m → ¬ D ∣ ∏ c ∈ C, c) :
    B.card = m := by
  have hAprod : 0 < ∏ a ∈ A, a := by
    apply Finset.prod_pos
    intro a ha
    have h := hA a ha
    omega
  have hDpos : 0 < D := by
    by_contra hz
    have hzD : D = 0 := by omega
    subst D
    have hzero : (∏ a ∈ A, a) = 0 := by simpa using hDdiv
    omega
  have hTpos : 0 < D/p :=
    Nat.div_pos (Nat.le_of_dvd hDpos hPdiv) hp.pos
  have hDfact : D = p * (D/p) := by
    calc
      D = (D/p)*p := (Nat.div_mul_cancel hPdiv).symm
      _ = p*(D/p) := Nat.mul_comm _ _
  have hIpos : ∀ x ∈ Ioc start (start+M), 0 < x := by
    intro x hx
    have hm := Finset.mem_Ioc.mp hx
    omega
  have hFullA : (∏ a ∈ A, a) ∣
      ∏ x ∈ Ioc start (start+M), x :=
    Erdos708.IntegralBound.full_supply_finset A M start hA
  have hFullD : D ∣ ∏ x ∈ Ioc start (start+M), x :=
    Nat.dvd_trans hDdiv hFullA
  have hFull : p*(D/p) ∣ ∏ x ∈ Ioc start (start+M), x := by
    rw [←hDfact]
    exact hFullD
  have hFail : ∀ C : Finset ℕ, C ⊆ Ioc start (start+M) →
      C.card ≤ m → ¬ p*(D/p) ∣ ∏ c ∈ C, c := by
    intro C hCI hcard
    rw [←hDfact]
    exact hFailure C hCI hcard
  exact smaller_divisor_cover_uses_exact_budget
    (Ioc start (start+M)) B p (D/p) m hp hTpos
    hBsub hIpos hTcover hFull hBsize hFail

#print axioms divisor_cover_has_exact_size
end Erdos708.MinimalSizeFromSource
