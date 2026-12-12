import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic

/-!
A local divisor-deficit certificate for arbitrary natural numbers.

If T divides P, but p*T does not divide P, then the p-valuation of P
is exactly the p-valuation of T.  This is the *one-missing-p* assertion
needed before any factor allocation into the selected positions, and
does not depend on the number or order of those positions.
-/
namespace Erdos708.DivisorDeficit

theorem factorization_exact_of_divides_not_topup
    (p T P : ℕ) (hp : p.Prime)
    (hT : T ≠ 0) (hP : P ≠ 0)
    (hdiv : T ∣ P) (hbad : ¬ p*T ∣ P) :
    P.factorization p = T.factorization p := by
  obtain ⟨u, hu⟩ := hdiv
  have hu0 : u ≠ 0 := by
    intro hz
    have hzero : P = 0 := by simpa [hz] using hu
    exact hP hzero
  have hnot : ¬ p ∣ u := by
    intro hd
    obtain ⟨v, hv⟩ := hd
    apply hbad
    refine ⟨v, ?_⟩
    calc
      P = T * u := hu
      _ = T * (p * v) := by rw [hv]
      _ = (p * T) * v := by ring
  calc
    P.factorization p = (T*u).factorization p := by rw [hu]
    _ = T.factorization p + u.factorization p := by
      rw [Nat.factorization_mul hT hu0]
      rfl
    _ = T.factorization p := by
      rw [Nat.factorization_eq_zero_of_not_dvd hnot]
      omega

theorem exact_one_missing_prime
    (p T D P : ℕ) (hp : p.Prime) (hT : T ≠ 0)
    (hP : P ≠ 0) (hD : D = p*T)
    (hdiv : T ∣ P) (hbad : ¬ D ∣ P) :
    P.factorization p = D.factorization p - 1 := by
  have hnot : ¬ p*T ∣ P := by simpa [hD] using hbad
  have hfactor := factorization_exact_of_divides_not_topup
    p T P hp hT hP hdiv hnot
  have hDfact : D.factorization p = 1 + T.factorization p := by
    rw [hD, Nat.factorization_mul hp.ne_zero hT]
    simp [hp.factorization_self]
  omega

#print axioms factorization_exact_of_divides_not_topup
#print axioms exact_one_missing_prime
end Erdos708.DivisorDeficit
