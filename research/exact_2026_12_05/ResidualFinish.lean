import ExactFiniteLifting
import SaturationRepair

namespace Erdos708.SaturationRepair
open Finset ExactFiniteLifting

/-- The executable base case Omega(R) <= slots is valid for any residual R
satisfying P | F*R, even if F is only incidentally a partial multiple of P. -/
theorem finishFromResidual {P R : ℕ} (hP : 0 < P) (hR : R ≠ 0)
    {I C : Finset ℕ} (hC : C ⊆ I)
    (paid : P ∣ (∏ x ∈ C,x)*R) (capacity : P ∣ ∏ x ∈ I,x) :
    ∃ T : Finset ℕ, C ⊆ T ∧ T ⊆ I ∧ T.card ≤ C.card + R.primeFactorsList.length ∧
      P ∣ ∏ x ∈ T,x := by
  classical
  let F := ∏ x ∈ C,x
  let D := P.gcd F
  let E := P/D
  have hDP : D ∣ P := Nat.gcd_dvd_left _ _
  have hDF : D ∣ F := Nat.gcd_dvd_right _ _
  have hDE : D*E = P := Nat.mul_div_cancel' hDP
  have pos := Nat.gcd_pos_of_pos_left F hP
  have pays : P ∣ D*R := dvd_gcd_mul_of_dvd_mul paid
  have heR : E ∣ R := by
    rw [←hDE] at pays
    exact Nat.dvd_of_mul_dvd_mul_left pos pays
  have enz : E ≠ 0 := by
    intro he
    rw [he,mul_zero] at hDE
    exact hP.ne' hDE.symm
  have bound := (Nat.primeFactorsList_sublist_of_dvd heR hR).length_le
  obtain ⟨T,hCT,hTI,hsize,hprod⟩ := prime_unit_finish pos enz hC hDF (hDE.symm ▸ capacity)
  refine ⟨T,hCT,hTI,hsize.trans (Nat.add_le_add_left bound C.card),?_⟩
  rwa [hDE] at hprod

#print axioms finishFromResidual
end Erdos708.SaturationRepair
