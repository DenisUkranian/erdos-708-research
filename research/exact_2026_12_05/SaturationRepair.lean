import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic

namespace Erdos708.SaturationRepair
open Finset

/-- If all multiples of d in the target interval were previously selected,
the selected product contains d^q q!, where q=floor(M/d). -/
theorem saturatedFactorial (s M d : ℕ) (hd : 0 < d) (C : Finset ℕ)
    (sat : ∀ x ∈ Ioc s (s+M), d ∣ x → x ∈ C) :
    d^(M/d) * (M/d).factorial ∣ ∏ x ∈ C,x := by
  classical
  let q := M/d
  let u := s/d+1
  let f (i : ℕ) := (u+i)*d
  have inj : Function.Injective f := by
    intro x y hxy
    have h := Nat.eq_of_mul_eq_mul_right hd hxy
    omega
  have hsub : (range q).image f ⊆ C := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    have hiq := mem_range.mp hi
    apply sat _ _ (dvd_mul_left d (u+i))
    apply mem_Ioc.mpr
    constructor
    · exact (Nat.div_lt_iff_lt_mul hd).mp (show s/d < u+i by dsimp [u]; omega)
    · calc
        f i ≤ (s/d+q)*d := Nat.mul_le_mul_right d (by dsimp [u]; omega)
        _ = s/d*d + q*d := Nat.add_mul _ _ _
        _ ≤ s+M := Nat.add_le_add (Nat.div_mul_le_self s d) (Nat.div_mul_le_self M d)
  have hfac : q.factorial ∣ ∏ i ∈ range q, (u+i) := by
    rw [←Nat.ascFactorial_eq_prod_range]
    exact u.factorial_dvd_ascFactorial q
  have hprod : (∏ x ∈ (range q).image f,x) = (∏ i ∈ range q, (u+i)) * d^q := by
    rw [prod_image inj.injOn]
    simp [f,prod_mul_distrib]
  apply dvd_trans _ (prod_dvd_prod_of_subset _ _ id hsub)
  change d^q * q.factorial ∣ ∏ x ∈ (range q).image f,x
  rw [hprod, Nat.mul_comm (d^q)]
  exact mul_dvd_mul hfac (dvd_refl _)

/-- Certificate-friendly replacement of an outstanding divisor when a selected
product is known to have p-adic lower bounds and the target has upper bounds. -/
def reducedResidual (R : ℕ) (D W : ℕ → ℕ) : ℕ :=
  ∏ p ∈ R.primeFactors, p ^ min (R.factorization p) (D p - W p)

theorem reducedResidual_suffices {P F R : ℕ} (hP : P ≠ 0) (hF : F ≠ 0) (hR : R ≠ 0)
    (paid : P ∣ F*R) (D W : ℕ → ℕ)
    (upper : ∀ p ∈ R.primeFactors, P.factorization p ≤ D p)
    (lower : ∀ p ∈ R.primeFactors, W p ≤ F.factorization p) :
    P ∣ F * reducedResidual R D W := by
  classical
  let U := reducedResidual R D W
  have hU : U ≠ 0 := prod_ne_zero_iff.mpr (fun p hp =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero)
  apply (Nat.factorization_le_iff_dvd hP (Nat.mul_ne_zero hF hU)).mp
  intro p
  have haveOld := ((Nat.factorization_le_iff_dvd hP (Nat.mul_ne_zero hF hR)).mpr paid) p
  rw [Nat.factorization_mul hF hR,Finsupp.add_apply] at haveOld
  change P.factorization p ≤ (F*U).factorization p
  rw [Nat.factorization_mul hF hU,Finsupp.add_apply]
  by_cases hp : p ∈ R.primeFactors
  · have hp' := Nat.prime_of_mem_primeFactors hp
    have uk : p ^ min (R.factorization p) (D p - W p) ∣ U :=
      dvd_prod_of_mem _ hp
    have bound := (hp'.pow_dvd_iff_le_factorization hU).mp uk
    have w := lower p hp
    have d := upper p hp
    omega
  · rw [←Nat.support_factorization,Finsupp.mem_support_iff,not_not] at hp
    omega

theorem intervalReduction {P R : ℕ} (hP : P ≠ 0) (hR : R ≠ 0)
    (s M d : ℕ) (hd : 0 < d) (C : Finset ℕ) (hC : C ⊆ Ioc s (s+M))
    (sat : ∀ x ∈ Ioc s (s+M), d ∣ x → x ∈ C)
    (paid : P ∣ (∏ x ∈ C,x)*R) (D : ℕ → ℕ)
    (upper : ∀ p ∈ R.primeFactors, P.factorization p ≤ D p) :
    P ∣ (∏ x ∈ C,x) * reducedResidual R D (fun p =>
      (M/d) * d.factorization p + (M/d).factorial.factorization p) := by
  classical
  let q := M/d
  have hCprod : (∏ x ∈ C,x) ≠ 0 := prod_ne_zero_iff.mpr fun x hx =>
    (Nat.zero_le s |>.trans_lt (mem_Ioc.mp (hC hx)).1).ne'
  apply reducedResidual_suffices hP hCprod hR paid _ _ upper
  intro p _
  have hfrac := saturatedFactorial s M d hd C sat
  have hn₁ : d^q ≠ 0 := pow_ne_zero q hd.ne'
  have hn₂ := Nat.factorial_ne_zero q
  have hb := ((Nat.factorization_le_iff_dvd (Nat.mul_ne_zero hn₁ hn₂) hCprod).mpr hfrac) p
  simpa [q,Nat.factorization_mul hn₁ hn₂,Nat.factorization_pow] using hb

/-- The full repair dichotomy, keeping the source product P fixed. -/
theorem freshOrSaturated {P R : ℕ} (hP : P ≠ 0) (hR : R ≠ 0)
    (s M d : ℕ) (hd : 0 < d) (hdr : d ∣ R)
    (C : Finset ℕ) (hC : C ⊆ Ioc s (s+M))
    (paid : P ∣ (∏ x ∈ C,x)*R) (D : ℕ → ℕ)
    (upper : ∀ p ∈ R.primeFactors, P.factorization p ≤ D p) :
    (∃ x ∈ Ioc s (s+M), x ∉ C ∧ d ∣ x ∧ (insert x C).card = C.card+1 ∧
      P ∣ (∏ z ∈ insert x C,z) * (R/d)) ∨
    (P ∣ (∏ x ∈ C,x) * reducedResidual R D (fun p =>
      (M/d) * d.factorization p + (M/d).factorial.factorization p)) := by
  classical
  by_cases h : ∃ x ∈ Ioc s (s+M), x ∉ C ∧ d ∣ x
  · obtain ⟨x,hx,hnot,hxdiv⟩ := h
    left
    refine ⟨x,hx,hnot,hxdiv,card_insert_of_notMem hnot,?_⟩
    have hdiv : (∏ z ∈ C,z)*d ∣ (∏ z ∈ insert x C,z) := by
      rw [prod_insert hnot,mul_comm x]
      exact mul_dvd_mul (dvd_refl _) hxdiv
    have hmon := mul_dvd_mul hdiv (dvd_refl (R/d))
    rw [mul_assoc, Nat.mul_div_cancel' hdr] at hmon
    exact paid.trans hmon
  · right
    apply intervalReduction hP hR s M d hd C hC _ paid D upper
    intro x hx hdvd
    by_contra hc
    exact h ⟨x,hx,hc,hdvd⟩

#print axioms freshOrSaturated
#print axioms saturatedFactorial
#print axioms reducedResidual_suffices
#print axioms intervalReduction
end Erdos708.SaturationRepair
