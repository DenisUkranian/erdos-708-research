import WideRangeBridge
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Algebra.BigOperators.Associated

/-! Extending a partial product cover within a finite set of positive sites.
Each missing prime occurrence costs at most one additional site. -/
namespace Erdos708.IntegralBound
open Finset

theorem mul_omega {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (a*b).primeFactorsList.length = a.primeFactorsList.length + b.primeFactorsList.length :=
  ArithmeticFunction.cardFactors_mul ha hb

theorem product_omega {ι : Type} (A : Finset ι) (f : ι → ℕ) (nz : ∀ i ∈ A, f i ≠ 0) :
    (∏ i ∈ A, f i).primeFactorsList.length = ∑ i ∈ A, (f i).primeFactorsList.length := by
  classical
  induction A using Finset.induction_on with
  | empty => simp
  | @insert a A ha ih =>
    have hn := fun i hi => nz i (mem_insert_of_mem hi)
    rw [prod_insert ha, sum_insert ha, mul_omega (nz a (mem_insert_self _ _))
      (prod_ne_zero_iff.mpr hn), ih hn]

private theorem pay_prime (I B : Finset ℕ) (C p : ℕ) (cn : C ≠ 0)
    (hB : B ⊆ I) (pp : p.Prime) (full : C*p ∣ ∏ b ∈ I, b)
    (paid : C ∣ ∏ b ∈ B, b) :
    ∃ T ⊆ I, C*p ∣ (∏ b ∈ T, b) ∧ T.card ≤ B.card + 1 := by
  obtain ⟨t,ht⟩ := paid
  rw [← prod_sdiff hB, ht, Nat.mul_comm _ (C*t), Nat.mul_assoc,
    Nat.mul_dvd_mul_iff_left (Nat.pos_of_ne_zero cn)] at full
  rcases pp.dvd_mul.mp full with paid | rem
  · exact ⟨B, hB, ht.symm ▸ Nat.mul_dvd_mul_left C paid, Nat.le_succ _⟩
  obtain ⟨x,hx,dvd⟩ := (pp.prime.dvd_finsetProd_iff (fun x : ℕ => x)).mp rem
  obtain ⟨hi,nb⟩ := mem_sdiff.mp hx
  refine ⟨insert x B, insert_subset hi hB, ?_, (card_insert_of_notMem nb).le⟩
  rw [prod_insert nb, ht, Nat.mul_comm x]
  exact Nat.mul_dvd_mul (dvd_mul_right C t) dvd

theorem pay_remaining (D C : ℕ) (I B : Finset ℕ) (hpos : ∀ b ∈ I, b ≠ 0)
    (hB : B ⊆ I) (hd : D ∣ ∏ b ∈ I, b) (hc : C ∣ D) (hs : C ∣ ∏ b ∈ B, b) :
    ∃ S ⊆ I, D ∣ (∏ b ∈ S, b) ∧
      S.card + C.primeFactorsList.length ≤ B.card + D.primeFactorsList.length := by
  have dn := ne_zero_of_dvd_ne_zero (prod_ne_zero_iff.mpr hpos) hd
  obtain ⟨x,he⟩ := hc
  induction x using Nat.strong_induction_on generalizing C B with
  | h x ih =>
    by_cases hx : x = 1
    · rw [hx, Nat.mul_one] at he
      subst C
      exact ⟨B,hB,hs,le_rfl⟩
    obtain ⟨p,pp,y,rfl⟩ := Nat.exists_prime_and_dvd hx
    have yn : y ≠ 0 := by intro e; simp [e] at he; exact dn he
    have cn : C ≠ 0 := by intro e; simp [e] at he; exact dn he
    have hy : y < p*y := by
      simpa using Nat.mul_lt_mul_of_pos_right pp.one_lt (Nat.pos_of_ne_zero yn)
    rw [← Nat.mul_assoc] at he
    have cp : C*p ∣ D := ⟨y,he⟩
    obtain ⟨T,ti,pay,ct⟩ := pay_prime I B C p cn hB pp (cp.trans hd) hs
    obtain ⟨S,si,pay',cs⟩ := ih y hy (C*p) T ti pay he
    rw [mul_omega cn pp.ne_zero,
      show p.primeFactorsList.length = 1 from ArithmeticFunction.cardFactors_apply_prime pp] at cs
    exact ⟨S,si,pay',by omega⟩

#print axioms pay_remaining
end Erdos708.IntegralBound
