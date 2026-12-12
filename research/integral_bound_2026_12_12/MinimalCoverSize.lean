import DivisorDeficit
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic

/-!
The missing "exactly m sites" step in the minimal-failing-divisor
argument. Every target interval has full prime-power capacity. If
a set B covers T=D/p but fails to cover D, its p-valuation is exactly
one short; a fresh p-multiple outside B must then exist. Hence an
uncoverable D cannot have a T-cover with fewer than m sites.

We leave the global target capacity assumption explicit; it follows
from interval factorial/product supply in the established project.
-/
namespace Erdos708.MinimalCoverSize
open Finset Erdos708.DivisorDeficit

theorem fresh_multiple_from_valuation_deficit
    (I B : Finset ℕ) (p T : ℕ) (hp : p.Prime)
    (hT : 0 < T)
    (hBI : B ⊆ I) (hIpos : ∀ x ∈ I, 0 < x)
    (hTCover : T ∣ ∏ b ∈ B, b)
    (hDmiss : ¬ p*T ∣ ∏ b ∈ B, b)
    (hcapacity : (p*T).factorization p ≤
      ∑ x ∈ I, x.factorization p) :
    ∃ x ∈ I, x ∉ B ∧ p ∣ x := by
  classical
  have hBpos : ∀ x ∈ B, 0 < x := by
    intro x hx
    exact hIpos x (hBI hx)
  have hprodB : 0 < ∏ b ∈ B, b := Finset.prod_pos hBpos
  have heq := exact_one_missing_prime
    p T (p*T) (∏ b ∈ B, b) hp hT.ne' hprodB.ne' rfl hTCover hDmiss
  have hsumB : (∑ b ∈ B, b.factorization p) =
      (p*T).factorization p - 1 := by
    rw [← Nat.factorization_prod_apply (fun b hb => (hBpos b hb).ne')]
    exact heq
  have hEpositive : 0 < (p*T).factorization p := by
    have hpdiv : p^1 ∣ p*T := by
      simpa using (dvd_mul_right p T)
    exact (hp.pow_dvd_iff_le_factorization
      (Nat.mul_pos hp.pos hT).ne').mp hpdiv
  have hstrict : (∑ b ∈ B, b.factorization p) <
      ∑ x ∈ I, x.factorization p := by omega
  by_contra hexists
  have hno : ∀ x ∈ I \ B, ¬p ∣ x := by
    intro x hx hpdiv
    apply hexists
    exact ⟨x,(mem_sdiff.mp hx).1,(mem_sdiff.mp hx).2,hpdiv⟩
  have hzeros : (∑ x ∈ I \ B, x.factorization p) = 0 := by
    apply Finset.sum_eq_zero
    intro x hx
    exact Nat.factorization_eq_zero_of_not_dvd (hno x hx)
  have hunion : B ∪ (I \ B) = I := sup_sdiff_cancel_right hBI
  have hdisj : Disjoint B (I \ B) := disjoint_sdiff_self_right
  have hsame : (∑ x ∈ I, x.factorization p) =
      (∑ x ∈ B, x.factorization p) := by
    rw [← hunion, Finset.sum_union hdisj, hzeros, Nat.add_zero]
  omega

theorem cover_of_smaller_divisor_uses_full_budget
    (I B : Finset ℕ) (p T m : ℕ) (hp : p.Prime)
    (hT : 0 < T)
    (hBI : B ⊆ I) (hIpos : ∀ x ∈ I, 0 < x)
    (hTCover : T ∣ ∏ b ∈ B, b)
    (hcapacity : (p*T).factorization p ≤
      ∑ x ∈ I, x.factorization p)
    (hBcard : B.card ≤ m)
    (hfailure : ∀ C : Finset ℕ, C ⊆ I → C.card ≤ m →
      ¬ p*T ∣ ∏ c ∈ C, c) :
    B.card = m := by
  classical
  by_contra hneq
  have hstrict : B.card < m := by omega
  have hmiss := hfailure B hBI hBcard
  obtain ⟨x,hxI,hxB,hpdiv⟩ :=
    fresh_multiple_from_valuation_deficit I B p T hp hT
      hBI hIpos hTCover hmiss hcapacity
  let C : Finset ℕ := insert x B
  have hCI : C ⊆ I := by
    intro y hy
    rcases mem_insert.mp hy with rfl | hmem
    · exact hxI
    · exact hBI hmem
  have hCcard : C.card ≤ m := by
    dsimp [C]
    rw [Finset.card_insert_of_notMem hxB]
    omega
  have hcover : p*T ∣ ∏ y ∈ C, y := by
    dsimp [C]
    rw [Finset.prod_insert hxB]
    exact Nat.mul_dvd_mul hpdiv hTCover
  exact hfailure C hCI hCcard hcover

#print axioms fresh_multiple_from_valuation_deficit
#print axioms cover_of_smaller_divisor_uses_full_budget
end Erdos708.MinimalCoverSize
