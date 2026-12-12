import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-!
Factor allocation for an arbitrary divisor of the selected-site product.

Given T > 0 and T | product(B), construct positive factors allocated(b)
such that allocated(b) | b at every selected site and
product(allocated) = T. This is unconditional and uses no factorization
or prime-dependent hypotheses. The proof uses gcd cancellation.
-/
namespace Erdos708.FactorAllocation
open Finset

theorem allocate_divisor_to_sites
    (B : Finset ℕ) (T : ℕ) (hT : 0 < T)
    (hdiv : T ∣ ∏ b ∈ B, b) :
    ∃ allocated : ℕ → ℕ,
      (∀ b ∈ B, 0 < allocated b ∧ allocated b ∣ b) ∧
      (∏ b ∈ B, allocated b) = T := by
  classical
  induction B using Finset.induction_on generalizing T with
  | empty =>
      have ht1 : T = 1 := Nat.dvd_one.mp (by simpa using hdiv)
      refine ⟨fun _ => 1, ?_, ?_⟩
      · intro b hb
        simp at hb
      · simp [ht1]
  | @insert b S hb ih =>
      have hsrc : T ∣ b * (∏ x ∈ S, x) := by
        simpa only [Finset.prod_insert hb] using hdiv
      let g := T.gcd b
      have hgT : g ∣ T := Nat.gcd_dvd_left T b
      have hgB : g ∣ b := Nat.gcd_dvd_right T b
      have hgPos : 0 < g := Nat.gcd_pos_of_pos_left b hT
      let t := T / g
      have htPos : 0 < t :=
        Nat.div_pos (Nat.le_of_dvd hT hgT) hgPos
      have hTsplit : T = g * t := by
        calc
          T = (T / g) * g := (Nat.div_mul_cancel hgT).symm
          _ = g * t := by simp [t, Nat.mul_comm]
      have hbsplit : b = g * (b / g) := by
        calc
          b = (b / g) * g := (Nat.div_mul_cancel hgB).symm
          _ = g * (b / g) := Nat.mul_comm _ _
      have htrim : t ∣ (b / g) * (∏ x ∈ S, x) := by
        have h : g * t ∣ g * ((b / g) * (∏ x ∈ S, x)) := by
          calc
            g * t = T := hTsplit.symm
            _ ∣ b * (∏ x ∈ S, x) := hsrc
            _ = g * ((b / g) * (∏ x ∈ S, x)) := by
              conv_lhs => rw [hbsplit]
              ring
        exact (Nat.mul_dvd_mul_iff_left hgPos).mp h
      have hcoprime : t.Coprime (b / g) := by
        dsimp [t, g]
        exact Nat.coprime_div_gcd_div_gcd hgPos
      have hrest : t ∣ ∏ x ∈ S, x := by
        apply hcoprime.dvd_of_dvd_mul_right
        simpa only [Nat.mul_comm (b/g) (∏ x ∈ S, x)] using htrim
      obtain ⟨f,hf,hprod⟩ := ih t htPos hrest
      let allocated : ℕ → ℕ := fun x => if x = b then g else f x
      have hS : ∀ x ∈ S, allocated x = f x := by
        intro x hx
        have hne : x ≠ b := by
          intro he
          subst x
          exact hb hx
        simp [allocated, hne]
      refine ⟨allocated, ?_, ?_⟩
      · intro x hx
        rcases Finset.mem_insert.mp hx with heq | hxS
        · have hxb : x = b := heq
          subst x
          simpa [allocated] using (show 0 < g ∧ g ∣ b from ⟨hgPos,hgB⟩)
        · rw [hS x hxS]
          exact hf x hxS
      · have heq : (∏ x ∈ S, allocated x) = ∏ x ∈ S, f x := by
          apply Finset.prod_congr rfl
          intro x hx
          exact hS x hx
        rw [Finset.prod_insert hb, heq, hprod]
        change (if b = b then g else f b) * t = T
        simpa using hTsplit.symm

#print axioms allocate_divisor_to_sites
end Erdos708.FactorAllocation
