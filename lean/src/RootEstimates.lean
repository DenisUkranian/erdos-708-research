import RootPrivate
import RootFibers

namespace Erdos708.IntegralBound.Root
open Finset Filter
noncomputable section

/-- Sufficient price estimates at a fixed numerical tolerance. -/
structure Estimates (n : ℕ) (A P : Finset ℕ) (z : ℕ → ℝ) (M s k : ℕ) : Prop where
  prime : ∀ p ∈ P, Nat.Prime p
  unit : ∀ p ∈ P, 0 ≤ z p ∧ z p ≤ 1
  localize : ∀ p ∈ P, ∀ j : ℕ, p^j ≤ M → 33/20 < z p * j → M / p^j ≤ k
  few : 2 * (low A P z).card ≤ n
  width : 100 * k ≤ n.sqrt
  budget : 400 * remainder P z M ≤ (n.sqrt : ℝ)
  support : ∀ p ∈ P, p ≤ M
  scaled : Scaled P z
  comparisonGap : 200 * gap P z M s ≤ (n.sqrt : ℝ)
  sieve : ∃ L B, Lists P z M s L B ∧ 400 * (L:ℝ)^2 * gap P z M s ≤ (n.sqrt : ℝ)

theorem incompatible {n M s k : ℕ} {A P : Finset ℕ} {z : ℕ → ℝ}
    (hm : 2401 ≤ M) (hn : 0 < n) (size : A.card = n) (sub : A ⊆ Ioc 0 M)
    (e : Estimates n A P z M s k) : False := by
  have hi := fun p h => (e.unit p h).2
  have cappedBound := comparison P z M s hm e.prime e.support hi e.scaled
  have gainBound := gain_le P z M s hm e.prime e.support hi e.scaled
  obtain ⟨L,B,ls,lb⟩ := e.sieve
  have sieve := sieve_bound P z M s L B e.prime (fun p h => (e.unit p h).1) ls
  have cs := mul_le_mul_of_nonneg_left cappedBound (sq_nonneg (L:ℝ))
  have cnt := row_count A P z M s k sub e.prime e.unit e.localize
  rw [size] at cnt
  let t : ℝ := (n.sqrt : ℝ) / 100
  have nn : 0 ≤ t := by unfold t; positivity
  have small (m : ℕ) (h : 100*m ≤ n.sqrt) : (m:ℝ) ≤ t := by
    have a : 100*(m:ℝ) ≤ (n.sqrt:ℝ) := by exact_mod_cast h
    unfold t
    linarith
  have bases : 100 * (powers P z M).card ≤ n.sqrt := by
    have h := charge_count P z M e.prime (fun p hp => (e.unit p hp).2)
    have q : 100 * ((powers P z M).card:ℝ) ≤ (n.sqrt:ℝ) := by
      linarith [e.budget,Nat.cast_nonneg (α := ℝ) (powers P z M).card]
    exact_mod_cast q
  have bright := (Nat.mul_le_mul_left 100 (card_le_card (lights_subset P z M))).trans bases
  have a := mul_le_mul (small _ bases) (small _ e.width) (by positivity) nn
  have c : 0 ≤ cost P z M s :=
    sum_nonneg fun _ _ => le_min (by norm_num) (le_max_right _ _)
  have b := pow_le_pow_left₀ (mul_nonneg (by norm_num : (0:ℝ) ≤ 10) c)
    (show 10 * cost P z M s ≤ 10*t by unfold t; linarith [e.comparisonGap]) 2
  have g := large_return P z M s e.prime (fun p h => (e.unit p h).1)
  have gp : 0 ≤ gain P z M s := le_trans (by positivity) g
  have d := pow_le_pow_left₀ (by positivity)
    (show ((lights P z M).card:ℝ) + 10/9 * gain P z M s ≤ 3*t by
      have h := small _ bright
      unfold t at *
      linarith [e.comparisonGap,lb]) 2
  have f : 2 * ((low A P z).card:ℝ) ≤ n := by exact_mod_cast e.few
  have sq : (n.sqrt:ℝ)^2 ≤ n := by rw [sq]; exact_mod_cast Nat.sqrt_le n
  have sc : 10000*t^2 ≤ n := by unfold t; linarith
  have np : (0:ℝ) < n := by exact_mod_cast hn
  linarith

/-- Open analytic input. Only first failures in the narrow range are needed. -/
def PriceEstimates : Prop :=
  ∀ᶠ C : ℕ in atTop, ∀ n A M s, Record C n A M s → M < (2*n)^5 →
    ∃ P z k, Estimates n A P z M s k

theorem squareRootLaw_of_estimates (h : PriceEstimates) : SquareRootLaw := by
  by_contra bad
  obtain ⟨C,hC,h5⟩ := (Filter.Eventually.and h (eventually_ge_atTop 49)).exists
  obtain ⟨n,A,M,s,r⟩ := records bad C
  obtain ⟨P,z,k,e⟩ := hC n A M s r (r.narrow (by omega))
  have sub : A ⊆ Ioc 0 M := fun a ha => mem_Ioc.mpr
    ⟨lt_of_lt_of_le (by decide : 0 < 2) (r.bound a ha).1,(r.bound a ha).2⟩
  have b := card_le_card sub
  rw [r.size,Nat.card_Ioc] at b
  have t := (Nat.pow_le_pow_left h5 2).trans r.big.le
  exact incompatible (by omega) r.pos r.size sub e

end
end Erdos708.IntegralBound.Root
