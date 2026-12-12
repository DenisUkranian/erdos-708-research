import WeightedPrimeBudget
import Mathlib.Tactic

/-!
A global row-budget consequence of the log-free weighted factor theorem.

This is a machine-checkable certificate for the all-good-primes case
of manuscript Lemma 9, with repetitions of a prime allowed.

Each occurrence t carries a nonnegative integer charge cost(t). If
  K * cost(t) <= (t.w * t.v) * B
and p_t^e_t >= M, e_t*w_t=K, and the product of the occurrences <= M,
then the *sum of all row charges* is <= B.

The nontrivial accounting inequality is global; no prime-uniqueness
or ad hoc case split is needed. It does NOT establish that every real
row in NarrowBuild satisfies the antecedent.
-/
namespace Erdos708.GlobalRowBudget
open Erdos708.WeightedPrimeBudget

private theorem charge_sum_bound
    (K B : ℕ) (xs : List Term) (charge : Term → ℕ)
    (hlocal : ∀ t ∈ xs, K*charge t ≤ (t.w*t.v)*B) :
    K*(xs.map charge).sum ≤ (xs.map (fun t => t.w*t.v)).sum*B := by
  induction xs with
  | nil => simp
  | cons t ts ih =>
      have ht : K*charge t ≤ (t.w*t.v)*B :=
        hlocal t (by simp)
      have htail : ∀ s ∈ ts, K*charge s ≤ (s.w*s.v)*B := by
        intro s hs
        exact hlocal s (by simp [hs])
      have hrest := ih htail
      simp only [List.map_cons, List.sum_cons]
      calc
        K*(charge t+(ts.map charge).sum) =
            K*charge t + K*(ts.map charge).sum := by ring
        _ ≤ (t.w*t.v)*B + (ts.map (fun s => s.w*s.v)).sum*B :=
          Nat.add_le_add ht hrest
        _ = (t.w*t.v+(ts.map (fun s => s.w*s.v)).sum)*B := by ring

theorem row_charge_with_repetitions
    (M K B : ℕ) (xs : List Term) (charge : Term → ℕ)
    (hM : 2 ≤ M) (hK : 0 < K)
    (hprod : productTerms xs ≤ M)
    (hterm : ∀ t ∈ xs, M ≤ t.p^t.e ∧ t.e*t.w=K)
    (hcharge : ∀ t ∈ xs, K*charge t ≤ (t.w*t.v)*B) :
    (xs.map charge).sum ≤ B := by
  have hweighted : (xs.map (fun t => t.w*t.v)).sum ≤ K :=
    weighted_sum_le_denominator M K xs hM hprod hterm
  have hc := charge_sum_bound K B xs charge hcharge
  have hw := Nat.mul_le_mul_right B hweighted
  have hscaled : K*(xs.map charge).sum ≤ K*B := hc.trans hw
  exact Nat.le_of_mul_le_mul_left hscaled hK

#print axioms charge_sum_bound
#print axioms row_charge_with_repetitions
end Erdos708.GlobalRowBudget
