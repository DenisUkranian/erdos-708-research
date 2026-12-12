import WeightedPrimeBudget
import Mathlib.Tactic

/-!
Automatic common denominator for the log-free weighted prime budget.

The proof constructs the denominator K as the product of all positive
multiplicities e_i.  Hence no preselected lcm or denominator, no
coprimality and no distinctness of prime occurrences is needed.

For every finite list of occurrences (p,e,v),
  product(p^v) <= M, M >= 2, M <= p^e
implies
  sum(v * (K/e)) <= K, where K = product(e).
This is a global and repetition-safe integer form of mu(b) <= 1.
-/
namespace Erdos708.AutomaticPrimeBudget
open Erdos708.WeightedPrimeBudget

structure Occurrence where
  p : ℕ
  e : ℕ
  v : ℕ
  deriving Repr

def commonDenom (xs : List Occurrence) : ℕ :=
  (xs.map (fun t => t.e)).prod

def occurrenceProduct (xs : List Occurrence) : ℕ :=
  (xs.map (fun t => t.p ^ t.v)).prod

private theorem positive_denominator
    (xs : List Occurrence) (h : ∀ t ∈ xs, 0 < t.e) :
    0 < commonDenom xs := by
  induction xs with
  | nil => simp [commonDenom]
  | cons t ts ih =>
      have ht : 0 < t.e := h t (by simp)
      have hrest : ∀ s ∈ ts, 0 < s.e := by
        intro s hs
        exact h s (by simp [hs])
      change 0 < t.e * commonDenom ts
      exact Nat.mul_pos ht (ih hrest)

private theorem each_exponent_divides_denominator
    (xs : List Occurrence) (t : Occurrence) (ht : t ∈ xs) :
    t.e ∣ commonDenom xs := by
  induction xs with
  | nil => simp at ht
  | cons s ss ih =>
      rcases List.mem_cons.mp ht with heq | hmem
      · subst t
        refine ⟨commonDenom ss, ?_⟩
        rfl
      · obtain ⟨u, hu⟩ := ih hmem
        refine ⟨s.e*u, ?_⟩
        change s.e * commonDenom ss = t.e * (s.e*u)
        rw [hu]
        ring

theorem automatic_weight_budget
    (M : ℕ) (xs : List Occurrence)
    (hM : 2 ≤ M)
    (hterms : ∀ t ∈ xs, 0 < t.e ∧ M ≤ t.p^t.e)
    (hproduct : occurrenceProduct xs ≤ M) :
    let K := commonDenom xs
    (xs.map (fun t => (K / t.e) * t.v)).sum ≤ K := by
  let K := commonDenom xs
  let f : Occurrence → Term := fun t =>
    {p := t.p, e := t.e, v := t.v, w := K / t.e}
  have hlist :
      ∀ y ∈ xs.map f, M ≤ y.p^y.e ∧ y.e*y.w=K := by
    intro y hy
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hy
    have hlocal := hterms t ht
    constructor
    · exact hlocal.2
    · change t.e * (K/t.e) = K
      have hdiv : t.e ∣ K :=
        each_exponent_divides_denominator xs t ht
      have hmul : (K/t.e)*t.e=K := Nat.div_mul_cancel hdiv
      simpa only [Nat.mul_comm] using hmul
  have hprod :
      productTerms (xs.map f) = occurrenceProduct xs := by
    simp [productTerms, occurrenceProduct, f, List.map_map, Function.comp_def]
  have hbudget := weighted_sum_le_denominator M K (xs.map f)
    hM (hprod.trans_le hproduct) hlist
  simpa [K, f, costTerms, List.map_map, Function.comp_def] using hbudget

#print axioms positive_denominator
#print axioms each_exponent_divides_denominator
#print axioms automatic_weight_budget
end Erdos708.AutomaticPrimeBudget
