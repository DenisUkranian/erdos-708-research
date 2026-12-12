import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-!
One mathematically sound branch update for the bounded cofactor Hall
certificate.  The cumulative pairwise-overlap subtraction used in
verify_cofactor_hall.py is justified by this inclusion-exclusion bound,
uniformly in the starting point of the target interval.
-/
namespace Erdos708.FiniteHallUnion

open Finset

theorem cumulative_pairwise_intersection
    {Label Site : Type*}
    [DecidableEq Label] [DecidableEq Site]
    (S : Finset Label) (bank : Label → Finset Site) (newLabel : Label) :
    ((S.biUnion bank) ∩ bank newLabel).card ≤
      ∑ d ∈ S, (bank d ∩ bank newLabel).card := by
  have sub : (S.biUnion bank) ∩ bank newLabel ⊆
      S.biUnion (fun d => bank d ∩ bank newLabel) := by
    intro x hx
    obtain ⟨hu,hnew⟩ := mem_inter.mp hx
    obtain ⟨d,hd,hbank⟩ := mem_biUnion.mp hu
    exact mem_biUnion.mpr ⟨d,hd,mem_inter.mpr ⟨hbank,hnew⟩⟩
  exact (card_le_card sub).trans (card_biUnion_le)

theorem union_lower_bound_step
    {Label Site : Type*}
    [DecidableEq Label] [DecidableEq Site]
    (S : Finset Label) (bank : Label → Finset Site)
    (newLabel : Label) (oldLower newLower : Nat)
    (overlap : Label → Nat)
    (hOld : oldLower ≤ (S.biUnion bank).card)
    (hNew : newLower ≤ (bank newLabel).card)
    (hPairs : ∀ d ∈ S,
      (bank d ∩ bank newLabel).card ≤ overlap d) :
    max oldLower (max newLower
      (oldLower + newLower - ∑ d ∈ S, overlap d)) ≤
      ((S.biUnion bank) ∪ bank newLabel).card := by
  let U := S.biUnion bank
  let V := bank newLabel
  have h1 : U.card ≤ (U ∪ V).card := card_le_card subset_union_left
  have h2 : V.card ≤ (U ∪ V).card := card_le_card subset_union_right
  have hIntersection := cumulative_pairwise_intersection S bank newLabel
  have hPairsSum :
      (∑ d ∈ S, (bank d ∩ bank newLabel).card) ≤
        ∑ d ∈ S, overlap d := by
    apply sum_le_sum
    intro d hd
    exact hPairs d hd
  have hUnion := card_union_add_card_inter U V
  dsimp only [U,V] at *
  omega

#print axioms cumulative_pairwise_intersection
#print axioms union_lower_bound_step
end Erdos708.FiniteHallUnion
