import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-!
A shift-uniform Hall certificate with two reserved sites.

This lemma is the precise abstract interface between the bounded-M
cofactor-count certificate and an injection of its hard-row requests
into an arbitrary interval, avoiding both anchor sites. Unlike the
Python verifier, the finite numerical certificate itself is NOT
supplied by this module.
-/
namespace Erdos708.FiniteCofactorHall
open Finset

theorem match_avoiding_two_anchors
    {Request Site Label : Type*}
    [DecidableEq Request] [DecidableEq Site] [DecidableEq Label]
    (rows : Finset Request) (label : Request → Label)
    (bank : Label → Finset Site) (demand : Label → Nat)
    (anchors : Finset Site)
    (hanchors : anchors.card ≤ 2)
    (row_budget : ∀ E : Finset Request, E ⊆ rows →
      E.card ≤ ∑ d ∈ E.image label, demand d)
    (uniform_certificate : ∀ D : Finset Label,
      D.Nonempty → D ⊆ rows.image label →
        2 + ∑ d ∈ D, demand d ≤ (D.biUnion bank).card) :
    ∃ place : {r // r ∈ rows} → Site, Function.Injective place ∧
      ∀ r, place r ∈ bank (label r.val) \ anchors := by
  classical
  let candidates (r : {r // r ∈ rows}) : Finset Site :=
    bank (label r.val) \ anchors
  have hall : ∀ S : Finset {r // r ∈ rows},
      S.card ≤ (S.biUnion candidates).card := by
    intro S
    by_cases he : S = ∅
    · simp [he]
    · let E : Finset Request := S.image Subtype.val
      let D : Finset Label := E.image label
      have hE : E ⊆ rows := by
        intro r hr
        obtain ⟨x, hx, rfl⟩ := mem_image.mp hr
        exact x.property
      have hEcard : E.card = S.card := by
        exact card_image_of_injective _ Subtype.val_injective
      have hD : D ⊆ rows.image label := by
        intro d hd
        obtain ⟨e,he,rfl⟩ := mem_image.mp hd
        exact mem_image.mpr ⟨e,hE he,rfl⟩
      have hDne : D.Nonempty := by
        have hSn : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr he
        obtain ⟨r,hr⟩ := hSn
        refine ⟨label r.val, ?_⟩
        exact mem_image.mpr ⟨r.val, mem_image.mpr ⟨r,hr,rfl⟩,rfl⟩
      have hsource : (D.biUnion bank).card ≤
          anchors.card + (S.biUnion candidates).card := by
        have inclusion : D.biUnion bank ⊆ anchors ∪ S.biUnion candidates := by
          intro x hx
          obtain ⟨d, hd, hb⟩ := mem_biUnion.mp hx
          by_cases ha : x ∈ anchors
          · exact mem_union.mpr (Or.inl ha)
          · obtain ⟨e, heD, hde⟩ := mem_image.mp hd
            obtain ⟨r, hr, hre⟩ := mem_image.mp heD
            have hlabel : label r.val = d := by
              simpa [hre] using hde
            apply mem_union.mpr
            right
            apply mem_biUnion.mpr
            refine ⟨r,hr,?_⟩
            exact mem_sdiff.mpr ⟨by simpa [candidates,hlabel] using hb,ha⟩
        calc
          (D.biUnion bank).card ≤ (anchors ∪ S.biUnion candidates).card :=
            card_le_card inclusion
          _ ≤ anchors.card + (S.biUnion candidates).card :=
            card_union_le _ _
      have hc := uniform_certificate D hDne hD
      have hr := row_budget E hE
      rw [hEcard] at hr
      have hbudget : S.card ≤ (∑ d ∈ D, demand d) := by
        simpa only [D] using hr
      omega
  obtain ⟨place, hInjective, hCandidate⟩ :=
    (Finset.all_card_le_biUnion_card_iff_existsInjective' candidates).mp hall
  exact ⟨place, hInjective, hCandidate⟩


/-- The cofactor request-budget hypothesis follows from per-label counts.
The source rows can share a cofactor label, and that multiplicity is
accounted for by the cardinality of each label fiber. -/
theorem row_budget_of_fiber_caps
    {Request Label : Type*} [DecidableEq Request] [DecidableEq Label]
    (rows : Finset Request) (label : Request → Label) (demand : Label → Nat)
    (hc : ∀ d ∈ rows.image label,
       (rows.filter (fun r => label r = d)).card ≤ demand d) :
    ∀ E : Finset Request, E ⊆ rows →
       E.card ≤ ∑ d ∈ E.image label, demand d := by
  classical
  intro E hE
  have hm : ∀ r ∈ E, label r ∈ E.image label := by
    intro r hr
    exact mem_image_of_mem label hr
  have hfiber : E.card = ∑ d ∈ E.image label,
      (E.filter (fun r => label r = d)).card := by
    exact card_eq_sum_card_fiberwise hm
  calc
    E.card = ∑ d ∈ E.image label, (E.filter (fun r => label r = d)).card :=
      hfiber
    _ ≤ ∑ d ∈ E.image label, demand d := by
      apply sum_le_sum
      intro d hd
      have hdrow : d ∈ rows.image label := by
        obtain ⟨r,hr,heq⟩ := mem_image.mp hd
        exact mem_image.mpr ⟨r,hE hr,heq⟩
      exact (card_le_card (filter_subset_filter _ hE)).trans (hc d hdrow)

/-- A single uniform certificate for divisor-label sets and the actual
per-label source counts imply an anchor-avoiding Hall matching. -/
theorem match_from_fiber_counts
    {Request Site Label : Type*}
    [DecidableEq Request] [DecidableEq Site] [DecidableEq Label]
    (rows : Finset Request) (label : Request → Label)
    (bank : Label → Finset Site) (demand : Label → Nat)
    (anchors : Finset Site)
    (hanchors : anchors.card ≤ 2)
    (hc : ∀ d ∈ rows.image label,
       (rows.filter (fun r => label r = d)).card ≤ demand d)
    (uniform_certificate : ∀ D : Finset Label,
      D.Nonempty → D ⊆ rows.image label →
        2 + ∑ d ∈ D, demand d ≤ (D.biUnion bank).card) :
    ∃ place : {r // r ∈ rows} → Site, Function.Injective place ∧
      ∀ r, place r ∈ bank (label r.val) \ anchors := by
  exact match_avoiding_two_anchors rows label bank demand anchors
    hanchors (row_budget_of_fiber_caps rows label demand hc) uniform_certificate

#print axioms row_budget_of_fiber_caps
#print axioms match_from_fiber_counts

#print axioms match_avoiding_two_anchors
end Erdos708.FiniteCofactorHall
