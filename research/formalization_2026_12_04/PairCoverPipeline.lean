import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Tactic

namespace Erdos708.PairCoverPipeline

open Finset

/-- Separate Hall conditions produce an assignment injective on each head fiber. -/
theorem headwiseMatching {Request Site Head : Type*} [Finite Request] [DecidableEq Site]
    (head : Request → Head) (candidates : Request → Finset Site)
    (hall : ∀ h (S : Finset {r // head r = h}),
      S.card ≤ (S.biUnion fun r => candidates r.1).card) :
    ∃ place : Request → Site,
      (∀ r, place r ∈ candidates r) ∧
      ∀ r r', head r = head r' → place r = place r' → r = r' := by
  classical
  have hmatch (h : Head) :
      ∃ m : {r // head r = h} → Site,
        Function.Injective m ∧ ∀ r, m r ∈ candidates r.1 :=
    (Finset.all_card_le_biUnion_card_iff_existsInjective' _).mp (hall h)
  choose m injective admissible using hmatch
  refine ⟨fun r => m (head r) ⟨r, rfl⟩, fun r => admissible (head r) ⟨r, rfl⟩, ?_⟩
  intro r r' hh he
  have same (h h' : Head) (e : h = h') (x : Request) (p : head x = h)
      (p' : head x = h') :
      m h ⟨x, p⟩ = m h' ⟨x, p'⟩ := by subst h'; rfl
  exact congrArg Subtype.val (injective (head r) (he.trans (same _ _ hh r' hh.symm rfl).symm))

/-- The number of available positions supplying a given level. -/
def level {Site : Type*} (S : Finset Site) (score : Site → ℕ) (j : ℕ) : ℕ :=
  (S.filter fun s => j ≤ score s).card

private theorem level_mono {Site : Type*} {S T : Finset Site} (h : S ⊆ T)
    (score : Site → ℕ) (j : ℕ) : level S score j ≤ level T score j :=
  card_le_card (filter_subset_filter _ h)

private theorem level_union {Site : Type*} [DecidableEq Site] {S T : Finset Site}
    (h : Disjoint S T) (score : Site → ℕ) (j : ℕ) :
    level (S ∪ T) score j = level S score j + level T score j := by
  unfold level
  rw [filter_union, card_union_of_disjoint]
  exact h.mono (filter_subset _ _) (filter_subset _ _)

/-- Choosing the highest scores pays every level up to the number of requests at once. -/
theorem highestLevels {Site : Type*} [DecidableEq Site]
    (score : Site → ℕ) (m : ℕ) (Pool : Finset Site) :
    ∃ R ⊆ Pool, R.card ≤ m ∧
      ∀ j, level R score j = min m (level Pool score j) := by
  induction m generalizing Pool with
  | zero => exact ⟨∅, empty_subset _, by simp, fun _ => by simp [level]⟩
  | succ m ih =>
      by_cases hp : Pool.Nonempty
      · obtain ⟨s, hs, htop⟩ := Pool.exists_max_image score hp
        obtain ⟨R, hR, hcard, hlevels⟩ := ih (Pool.erase s)
        have hsR : s ∉ R := fun h => (mem_erase.mp (hR h)).1 rfl
        have hdisj : Disjoint ({s} : Finset Site) R :=
          disjoint_singleton_left.mpr hsR
        have hdisjPool : Disjoint ({s} : Finset Site) (Pool.erase s) :=
          disjoint_singleton_left.mpr (notMem_erase _ _)
        have hdecomp : {s} ∪ Pool.erase s = Pool := by
          simp [insert_erase hs]
        refine ⟨{s} ∪ R, union_subset (singleton_subset_iff.mpr hs) (hR.trans (erase_subset _ _)),
          ?_, ?_⟩
        · rw [card_union_of_disjoint hdisj, card_singleton]
          omega
        · intro j
          by_cases hjs : j ≤ score s
          · have h1 : ({s} : Finset Site).filter (fun x => j ≤ score x) = {s} := by
              ext x
              simp only [mem_filter, mem_singleton]
              constructor
              · exact And.left
              · rintro rfl
                exact ⟨rfl, hjs⟩
            have hsingle : level {s} score j = 1 := by simp only [level, h1, card_singleton]
            have hsupply := level_union hdisjPool score j
            rw [hdecomp, hsingle] at hsupply
            rw [level_union hdisj, hsingle, hlevels, hsupply]
            omega
          · have hz : level Pool score j = 0 := by
              unfold level
              apply card_eq_zero.mpr
              apply filter_false_of_mem
              intro x hx hscore
              exact hjs (hscore.trans (htop x hx))
            have hsub : {s} ∪ R ⊆ Pool :=
              union_subset (singleton_subset_iff.mpr hs) (hR.trans (erase_subset _ _))
            have hh := level_mono hsub score j
            rw [hz] at hh ⊢
            omega
      · have he : Pool = ∅ := not_nonempty_iff_eq_empty.mp hp
        subst Pool
        exact ⟨∅, empty_subset _, by simp, fun _ => by simp [level]⟩

/-- Finite level repair across all bases by taking the union of the individual additions. -/
theorem repairLevels {Site Base : Type*} [DecidableEq Site]
    (bases : Finset Base) (I B : Finset Site) (hBI : B ⊆ I)
    (score : Base → Site → ℕ) (demand : Base → ℕ → ℕ) (budget : Base → ℕ)
    (capacity : ∀ p ∈ bases, ∀ j, demand p j ≤ level I (score p) j)
    (deficit : ∀ p ∈ bases, ∀ j, demand p j ≤ level B (score p) j + budget p) :
    ∃ C ⊆ I, B ⊆ C ∧ C.card ≤ B.card + ∑ p ∈ bases, budget p ∧
      ∀ p ∈ bases, ∀ j, demand p j ≤ level C (score p) j := by
  classical
  have hselect (p : Base) := highestLevels (score p) (budget p) (I \ B)
  choose R hR hcard hlevels using hselect
  let added := bases.biUnion R
  have hadded : added ⊆ I \ B := by
    intro x hx
    obtain ⟨p, hp, hxp⟩ := mem_biUnion.mp hx
    exact hR p hxp
  have hC : B ∪ added ⊆ I := union_subset hBI (hadded.trans sdiff_subset)
  refine ⟨B ∪ added, hC, subset_union_left, ?_, ?_⟩
  · calc
      (B ∪ added).card ≤ B.card + added.card := card_union_le _ _
      _ ≤ B.card + ∑ p ∈ bases, budget p := by
        apply Nat.add_le_add_left
        exact card_biUnion_le.trans (sum_le_sum fun p _ => hcard p)
  · intro p hp j
    have inclusion : B ∪ R p ⊆ B ∪ added := by
      apply union_subset_union_right
      intro x hx
      exact mem_biUnion.mpr ⟨p, hp, hx⟩
    apply le_trans _ (level_mono inclusion (score p) j)
    have disj : Disjoint B (I \ B) := disjoint_sdiff_self_right
    have decomp : B ∪ (I \ B) = I := sup_sdiff_cancel_right hBI
    rw [level_union (disj.mono_right (hR p)), hlevels]
    have hc := capacity p hp j
    rw [← decomp, level_union disj] at hc
    have hd := deficit p hp j
    omega

/-- One representative from each nonempty fiber of a finite image. -/
theorem representatives {A B : Type*} [DecidableEq A] [DecidableEq B]
    (S : Finset A) (f : A → B) :
    ∃ T ⊆ S, T.image f = S.image f ∧ Set.InjOn f (T : Set A) := by
  classical
  have select (y : S.image f) : ∃ x ∈ S, f x = y :=
    mem_image.mp y.property
  choose chosen hS hchosen using select
  refine ⟨(S.image f).attach.image chosen, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨y, _, rfl⟩ := mem_image.mp hx
    exact hS y
  · ext y
    constructor
    · intro hy
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
      obtain ⟨z, _, rfl⟩ := mem_image.mp hx
      rw [hchosen]
      exact z.property
    · intro hy
      let z : S.image f := ⟨y, hy⟩
      exact mem_image.mpr ⟨chosen z, mem_image.mpr ⟨z, mem_attach _ _, rfl⟩, hchosen z⟩
  · intro x hx x' hx' he
    obtain ⟨y, _, rfl⟩ := mem_image.mp hx
    obtain ⟨y', _, rfl⟩ := mem_image.mp hx'
    rw [hchosen, hchosen] at he
    exact congrArg chosen (Subtype.ext he)

/-- The number of charges in a family at a specified base and exponent threshold. -/
def chargeCount {Atom Base : Type*} [DecidableEq Base]
    (T : Finset Atom) (base : Atom → Base) (exponent : Atom → ℕ)
    (p : Base) (j : ℕ) : ℕ :=
  (T.filter fun a => base a = p ∧ j ≤ exponent a).card

/-- A set of credited requests converts into an integral level cover. -/
theorem coverFromCredits {Atom Site Base : Type*}
    [DecidableEq Atom] [DecidableEq Base] [DecidableEq Site]
    (bases : Finset Base) (I B : Finset Site) (hBI : B ⊆ I)
    (T paid : Finset Atom) (ht : paid ⊆ T)
    (score : Base → Site → ℕ) (base : Atom → Base) (exponent : Atom → ℕ)
    (capacity : ∀ p ∈ bases, ∀ j, chargeCount T base exponent p j ≤ level I (score p) j)
    (credit : ∀ p ∈ bases, ∀ j, chargeCount paid base exponent p j ≤ level B (score p) j) :
    ∃ C ⊆ I, B ⊆ C ∧ C.card ≤ B.card + (T \ paid).card ∧
      ∀ p ∈ bases, ∀ j, chargeCount T base exponent p j ≤ level C (score p) j := by
  classical
  let allowance (p : Base) := ((T \ paid).filter fun a => base a = p).card
  have deficit (p : Base) (hp : p ∈ bases) (j : ℕ) :
      chargeCount T base exponent p j ≤ level B (score p) j + allowance p := by
    have h₁ : paid ∪ (T \ paid) = T := sup_sdiff_cancel_right ht
    have h₂ : Disjoint paid (T \ paid) := disjoint_sdiff_self_right
    have hh : chargeCount T base exponent p j =
        chargeCount paid base exponent p j + chargeCount (T \ paid) base exponent p j := by
      unfold chargeCount
      have hf := congrArg (fun X : Finset Atom => (X.filter fun x =>
        base x = p ∧ j ≤ exponent x).card) h₁
      change ((paid ∪ (T \ paid)).filter
        (fun x => base x = p ∧ j ≤ exponent x)).card =
        (T.filter (fun x => base x = p ∧ j ≤ exponent x)).card at hf
      rw [filter_union, card_union_of_disjoint] at hf
      · exact hf.symm
      · exact h₂.mono (filter_subset _ _) (filter_subset _ _)
    rw [hh]
    apply Nat.add_le_add (credit p hp j)
    apply card_le_card
    intro x hx
    simp only [mem_filter] at hx ⊢
    exact ⟨hx.1, hx.2.1⟩
  obtain ⟨C, hc, hBC, hcard, hd⟩ := repairLevels bases I B hBI score
    (chargeCount T base exponent) allowance capacity deficit
  refine ⟨C, hc, hBC, hcard.trans (Nat.add_le_add_left ?_ _), hd⟩
  simpa [allowance, sum_card_fiberwise_eq_card_filter] using
    (card_filter_le (s := T \ paid) (p := fun a => base a ∈ bases))

/-- The heads pay one vertex per edge. The least head provides an extra vertex at each site. -/
theorem orientedImageBudget {Request Site : Type*} [DecidableEq Site]
    (R : Finset Request) (place : Request → Site) (tail head : Request → ℕ)
    (ordered : ∀ r ∈ R, tail r < head r)
    (inj : ∀ r ∈ R, ∀ t ∈ R, head r = head t → place r = place t → r = t) :
    (R.image place).card + R.card ≤
      ((R.image fun r => (place r, tail r)) ∪ (R.image fun r => (place r, head r))).card := by
  classical
  let H := R.image fun r => (place r, head r)
  let V := (R.image fun r => (place r, tail r)) ∪ H
  have hH : H.card = R.card := by
    apply card_image_of_injOn
    intro a ha b hb eq
    exact inj a ha b hb (congrArg Prod.snd eq) (congrArg Prod.fst eq)
  have hVH : H ⊆ V := subset_union_right
  have hcover : R.image place ⊆ (V \ H).image Prod.fst := by
    intro x hx
    obtain ⟨r, hr, rfl⟩ := mem_image.mp hx
    let F := R.filter fun t => place t = place r
    have rF : r ∈ F := mem_filter.mpr ⟨hr, rfl⟩
    obtain ⟨u, hu, hmin⟩ := F.exists_min_image head ⟨r, rF⟩
    simp only [F, mem_filter] at hu
    have hvertex : (place r, tail u) ∈ V := by
      apply mem_union.mpr
      left
      exact mem_image.mpr ⟨u, hu.1, Prod.ext hu.2 rfl⟩
    have hfresh : (place r, tail u) ∉ H := by
      intro hmem
      obtain ⟨t, ht, eq⟩ := mem_image.mp hmem
      have htF : t ∈ F := mem_filter.mpr ⟨ht, congrArg Prod.fst eq⟩
      have h₁ := hmin t htF
      have h₂ := ordered u hu.1
      have h₃ := congrArg Prod.snd eq
      dsimp at h₃
      omega
    exact mem_image.mpr ⟨(place r, tail u), mem_sdiff.mpr ⟨hvertex, hfresh⟩, rfl⟩
  have hcount := (card_le_card hcover).trans card_image_le
  rw [card_sdiff_of_subset hVH, hH] at hcount
  have hsubset := card_le_card hVH
  rw [hH] at hsubset
  change (R.image place).card + R.card ≤ V.card
  omega

/-- A headwise placement saves one position per oriented pair in the full level-cover budget. -/
theorem coverFromOrientedPairs {Atom Request Site Base : Type*}
    [DecidableEq Atom] [DecidableEq Base] [DecidableEq Site]
    (T : Finset Atom) (R : Finset Request) (bases : Finset Base) (I : Finset Site)
    (endpoint : Request × Bool → Atom) (place : Request → Site)
    (base : Atom → Base) (exponent weight : Atom → ℕ) (score : Base → Site → ℕ)
    (hEndpoint : Set.InjOn endpoint (R ×ˢ (univ : Finset Bool) : Finset (Request × Bool)))
    (hAvail : ∀ r ∈ R, ∀ b, endpoint (r, b) ∈ T)
    (hPlace : ∀ r ∈ R, place r ∈ I)
    (hExact : ∀ r ∈ R, ∀ b, score (base (endpoint (r, b))) (place r) = exponent (endpoint (r, b)))
    (hWeight : ∀ a b, base a = base b → exponent a = exponent b → weight a = weight b)
    (hOrder : ∀ r ∈ R, weight (endpoint (r, false)) < weight (endpoint (r, true)))
    (hHead : ∀ r ∈ R, ∀ r' ∈ R, weight (endpoint (r, true)) = weight (endpoint (r', true)) →
      place r = place r' → r = r')
    (capacity : ∀ p ∈ bases, ∀ j, chargeCount T base exponent p j ≤ level I (score p) j) :
    ∃ C ⊆ I, C.card ≤ T.card - R.card ∧
      ∀ p ∈ bases, ∀ j, chargeCount T base exponent p j ≤ level C (score p) j := by
  classical
  let X := R ×ˢ (univ : Finset Bool)
  let key (x : Request × Bool) := (place x.1, weight (endpoint x))
  let B := R.image place
  obtain ⟨chosen, hchosen, hkeys, hkeyinj⟩ := representatives X key
  have hvertices : X.image key =
      (R.image fun r => (place r, weight (endpoint (r, false)))) ∪
      (R.image fun r => (place r, weight (endpoint (r, true)))) := by
    ext z
    constructor
    · intro hz
      obtain ⟨⟨r,b⟩, hmem, he⟩ := mem_image.mp hz
      have hr := (mem_product.mp hmem).1
      cases b
      · exact mem_union.mpr (Or.inl (mem_image.mpr ⟨r, hr, he⟩))
      · exact mem_union.mpr (Or.inr (mem_image.mpr ⟨r, hr, he⟩))
    · intro hz
      rcases mem_union.mp hz with hz | hz
      · obtain ⟨r, hr, he⟩ := mem_image.mp hz
        exact mem_image.mpr ⟨(r,false), mem_product.mpr ⟨hr, mem_univ _⟩, he⟩
      · obtain ⟨r, hr, he⟩ := mem_image.mp hz
        exact mem_image.mpr ⟨(r,true), mem_product.mpr ⟨hr, mem_univ _⟩, he⟩
  let paid := chosen.image endpoint
  have hpaid : paid ⊆ T := by
    intro x hx
    obtain ⟨⟨r,b⟩, hr, rfl⟩ := mem_image.mp hx
    exact hAvail r (mem_product.mp (hchosen hr)).1 b
  have hBI : B ⊆ I := by
    intro x hx
    obtain ⟨r, hr, rfl⟩ := mem_image.mp hx
    exact hPlace r hr
  have hbudget : B.card + R.card ≤ paid.card := by
    have h₁ : paid.card = chosen.card := card_image_of_injOn (hEndpoint.mono hchosen)
    have h₂ : (chosen.image key).card = chosen.card := card_image_of_injOn hkeyinj
    rw [h₁, ← h₂, hkeys, hvertices]
    exact orientedImageBudget R place (fun r => weight (endpoint (r, false)))
      (fun r => weight (endpoint (r, true))) hOrder hHead
  have credit (p : Base) (_ : p ∈ bases) (j : ℕ) :
      chargeCount paid base exponent p j ≤ level B (score p) j := by
    let pred (a : Atom) := base a = p ∧ j ≤ exponent a
    let live := chosen.filter fun x => pred (endpoint x)
    have himage : paid.filter pred = live.image endpoint := by
      unfold paid live
      rw [filter_image]
    have hLive : live ⊆ chosen := filter_subset _ _
    unfold chargeCount
    change (paid.filter pred).card ≤ _
    rw [himage, card_image_of_injOn (hEndpoint.mono (hLive.trans hchosen))]
    unfold level
    apply card_le_card_of_injOn (fun x : Request × Bool => place x.1)
    · intro x hx
      have hxp := mem_filter.mp hx
      have hxR := (mem_product.mp (hchosen hxp.1)).1
      apply mem_filter.mpr
      refine ⟨mem_image.mpr ⟨x.1, hxR, rfl⟩, ?_⟩
      rw [← hxp.2.1, hExact x.1 hxR x.2]
      exact hxp.2.2
    · intro x hx y hy he
      have hxp := mem_filter.mp hx
      have hyp := mem_filter.mp hy
      have hxR := (mem_product.mp (hchosen hxp.1)).1
      have hyR := (mem_product.mp (hchosen hyp.1)).1
      have hbase := hxp.2.1.trans hyp.2.1.symm
      change place x.1 = place y.1 at he
      have hex : exponent (endpoint x) = exponent (endpoint y) := by
        calc
          exponent (endpoint x) = score (base (endpoint x)) (place x.1) :=
            (hExact x.1 hxR x.2).symm
          _ = score (base (endpoint y)) (place y.1) := by rw [hbase, he]
          _ = exponent (endpoint y) := hExact y.1 hyR y.2
      exact hkeyinj hxp.1 hyp.1 (Prod.ext he (hWeight _ _ hbase hex))
  obtain ⟨C, hC, _, hcost, hlevels⟩ := coverFromCredits bases I B hBI T paid hpaid
    score base exponent capacity credit
  refine ⟨C, hC, ?_, hlevels⟩
  rw [card_sdiff_of_subset hpaid] at hcost
  have hlimit := card_le_card hpaid
  omega

/-- Hall's inequalities and exact valuation of the matched endpoints give a level cover. -/
theorem coverFromHall {Atom Request Site Base : Type*} [Fintype Request]
    [DecidableEq Atom] [DecidableEq Base] [DecidableEq Site]
    (T : Finset Atom) (bases : Finset Base) (I : Finset Site)
    (endpoint : Request × Bool → Atom) (candidates : Request → Finset Site)
    (base : Atom → Base) (exponent weight : Atom → ℕ) (score : Base → Site → ℕ)
    (hEndpoint : Function.Injective endpoint)
    (hAvail : ∀ r b, endpoint (r, b) ∈ T)
    (hCand : ∀ r, candidates r ⊆ I)
    (hExact : ∀ r s, s ∈ candidates r → ∀ b,
      score (base (endpoint (r, b))) s = exponent (endpoint (r, b)))
    (hWeight : ∀ a b, base a = base b → exponent a = exponent b → weight a = weight b)
    (hOrder : ∀ r, weight (endpoint (r, false)) < weight (endpoint (r, true)))
    (hall : ∀ (q : ℕ) (S : Finset {r // weight (endpoint (r, true)) = q}),
      S.card ≤ (S.biUnion fun r => candidates r.1).card)
    (capacity : ∀ p ∈ bases, ∀ j, chargeCount T base exponent p j ≤ level I (score p) j) :
    ∃ C ⊆ I, C.card ≤ T.card - Fintype.card Request ∧
      ∀ p ∈ bases, ∀ j, chargeCount T base exponent p j ≤ level C (score p) j := by
  classical
  obtain ⟨place, hplace, hinj⟩ := headwiseMatching
    (fun r => weight (endpoint (r, true))) candidates hall
  exact coverFromOrientedPairs T univ bases I endpoint place base exponent weight score
    hEndpoint.injOn (fun r _ b => hAvail r b) (fun r _ => hCand r (hplace r))
    (fun r _ => hExact r (place r) (hplace r)) hWeight (fun r _ => hOrder r)
    (fun r _ r' _ => hinj r r') capacity

#print axioms headwiseMatching
#print axioms highestLevels
#print axioms repairLevels
#print axioms representatives
#print axioms coverFromCredits
#print axioms orientedImageBudget
#print axioms coverFromOrientedPairs
#print axioms coverFromHall

end Erdos708.PairCoverPipeline
