import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Tactic
import Mathlib.Data.Nat.Factorization.Basic
import CoverLedger

/-!
# Matching pairs and covering long intervals
-/

/-! ## Pair Cover Pipeline -/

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

/-! ## Interval Level Cover -/

namespace Erdos708.IntervalLevelCover

open Finset PairCoverPipeline

/-- Floor formula for the number of multiples in an interval of consecutive integers. -/
theorem countMultiples (s M d : ℕ) (hd : 0 < d) :
    ((Ioc s (s+M)).filter fun a => d ∣ a).card = (s+M)/d - s/d := by
  let J := Ioc (s/d) ((s+M)/d)
  have hf : J.image (fun a => a*d) = (Ioc s (s+M)).filter (fun a => d ∣ a) := by
    ext v
    constructor
    · intro hv
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hv
      have hh := mem_Ioc.mp ha
      refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨?_, ?_⟩, dvd_mul_left d a⟩
      · exact (Nat.div_lt_iff_lt_mul hd).mp hh.1
      · exact (Nat.le_div_iff_mul_le hd).mp hh.2
    · intro hv
      obtain ⟨hv, ⟨a, rfl⟩⟩ := mem_filter.mp hv
      rw [Nat.mul_comm d a] at hv ⊢
      have hh := mem_Ioc.mp hv
      exact mem_image.mpr ⟨a, mem_Ioc.mpr ⟨(Nat.div_lt_iff_lt_mul hd).mpr hh.1,
        (Nat.le_div_iff_mul_le hd).mpr hh.2⟩, rfl⟩
  rw [← hf, card_image_of_injective _ (fun _ _ he => Nat.eq_of_mul_eq_mul_right hd he)]
  exact Nat.card_Ioc _ _

/-- Each prime-power level has enough total capacity in every interval of length `M`. -/
theorem intervalCapacity (s M p : ℕ) (pp : p.Prime) (j : ℕ) :
    level (Ioc 0 M) (fun a => a.factorization p) j ≤
      level (Ioc s (s+M)) (fun a => a.factorization p) j := by
  have eq (k n : ℕ) : level (Ioc k (k+n)) (fun a => a.factorization p) j =
      ((Ioc k (k+n)).filter (fun a => p^j ∣ a)).card := by
    unfold level
    congr 1
    ext x
    simp only [mem_filter]
    constructor
    · rintro ⟨hx, hv⟩
      have nz : x ≠ 0 := Nat.ne_of_gt (Nat.zero_le k |>.trans_lt (mem_Ioc.mp hx).1)
      exact ⟨hx, (pp.pow_dvd_iff_le_factorization nz).mpr hv⟩
    · rintro ⟨hx, hv⟩
      have nz : x ≠ 0 := Nat.ne_of_gt (Nat.zero_le k |>.trans_lt (mem_Ioc.mp hx).1)
      exact ⟨hx, (pp.pow_dvd_iff_le_factorization nz).mp hv⟩
  have hp : 0 < p^j := pow_pos pp.pos _
  rw [show (Ioc 0 M : Finset ℕ) = Ioc 0 (0+M) by simp, eq, eq,
    countMultiples _ _ _ hp, countMultiples _ _ _ hp]
  have h : s/(p^j) + M/(p^j) ≤ (s+M)/(p^j) := Nat.div_add_div_le_add_div
  simp only [zero_add, Nat.zero_div, Nat.sub_zero]
  omega

/-- An atom is indexed by a source integer and a prime in its support. -/
def atoms (A : Finset ℕ) : Finset (ℕ × ℕ) :=
  A.biUnion fun a => a.primeFactors.image fun p => (a,p)

private theorem mem_atoms {A : Finset ℕ} {a p : ℕ} :
    (a,p) ∈ atoms A ↔ a ∈ A ∧ p ∈ a.primeFactors := by
  simp [atoms, mem_biUnion, mem_image]

/-- At a positive layer, the atom count is exactly the source level count. -/
theorem charge_eq_level (A : Finset ℕ) (p j : ℕ) (hj : 0 < j) :
    chargeCount (atoms A) Prod.snd (fun a => a.1.factorization a.2) p j =
      level A (fun a => a.factorization p) j := by
  let S := A.filter fun a => j ≤ a.factorization p
  have hEq : (atoms A).filter
      (fun a => a.2 = p ∧ j ≤ a.1.factorization a.2) = S.image (fun a => (a,p)) := by
    ext x
    rcases x with ⟨a,q⟩
    simp only [mem_filter, mem_atoms, mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨ha, _⟩, rfl, hv⟩
      exact ⟨a, mem_filter.mpr ⟨ha,hv⟩, rfl, rfl⟩
    · rintro ⟨_, hz, rfl, rfl⟩
      obtain ⟨ha,hv⟩ := mem_filter.mp hz
      refine ⟨⟨ha, ?_⟩, rfl, hv⟩
      rw [← Nat.support_factorization, Finsupp.mem_support_iff]
      exact (hj.trans_le hv).ne'
  unfold chargeCount level
  rw [hEq, card_image_of_injective]
  exact fun _ _ h => congrArg Prod.fst h

private theorem charge_zero_le (A : Finset ℕ) (p : ℕ) :
    chargeCount (atoms A) Prod.snd (fun a => a.1.factorization a.2) p 0 ≤ A.card := by
  unfold chargeCount
  apply card_le_card_of_injOn Prod.fst
  · intro x hx
    exact (mem_atoms.mp (mem_filter.mp hx).1).1
  · intro x hx y hy he
    exact Prod.ext he ((mem_filter.mp hx).2.1.trans (mem_filter.mp hy).2.1.symm)

/-- Atom layer capacity is automatic from the source and interval bounds. -/
theorem atomCapacity {A : Finset ℕ} {M : ℕ} (hAM : A ⊆ Ioc 0 M)
    (s p j : ℕ) (pp : p.Prime) :
    chargeCount (atoms A) Prod.snd (fun a => a.1.factorization a.2) p j ≤
      level (Ioc s (s+M)) (fun a => a.factorization p) j := by
  by_cases hj : j = 0
  · subst j
    have hsize : A.card ≤ M := (card_le_card hAM).trans_eq (by simp [Nat.card_Ioc])
    have ht : level (Ioc s (s+M)) (fun a => a.factorization p) 0 = M := by
      simp [level, Nat.card_Ioc]
    exact (charge_zero_le A p).trans (hsize.trans_eq ht.symm)
  · rw [charge_eq_level A p j (Nat.pos_of_ne_zero hj)]
    apply le_trans _ (intervalCapacity s M p pp j)
    exact card_le_card (filter_subset_filter _ hAM)

/-- Counting the exponent layers counts each source valuation once. -/
theorem sum_levels (S : Finset ℕ) (p L : ℕ)
    (hL : ∀ a ∈ S, a.factorization p ≤ L) :
    ∑ j ∈ range L, level S (fun a => a.factorization p) (j+1) =
      ∑ a ∈ S, a.factorization p := by
  have hdouble : (∑ j ∈ range L, level S (fun a => a.factorization p) (j+1)) =
      ∑ j ∈ range L, ∑ a ∈ S, (if j+1 ≤ a.factorization p then 1 else 0 : ℕ) := by
    apply sum_congr rfl
    intro j _
    exact (sum_boole (R := ℕ) (fun a => j+1 ≤ a.factorization p) S).symm
  rw [hdouble, sum_comm]
  apply sum_congr rfl
  intro a ha
  rw [sum_boole (R := ℕ)]
  have h : ((range L).filter fun j => j+1 ≤ a.factorization p) =
      range (a.factorization p) := by
    ext j
    simp only [mem_filter, mem_range]
    have htop := hL a ha
    omega
  simp only [h, card_range, Nat.cast_id]

/-- A layer cover supplies the complete product divisibility. -/
theorem productOfLevelCover (A C : Finset ℕ)
    (hA : ∀ a ∈ A, a ≠ 0) (hC : ∀ c ∈ C, c ≠ 0)
    (hcover : ∀ p : ℕ, p.Prime → ∀ j : ℕ, 0 < j →
      level A (fun a => a.factorization p) j ≤ level C (fun a => a.factorization p) j) :
    (∏ a ∈ A, a) ∣ (∏ c ∈ C, c) := by
  apply (Nat.factorization_le_iff_dvd (prod_ne_zero_iff.mpr hA) (prod_ne_zero_iff.mpr hC)).mp
  intro p
  rw [Nat.factorization_prod_apply hA, Nat.factorization_prod_apply hC]
  by_cases hp : p.Prime
  · let L := max (A.sup (fun a => a.factorization p)) (C.sup (fun c => c.factorization p))
    have ha (a) (ha : a ∈ A) : a.factorization p ≤ L :=
      (le_sup (f := fun i => i.factorization p) ha).trans (le_max_left _ _)
    have hc (c) (hc : c ∈ C) : c.factorization p ≤ L :=
      (le_sup (f := fun i => i.factorization p) hc).trans (le_max_right _ _)
    rw [← sum_levels A p L ha, ← sum_levels C p L hc]
    exact sum_le_sum fun j _ => hcover p hp (j+1) (by omega)
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

/-- The total atom budget is the sum of the numbers of distinct prime factors. -/
theorem card_atoms (A : Finset ℕ) :
    (atoms A).card = ∑ a ∈ A, a.primeFactors.card := by
  unfold atoms
  have hdisj : (A : Set ℕ).PairwiseDisjoint
      (fun a => a.primeFactors.image fun p => (a,p)) := by
    intro a _ b _ hne
    apply disjoint_left.mpr
    intro x ha hb
    obtain ⟨p, _, rfl⟩ := mem_image.mp ha
    obtain ⟨q, _, he⟩ := mem_image.mp hb
    exact hne (congrArg Prod.fst he).symm
  rw [card_biUnion hdisj]
  apply sum_congr rfl
  intro a _
  exact card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h)

private theorem bases_prime {A : Finset ℕ} {p : ℕ} (h : p ∈ (atoms A).image Prod.snd) :
    p.Prime := by
  obtain ⟨⟨a,q⟩, hq, rfl⟩ := mem_image.mp h
  exact Nat.prime_of_mem_primeFactors (mem_atoms.mp hq).2

private theorem allSourceLevels (A C : Finset ℕ)
    (covered : ∀ p ∈ (atoms A).image Prod.snd, ∀ j,
      chargeCount (atoms A) Prod.snd (fun x => x.1.factorization x.2) p j ≤
        level C (fun x => x.factorization p) j) :
    ∀ p : ℕ, p.Prime → ∀ j : ℕ, 0 < j →
      level A (fun x => x.factorization p) j ≤ level C (fun x => x.factorization p) j := by
  intro p _ j hj
  by_cases hp : p ∈ (atoms A).image Prod.snd
  · rw [← charge_eq_level A p j hj]
    exact covered p hp j
  · have hz : level A (fun x => x.factorization p) j = 0 := by
      unfold level
      apply card_eq_zero.mpr
      apply filter_false_of_mem
      intro a ha hlevel
      apply hp
      refine mem_image.mpr ⟨(a,p), mem_atoms.mpr ⟨ha, ?_⟩, rfl⟩
      rw [← Nat.support_factorization, Finsupp.mem_support_iff]
      exact (hj.trans_le hlevel).ne'
    rw [hz]
    exact Nat.zero_le _

/-- Actual integer product covering given a feasible headwise Hall instance. -/
theorem coverIntervalFromHall {Request : Type*} [Fintype Request]
    (A : Finset ℕ) (s M : ℕ) (hAM : A ⊆ Ioc 0 M)
    (endpoint : Request × Bool → ℕ × ℕ) (candidates : Request → Finset ℕ)
    (hEndpoint : Function.Injective endpoint)
    (hAvail : ∀ r b, endpoint (r,b) ∈ atoms A)
    (hCand : ∀ r, candidates r ⊆ Ioc s (s+M))
    (hExact : ∀ r x, x ∈ candidates r → ∀ b,
      x.factorization (endpoint (r,b)).2 =
        (endpoint (r,b)).1.factorization (endpoint (r,b)).2)
    (hOrder : ∀ r,
      (endpoint (r,false)).2 ^ ((endpoint (r,false)).1.factorization (endpoint (r,false)).2) <
      (endpoint (r,true)).2 ^ ((endpoint (r,true)).1.factorization (endpoint (r,true)).2))
    (hall : ∀ q : ℕ,
      ∀ S : Finset {r // (endpoint (r,true)).2 ^
        ((endpoint (r,true)).1.factorization (endpoint (r,true)).2) = q},
      S.card ≤ (S.biUnion fun r => candidates r.1).card) :
    ∃ C ⊆ Ioc s (s+M), C.card ≤ (atoms A).card - Fintype.card Request ∧
      (∀ p : ℕ, p.Prime → ∀ j : ℕ, 0 < j →
        level A (fun x => x.factorization p) j ≤ level C (fun x => x.factorization p) j) ∧
      (∏ a ∈ A, a) ∣ (∏ c ∈ C, c) := by
  let exp (a : ℕ × ℕ) := a.1.factorization a.2
  let power (a : ℕ × ℕ) := a.2 ^ exp a
  let val (p a : ℕ) := a.factorization p
  let bases := (atoms A).image Prod.snd
  have hw (x y : ℕ × ℕ) (hb : x.2 = y.2) (he : exp x = exp y) :
      power x = power y := congrArg₂ (· ^ ·) hb he
  have hcap (p : ℕ) (hp : p ∈ bases) (j : ℕ) :=
    atomCapacity hAM s p j (bases_prime hp)
  obtain ⟨C, hCI, hcost, hc⟩ := coverFromHall (atoms A) bases (Ioc s (s+M))
    endpoint candidates Prod.snd exp power val hEndpoint hAvail hCand hExact hw hOrder hall hcap
  have levels := allSourceLevels A C hc
  refine ⟨C, hCI, hcost, levels, ?_⟩
  apply productOfLevelCover _ _ _ _ levels
  · intro a ha
    exact (mem_Ioc.mp (hAM ha)).1.ne'
  · intro c hc'
    exact (Nat.zero_le s |>.trans_lt (mem_Ioc.mp (hCI hc')).1).ne'

/-- Exact pair-free upper bound by the source support size at all interval lengths. -/
theorem coverByDistinctPrimeFactors (A : Finset ℕ) (s M : ℕ) (hAM : A ⊆ Ioc 0 M) :
    ∃ C ⊆ Ioc s (s+M), C.card ≤ ∑ a ∈ A, a.primeFactors.card ∧
      (∀ p : ℕ, p.Prime → ∀ j : ℕ, 0 < j →
        level A (fun x => x.factorization p) j ≤ level C (fun x => x.factorization p) j) ∧
      (∏ a ∈ A, a) ∣ (∏ c ∈ C, c) := by
  let exp (a : ℕ × ℕ) := a.1.factorization a.2
  let val (p a : ℕ) := a.factorization p
  let bases := (atoms A).image Prod.snd
  have hcap (p : ℕ) (hp : p ∈ bases) (j : ℕ) :=
    atomCapacity hAM s p j (bases_prime hp)
  have hcredit (p : ℕ) (_ : p ∈ bases) (j : ℕ) :
      chargeCount ∅ Prod.snd exp p j ≤ level ∅ (val p) j := by
    simp [chargeCount, level]
  obtain ⟨C, hCI, _, hcost, hc⟩ := coverFromCredits bases (Ioc s (s+M)) ∅
    (empty_subset _) (atoms A) ∅ (empty_subset _) val Prod.snd exp hcap hcredit
  simp only [card_empty, sdiff_empty, zero_add] at hcost
  have levels := allSourceLevels A C hc
  refine ⟨C, hCI, hcost.trans_eq (card_atoms A), levels, ?_⟩
  apply productOfLevelCover _ _ _ _ levels
  · intro a ha
    exact (mem_Ioc.mp (hAM ha)).1.ne'
  · intro c hc'
    exact (Nat.zero_le s |>.trans_lt (mem_Ioc.mp (hCI hc')).1).ne'

/-- At most two prime bases per source integer imply the exact coefficient two. -/
theorem coverRankTwo (A : Finset ℕ) (s M : ℕ) (hAM : A ⊆ Ioc 0 M)
    (rankTwo : ∀ a ∈ A, a.primeFactors.card ≤ 2) :
    ∃ C ⊆ Ioc s (s+M), C.card ≤ 2 * A.card ∧
      (∏ a ∈ A, a) ∣ (∏ c ∈ C,c) := by
  obtain ⟨C, hs, hc, _, hdiv⟩ := coverByDistinctPrimeFactors A s M hAM
  refine ⟨C, hs, hc.trans ?_, hdiv⟩
  have hh := sum_le_sum (fun a ha => rankTwo a ha)
  simpa [Nat.mul_comm] using hh

#print axioms countMultiples
#print axioms intervalCapacity
#print axioms charge_eq_level
#print axioms atomCapacity
#print axioms productOfLevelCover
#print axioms card_atoms
#print axioms coverIntervalFromHall
#print axioms coverByDistinctPrimeFactors
#print axioms coverRankTwo

end Erdos708.IntervalLevelCover

/-! ## Wide Interval Upper -/

namespace Erdos708.WideIntervalUpper

open Finset IntervalLevelCover PairCoverPipeline

private theorem crossing_product {ι : Type*} [DecidableEq ι] (w : ι → ℕ)
    (S : Finset ι) {n : ℕ} (small : ∀ i ∈ S, w i < n)
    (large : n ≤ ∏ i ∈ S, w i) (hn : 0 < n) (hn' : 1 < n) :
    ∃ T ⊆ S, n ≤ (∏ i ∈ T, w i) ∧ (∏ i ∈ T, w i) < n*n := by
  induction S using Finset.induction_on with
  | empty => simp at large; omega
  | @insert i S hi ih =>
    by_cases h : n ≤ ∏ x ∈ S, w x
    · obtain ⟨T,hT,lo,up⟩ := ih
        (fun j hj => small j (mem_insert_of_mem hj)) h
      exact ⟨T,hT.trans (subset_insert _ _),lo,up⟩
    · refine ⟨insert i S,Subset.rfl,large,?_⟩
      rw [prod_insert hi]
      calc
        _ ≤ n * (∏ x ∈ S, w x) :=
          Nat.mul_le_mul_right _ (small i (mem_insert_self _ _)).le
        _ < n*n := Nat.mul_lt_mul_of_pos_left (lt_of_not_ge h) hn

private theorem split_blocks {a n M : ℕ} (ha : a ≠ 0) (haM : a ≤ M)
    (hn : 0 < n) (wide : 2*n^3 ≤ M) :
    ∃ S ⊆ a.primeFactors,
      n * (∏ p ∈ a.primeFactors \ S, p^a.factorization p) ≤ M ∧
      (2*n * (∏ p ∈ S, p^a.factorization p) ≤ M ∨ S.card ≤ 1) := by
  let w (p : ℕ) := p^a.factorization p
  have total : (∏ p ∈ a.primeFactors, w p) = a := Nat.prod_factorization_pow_eq_self ha
  have chooseBlock (S : Finset ℕ) (sub : S ⊆ a.primeFactors)
      (large : n ≤ ∏ p ∈ S, w p)
      (pay : 2*n * (∏ p ∈ S, w p) ≤ M ∨ S.card ≤ 1) : ∃ T ⊆ a.primeFactors,
        n * (∏ p ∈ a.primeFactors \ T, w p) ≤ M ∧
        (2*n * (∏ p ∈ T, w p) ≤ M ∨ T.card ≤ 1) := by
    refine ⟨S,sub,?_,pay⟩
    calc
      _ ≤ (∏ p ∈ S, w p) * (∏ p ∈ a.primeFactors \ S, w p) :=
        Nat.mul_le_mul_right _ large
      _ = a := by rw [mul_comm, prod_sdiff sub, total]
      _ ≤ M := haM
  by_cases one : n = 1
  · subst n
    refine ⟨∅,empty_subset _,?_,Or.inr (by simp)⟩
    rw [sdiff_empty, one_mul]
    exact total.trans_le haM
  by_cases short : a < n
  · refine ⟨∅,empty_subset _,?_,Or.inr (by simp)⟩
    rw [sdiff_empty, show (∏ p ∈ a.primeFactors, p^a.factorization p) = a from total]
    calc
      n*a ≤ n*n := Nat.mul_le_mul_left _ short.le
      _ ≤ 2*n^3 := by nlinarith [Nat.mul_le_mul_left (n*n) (show 1 ≤ n by omega)]
      _ ≤ M := wide
  by_cases largeAtom : ∃ p ∈ a.primeFactors, n ≤ w p
  · obtain ⟨p,hp,large⟩ := largeAtom
    exact chooseBlock {p} (singleton_subset_iff.mpr hp) (by simpa using large)
      (Or.inr (by simp))
  · obtain ⟨S,hS,lo,hi⟩ := crossing_product w a.primeFactors
      (fun p hp => lt_of_not_ge (fun h => largeAtom ⟨p,hp,h⟩))
      (by rw [total]; omega) hn (by omega)
    refine chooseBlock S hS lo (Or.inl ?_)
    calc
      _ ≤ 2*n*(n*n) := Nat.mul_le_mul_left _ hi.le
      _ = 2*n^3 := by ring
      _ ≤ M := wide

private theorem placeBlocks (R F : Finset ℕ) (s M : ℕ) (w : ℕ → ℕ)
    (positive : ∀ a ∈ R, 0 < w a)
    (capacity : ∀ a ∈ R, (R.card+F.card)*w a ≤ M) :
    ∃ place : ℕ → ℕ, Set.InjOn place (R : Set ℕ) ∧
      ∀ a ∈ R, place a ∈ Ioc s (s+M) \ F ∧ w a ∣ place a := by
  classical
  let candidates (a : R) := ((Ioc s (s+M)).filter fun b => w a ∣ b) \ F
  have enough (a : R) : R.card ≤ (candidates a).card := by
    have cnt := countMultiples s M (w a) (positive a a.property)
    have lo := (Nat.le_div_iff_mul_le (positive a a.property)).mpr (capacity a a.property)
    have floors : s/(w a) + M/(w a) ≤ (s+M)/(w a) := Nat.div_add_div_le_add_div
    have diff := Finset.card_le_card_sdiff_add_card
      (s := (Ioc s (s+M)).filter fun b => w a ∣ b) (t := F)
    change R.card ≤ (((Ioc s (s+M)).filter fun b => w a ∣ b) \ F).card
    omega
  have hall (T : Finset R) : T.card ≤ (T.biUnion candidates).card := by
    by_cases ne : T.Nonempty
    · obtain ⟨a,ha⟩ := ne
      have sub : candidates a ⊆ T.biUnion candidates :=
        fun b hb => mem_biUnion.mpr ⟨a,ha,hb⟩
      exact ((card_le_univ T).trans_eq (Fintype.card_coe R)).trans
        ((enough a).trans (card_le_card sub))
    · simp [not_nonempty_iff_eq_empty.mp ne]
  obtain ⟨f,finj,hf⟩ := (all_card_le_biUnion_card_iff_existsInjective' candidates).mp hall
  let place (a : ℕ) := if ha : a ∈ R then f ⟨a,ha⟩ else 0
  refine ⟨place,?_,?_⟩
  · intro a ha b hb eq
    have hfa : place a = f ⟨a,ha⟩ := dif_pos ha
    have hfb : place b = f ⟨b,hb⟩ := dif_pos hb
    exact congrArg Subtype.val (finj (hfa.symm.trans (eq.trans hfb)))
  · intro a ha
    rw [show place a = f ⟨a,ha⟩ from dif_pos ha]
    obtain ⟨hI,dvd⟩ := mem_sdiff.mp (hf ⟨a,ha⟩)
    exact ⟨mem_sdiff.mpr ⟨(mem_filter.mp hI).1,dvd⟩,(mem_filter.mp hI).2⟩

/-- For source sets of size n, every shift admits an exact 2n cover once M ≥ 2n³. -/
theorem cover_wide_interval {A : Finset ℕ} {s M : ℕ} (hAM : A ⊆ Ioc 0 M)
    (wide : 2*A.card^3 ≤ M) :
    ∃ C ⊆ Ioc s (s+M), C.card ≤ 2*A.card ∧ (∏ a ∈ A,a) ∣ ∏ c ∈ C,c := by
  classical
  by_cases empty : A = ∅
  · subst A
    exact ⟨∅,empty_subset _,by simp,by simp⟩
  have npos : 0 < A.card := card_pos.mpr (nonempty_iff_ne_empty.mpr empty)
  have row (a : A) := split_blocks (mem_Ioc.mp (hAM a.property)).1.ne'
    (mem_Ioc.mp (hAM a.property)).2 npos wide
  choose second chosen firstBudget secondBudget using row
  let S (a : ℕ) := if ha : a ∈ A then second ⟨a,ha⟩ else ∅
  have rowSub (a : ℕ) (ha : a ∈ A) : S a ⊆ a.primeFactors := by
    simpa only [S,dif_pos ha] using chosen ⟨a,ha⟩
  let w₁ (a : ℕ) := ∏ p ∈ a.primeFactors \ S a, p^a.factorization p
  let w₂ (a : ℕ) := ∏ p ∈ S a, p^a.factorization p
  let I := Ioc s (s+M)
  let G := A.filter (fun a => 2*A.card*w₂ a ≤ M)
  have gsub : G ⊆ A := filter_subset _ _
  have wpos (a : ℕ) (F : Finset ℕ) (hF : F ⊆ a.primeFactors) :
      0 < ∏ p ∈ F, p^a.factorization p :=
    prod_pos fun p hp => pow_pos (Nat.prime_of_mem_primeFactors (hF hp)).pos _
  obtain ⟨f,finj,hf⟩ := placeBlocks A ∅ s M w₁
    (fun a _ => wpos a _ sdiff_subset) (fun a ha => by
      simpa only [card_empty,add_zero,w₁,S,dif_pos ha] using firstBudget ⟨a,ha⟩)
  let F := A.image f
  have fI : F ⊆ I := by
    intro b hb
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hb
    exact sdiff_subset (hf a ha).1
  have fcard : F.card = A.card := card_image_of_injOn finj
  obtain ⟨g,ginj,hg⟩ := placeBlocks G F s M w₂
    (fun a ha => wpos a _ (rowSub a (gsub ha))) (fun a ha => by
      have hcost := (mem_filter.mp ha).2
      have gc := card_le_card gsub
      rw [fcard]
      exact (Nat.mul_le_mul_right _ (by omega : G.card+A.card ≤ 2*A.card)).trans hcost)
  let B := F ∪ G.image g
  have bI : B ⊆ I := union_subset fI (by
    intro b hb
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hb
    exact sdiff_subset (hg a ha).1)
  have bCost : B.card ≤ A.card + G.card := by
    unfold B
    exact (card_union_le _ _).trans (Nat.add_le_add fcard.le card_image_le)
  let T := atoms A
  let paid := T.filter (fun x => x.2 ∉ S x.1 ∨ x.1 ∈ G)
  let value (p a : ℕ) := a.factorization p
  let exponent (x : ℕ × ℕ) := x.1.factorization x.2
  have atom {a p : ℕ} : (a,p) ∈ T ↔ a ∈ A ∧ p ∈ a.primeFactors := by
    simp [T,atoms,mem_biUnion,mem_image]
  have missing (x : ℕ × ℕ) (hx : x ∈ T \ paid) :
      x.1 ∈ A \ G ∧ x.2 ∈ S x.1 := by
    obtain ⟨hT,hp⟩ := mem_sdiff.mp hx
    have ne : ¬(x.2 ∉ S x.1 ∨ x.1 ∈ G) := fun h => hp (mem_filter.mpr ⟨hT,h⟩)
    push Not at ne
    exact ⟨mem_sdiff.mpr ⟨(atom.mp hT).1,ne.2⟩,ne.1⟩
  have unplacedCost : (T \ paid).card ≤ (A \ G).card := by
    apply card_le_card_of_injOn Prod.fst
    · exact fun x hx => (missing x hx).1
    · intro x hx y hy eq
      have ha : x.1 ∈ A := (mem_sdiff.mp (missing x hx).1).1
      have notGood := (mem_sdiff.mp (missing x hx).1).2
      have cap := secondBudget ⟨x.1,ha⟩
      have singleton : (S x.1).card ≤ 1 := by
        rcases cap with h | h
        · exact (notGood (mem_filter.mpr ⟨ha,by
            simpa only [w₂,S,dif_pos ha] using h⟩)).elim
        · simpa only [S,dif_pos ha] using h
      have hyS : y.2 ∈ S x.1 := eq ▸ (missing y hy).2
      exact Prod.ext eq (card_le_one.mp singleton _ (missing x hx).2 _ hyS)
  have layer {a p b : ℕ} {D : Finset ℕ} (hb : b ∈ I)
      (hp : p ∈ D) (prime : p.Prime)
      (dvd : (∏ q ∈ D, q^a.factorization q) ∣ b) :
      a.factorization p ≤ b.factorization p := by
    have nz := (Nat.zero_le s |>.trans_lt (mem_Ioc.mp hb).1).ne'
    exact (prime.pow_dvd_iff_le_factorization nz).mp ((dvd_prod_of_mem _ hp).trans dvd)
  let loc (x : ℕ × ℕ) := if x.2 ∈ S x.1 then g x.1 else f x.1
  have credit (p : ℕ) (_ : p ∈ T.image Prod.snd) (j : ℕ) :
      chargeCount paid Prod.snd exponent p j ≤ level B (value p) j := by
    unfold chargeCount level
    apply card_le_card_of_injOn loc
    · intro x hx
      obtain ⟨hp, base, hj⟩ := mem_filter.mp hx
      obtain ⟨hT, hpaid⟩ := mem_filter.mp hp
      have aA := (atom.mp hT).1
      have prime := Nat.prime_of_mem_primeFactors (atom.mp hT).2
      have jx : j ≤ x.1.factorization x.2 := hj
      by_cases hs : x.2 ∈ S x.1
      · have ga : x.1 ∈ G := hpaid.resolve_left (not_not_intro hs)
        have gb : g x.1 ∈ B := mem_union_right _ (mem_image_of_mem _ ga)
        have hval := layer (bI gb) hs prime (hg x.1 ga).2
        exact mem_filter.mpr ⟨by simpa only [loc,if_pos hs] using gb,by
          simpa only [loc,if_pos hs,value,← base] using jx.trans hval⟩
      · have fb : f x.1 ∈ B := mem_union_left _ (mem_image_of_mem _ aA)
        have ps := mem_sdiff.mpr ⟨(atom.mp hT).2,hs⟩
        have hval := layer (bI fb) ps prime (hf x.1 aA).2
        exact mem_filter.mpr ⟨by simpa only [loc,if_neg hs] using fb,by
          simpa only [loc,if_neg hs,value,← base] using jx.trans hval⟩
    · intro x hx y hy eq
      obtain ⟨hx, xp, _⟩ := mem_filter.mp hx
      obtain ⟨hy, yp, _⟩ := mem_filter.mp hy
      obtain ⟨xt, xa⟩ := mem_filter.mp hx
      obtain ⟨yt, ya⟩ := mem_filter.mp hy
      have xy : x.2 = y.2 := xp.trans yp.symm
      by_cases xs : x.2 ∈ S x.1 <;> by_cases ys : y.2 ∈ S y.1
      · rw [show loc x = g x.1 from if_pos xs, show loc y = g y.1 from if_pos ys] at eq
        exact Prod.ext (ginj (xa.resolve_left (not_not_intro xs))
          (ya.resolve_left (not_not_intro ys)) eq) xy
      · have xf := (mem_sdiff.mp (hg x.1 (xa.resolve_left (not_not_intro xs))).1).2
        have yf : f y.1 ∈ F := mem_image_of_mem _ (atom.mp yt).1
        rw [show loc x = g x.1 from if_pos xs, show loc y = f y.1 from if_neg ys] at eq
        exact (xf (by rwa [eq])).elim
      · have yf := (mem_sdiff.mp (hg y.1 (ya.resolve_left (not_not_intro ys))).1).2
        have xf : f x.1 ∈ F := mem_image_of_mem _ (atom.mp xt).1
        rw [show loc x = f x.1 from if_neg xs, show loc y = g y.1 from if_pos ys] at eq
        exact (yf (by rwa [← eq])).elim
      · rw [show loc x = f x.1 from if_neg xs, show loc y = f y.1 from if_neg ys] at eq
        exact Prod.ext (finj (atom.mp xt).1 (atom.mp yt).1 eq) xy
  have capacity (p : ℕ) (hp : p ∈ T.image Prod.snd) (j : ℕ) :
      chargeCount T Prod.snd exponent p j ≤ level I (value p) j := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
    exact atomCapacity hAM s x.2 j (Nat.prime_of_mem_primeFactors (atom.mp hx).2)
  obtain ⟨C,cI,_,cost,levels⟩ := coverFromCredits (T.image Prod.snd) I B bI T paid
    (filter_subset _ _) value Prod.snd exponent capacity credit
  have partition := card_sdiff_add_card_eq_card gsub
  refine ⟨C,cI,by omega,?_⟩
  apply productOfLevelCover A C
    (fun a ha => (mem_Ioc.mp (hAM ha)).1.ne')
    (fun b hb => (Nat.zero_le s |>.trans_lt (mem_Ioc.mp (cI hb)).1).ne')
  intro p _ j hj
  by_cases hp : p ∈ T.image Prod.snd
  · rw [← charge_eq_level A p j hj]
    exact levels p hp j
  · have zero : level A (value p) j = 0 := by
      apply card_eq_zero.mpr
      apply filter_false_of_mem
      intro a ha hlevel
      apply hp
      refine mem_image.mpr ⟨(a,p),atom.mpr ⟨ha,?_⟩,rfl⟩
      rw [← Nat.support_factorization,Finsupp.mem_support_iff]
      exact (hj.trans_le hlevel).ne'
    rw [zero]
    exact Nat.zero_le _

#print axioms cover_wide_interval

/-!
  The strict wide-interval theorem below uses the private `split_blocks` and
  `placeBlocks` helpers defined earlier in this module.

  The strict bound is checked by .github/workflows/lean.yml.
-/

/-- The extra site in the existing 2n-cover proof is unnecessary: reserve one
    full source integer first, then place the other n-1 rows avoiding that site.
    Unlike `cover_wide_interval`, the final budget is STRICTLY smaller than 2n. -/
theorem cover_wide_interval_strict {A : Finset ℕ} {s M : ℕ}
    (hAM : A ⊆ Ioc 0 M) (hn : 0 < A.card)
    (wide : 2*A.card^3 ≤ M) :
    ∃ C ⊆ Ioc s (s+M), C.card < 2*A.card ∧
      (∏ a ∈ A,a) ∣ ∏ c ∈ C,c := by
  classical
  obtain ⟨a₀, ha₀⟩ := card_pos.mp hn
  let R := A.erase a₀
  have rsub : R ⊆ A := erase_subset _ _
  have rcard : R.card + 1 = A.card := by
    have he := card_erase_of_mem ha₀
    dsimp [R]
    omega
  let I := Ioc s (s+M)

  -- An entire source row uses ONE position, even if that position is the
  -- unique multiple of a₀ in the interval.
  have apos : ∀ a ∈ ({a₀} : Finset ℕ), 0 < a := by
    intro a ha
    have ae : a = a₀ := by simpa using ha
    subst a
    exact (mem_Ioc.mp (hAM ha₀)).1
  have acap : ∀ a ∈ ({a₀} : Finset ℕ),
      (({a₀} : Finset ℕ).card + (∅ : Finset ℕ).card)*a ≤ M := by
    intro a ha
    have ae : a = a₀ := by simpa using ha
    subst a
    simpa using (mem_Ioc.mp (hAM ha₀)).2
  obtain ⟨anchorMap, _, anchor_spec⟩ :=
    placeBlocks {a₀} ∅ s M (fun a => a) apos acap
  let anchor := anchorMap a₀
  have ahit : anchor ∈ I ∧ a₀ ∣ anchor := by
    have hs := anchor_spec a₀ (by simp)
    exact ⟨(mem_sdiff.mp hs.1).1, hs.2⟩

  -- Apply the existing split lemma to the OTHER n-1 source rows, using
  -- the original n as the capacity parameter throughout.
  have row (a : R) := split_blocks
    (mem_Ioc.mp (hAM (rsub a.property))).1.ne'
    (mem_Ioc.mp (hAM (rsub a.property))).2 hn wide
  choose second chosen firstBudget secondBudget using row
  let S (a : ℕ) := if ha : a ∈ R then second ⟨a,ha⟩ else ∅
  have rowSub (a : ℕ) (ha : a ∈ R) : S a ⊆ a.primeFactors := by
    simpa only [S, dif_pos ha] using chosen ⟨a,ha⟩
  have noAnchor : S a₀ = ∅ := by
    simp [S, R]
  let w₁ (a : ℕ) := ∏ p ∈ a.primeFactors \ S a, p^a.factorization p
  let w₂ (a : ℕ) := ∏ p ∈ S a, p^a.factorization p
  have w₁anchor : w₁ a₀ = a₀ := by
    change (∏ p ∈ a₀.primeFactors \ S a₀, p^a₀.factorization p) = a₀
    rw [noAnchor, sdiff_empty]
    exact Nat.prod_factorization_pow_eq_self (mem_Ioc.mp (hAM ha₀)).1.ne'
  have wpos (a : ℕ) (F : Finset ℕ) (hF : F ⊆ a.primeFactors) :
      0 < ∏ p ∈ F, p^a.factorization p :=
    prod_pos fun p hp => pow_pos (Nat.prime_of_mem_primeFactors (hF hp)).pos _
  have fcapacity : ∀ a ∈ R,
      (R.card + ({anchor} : Finset ℕ).card)*w₁ a ≤ M := by
    intro a ha
    have cost := firstBudget ⟨a,ha⟩
    have eqsize : R.card + ({anchor} : Finset ℕ).card = A.card := by
      simpa using rcard
    rw [eqsize]
    simpa only [w₁,S,dif_pos ha] using cost
  obtain ⟨fR, finjR, hfR⟩ := placeBlocks R {anchor} s M w₁
    (fun a _ => wpos a _ sdiff_subset) fcapacity

  -- Combine the reserved anchor with the injection on the other rows.
  let f (a : ℕ) := if a = a₀ then anchor else fR a
  have finj : Set.InjOn f (A : Set ℕ) := by
    intro a ha b hb heq
    by_cases ea : a = a₀
    · subst a
      by_cases eb : b = a₀
      · subst b; rfl
      · have hbr : b ∈ R := mem_erase.mpr ⟨eb,hb⟩
        have no : fR b ∉ ({anchor} : Finset ℕ) :=
          (mem_sdiff.mp (hfR b hbr).1).2
        have ee : anchor = fR b := by simpa [f,eb] using heq
        have : fR b ∈ ({anchor} : Finset ℕ) := by simp [←ee]
        exact (no this).elim
    · have har : a ∈ R := mem_erase.mpr ⟨ea,ha⟩
      by_cases eb : b = a₀
      · subst b
        have no : fR a ∉ ({anchor} : Finset ℕ) :=
          (mem_sdiff.mp (hfR a har).1).2
        have ee : fR a = anchor := by simpa [f,ea] using heq
        have : fR a ∈ ({anchor} : Finset ℕ) := by simp [ee]
        exact (no this).elim
      · have hbr : b ∈ R := mem_erase.mpr ⟨eb,hb⟩
        exact finjR har hbr (by simpa [f,ea,eb] using heq)
  have hf : ∀ a ∈ A, f a ∈ I ∧ w₁ a ∣ f a := by
    intro a ha
    by_cases ea : a = a₀
    · subst a
      simpa only [f, if_pos rfl, w₁anchor] using ahit
    · have har : a ∈ R := mem_erase.mpr ⟨ea,ha⟩
      have hs := hfR a har
      simpa only [f, if_neg ea] using
        (show fR a ∈ I ∧ w₁ a ∣ fR a from
          ⟨(mem_sdiff.mp hs.1).1, hs.2⟩)
  let F := A.image f
  have fI : F ⊆ I := by
    intro b hb
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hb
    exact (hf a ha).1
  have fcard : F.card = A.card := card_image_of_injOn finj

  let G := R.filter (fun a => 2*A.card*w₂ a ≤ M)
  have gsub : G ⊆ R := filter_subset _ _
  have gbsub : G ⊆ A := gsub.trans rsub
  obtain ⟨g,ginj,hg⟩ := placeBlocks G F s M w₂
    (fun a ha => wpos a _ (rowSub a (gsub ha))) (fun a ha => by
      have hcost := (mem_filter.mp ha).2
      have gc : G.card ≤ A.card := card_le_card gbsub
      rw [fcard]
      exact (Nat.mul_le_mul_right _ (by omega : G.card+A.card ≤ 2*A.card)).trans hcost)
  let B := F ∪ G.image g
  have bI : B ⊆ I := union_subset fI (by
    intro b hb
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hb
    exact (mem_sdiff.mp (hg a ha).1).1)
  have bCost : B.card ≤ A.card + G.card := by
    unfold B
    exact (card_union_le _ _).trans (Nat.add_le_add fcard.le card_image_le)

  -- Reuse the original source-atom credit scheme. Every atom of the
  -- anchor row is paid by f(a₀), since S(a₀)=∅ and w₁(a₀)=a₀.
  let T := atoms A
  let paid := T.filter (fun x => x.2 ∉ S x.1 ∨ x.1 ∈ G)
  let value (p a : ℕ) := a.factorization p
  let exponent (x : ℕ × ℕ) := x.1.factorization x.2
  have atom {a p : ℕ} : (a,p) ∈ T ↔ a ∈ A ∧ p ∈ a.primeFactors := by
    simp [T,atoms,mem_biUnion,mem_image]
  have missing (x : ℕ × ℕ) (hx : x ∈ T \ paid) :
      x.1 ∈ R \ G ∧ x.2 ∈ S x.1 := by
    obtain ⟨hT,hp⟩ := mem_sdiff.mp hx
    have ne : ¬(x.2 ∉ S x.1 ∨ x.1 ∈ G) :=
      fun h => hp (mem_filter.mpr ⟨hT,h⟩)
    push Not at ne
    have hxR : x.1 ∈ R := by
      by_contra nr
      have : S x.1 = ∅ := by simp [S,nr]
      exact (by simpa [this] using ne.1)
    exact ⟨mem_sdiff.mpr ⟨hxR,ne.2⟩,ne.1⟩
  have unplacedCost : (T \ paid).card ≤ (R \ G).card := by
    apply card_le_card_of_injOn Prod.fst
    · exact fun x hx => (missing x hx).1
    · intro x hx y hy eq
      have ha : x.1 ∈ R := (mem_sdiff.mp (missing x hx).1).1
      have notGood := (mem_sdiff.mp (missing x hx).1).2
      have cap := secondBudget ⟨x.1,ha⟩
      have singleton : (S x.1).card ≤ 1 := by
        rcases cap with h | h
        · exact (notGood (mem_filter.mpr ⟨ha,by
            simpa only [w₂,S,dif_pos ha] using h⟩)).elim
        · simpa only [S,dif_pos ha] using h
      have hyS : y.2 ∈ S x.1 := eq ▸ (missing y hy).2
      exact Prod.ext eq (card_le_one.mp singleton _ (missing x hx).2 _ hyS)

  have layer {a p b : ℕ} {D : Finset ℕ} (hb : b ∈ I)
      (hp : p ∈ D) (prime : p.Prime)
      (dvd : (∏ q ∈ D, q^a.factorization q) ∣ b) :
      a.factorization p ≤ b.factorization p := by
    have nz := (Nat.zero_le s |>.trans_lt (mem_Ioc.mp hb).1).ne'
    exact (prime.pow_dvd_iff_le_factorization nz).mp ((dvd_prod_of_mem _ hp).trans dvd)
  let loc (x : ℕ × ℕ) := if x.2 ∈ S x.1 then g x.1 else f x.1
  have credit (p : ℕ) (_ : p ∈ T.image Prod.snd) (j : ℕ) :
      chargeCount paid Prod.snd exponent p j ≤ level B (value p) j := by
    unfold chargeCount level
    apply card_le_card_of_injOn loc
    · intro x hx
      obtain ⟨hp, base, hj⟩ := mem_filter.mp hx
      obtain ⟨hT, hpaid⟩ := mem_filter.mp hp
      have aA := (atom.mp hT).1
      have prime := Nat.prime_of_mem_primeFactors (atom.mp hT).2
      have jx : j ≤ x.1.factorization x.2 := hj
      by_cases hs : x.2 ∈ S x.1
      · have ga : x.1 ∈ G := hpaid.resolve_left (not_not_intro hs)
        have gb : g x.1 ∈ B := mem_union_right _ (mem_image_of_mem _ ga)
        have hval := layer (bI gb) hs prime (hg x.1 ga).2
        exact mem_filter.mpr ⟨by simpa only [loc,if_pos hs] using gb,by
          simpa only [loc,if_pos hs,value,← base] using jx.trans hval⟩
      · have fb : f x.1 ∈ B := mem_union_left _ (mem_image_of_mem _ aA)
        have ps := mem_sdiff.mpr ⟨(atom.mp hT).2,hs⟩
        have hval := layer (bI fb) ps prime (hf x.1 aA).2
        exact mem_filter.mpr ⟨by simpa only [loc,if_neg hs] using fb,by
          simpa only [loc,if_neg hs,value,← base] using jx.trans hval⟩
    · intro x hx y hy eq
      obtain ⟨hx, xp, _⟩ := mem_filter.mp hx
      obtain ⟨hy, yp, _⟩ := mem_filter.mp hy
      obtain ⟨xt, xa⟩ := mem_filter.mp hx
      obtain ⟨yt, ya⟩ := mem_filter.mp hy
      have xy : x.2 = y.2 := xp.trans yp.symm
      by_cases xs : x.2 ∈ S x.1 <;> by_cases ys : y.2 ∈ S y.1
      · rw [show loc x = g x.1 from if_pos xs, show loc y = g y.1 from if_pos ys] at eq
        exact Prod.ext (ginj (xa.resolve_left (not_not_intro xs))
          (ya.resolve_left (not_not_intro ys)) eq) xy
      · have xf := (mem_sdiff.mp (hg x.1 (xa.resolve_left (not_not_intro xs))).1).2
        have yf : f y.1 ∈ F := mem_image_of_mem _ (atom.mp yt).1
        rw [show loc x = g x.1 from if_pos xs, show loc y = f y.1 from if_neg ys] at eq
        exact (xf (by rwa [eq])).elim
      · have yf := (mem_sdiff.mp (hg y.1 (ya.resolve_left (not_not_intro ys))).1).2
        have xf : f x.1 ∈ F := mem_image_of_mem _ (atom.mp xt).1
        rw [show loc x = f x.1 from if_neg xs, show loc y = g y.1 from if_pos ys] at eq
        exact (yf (by rwa [← eq])).elim
      · rw [show loc x = f x.1 from if_neg xs, show loc y = f y.1 from if_neg ys] at eq
        exact Prod.ext (finj (atom.mp xt).1 (atom.mp yt).1 eq) xy
  have capacity (p : ℕ) (hp : p ∈ T.image Prod.snd) (j : ℕ) :
      chargeCount T Prod.snd exponent p j ≤ level I (value p) j := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
    exact atomCapacity hAM s x.2 j (Nat.prime_of_mem_primeFactors (atom.mp hx).2)
  obtain ⟨C,cI,_,cost,levels⟩ := coverFromCredits (T.image Prod.snd) I B bI T paid
    (filter_subset _ _) value Prod.snd exponent capacity credit
  have partition : (R \ G).card + G.card = R.card :=
    card_sdiff_add_card_eq_card gsub
  refine ⟨C,cI,by omega,?_⟩
  apply productOfLevelCover A C
    (fun a ha => (mem_Ioc.mp (hAM ha)).1.ne')
    (fun b hb => (Nat.zero_le s |>.trans_lt (mem_Ioc.mp (cI hb)).1).ne')
  intro p _ j hj
  by_cases hp : p ∈ T.image Prod.snd
  · rw [← charge_eq_level A p j hj]
    exact levels p hp j
  · have zero : level A (value p) j = 0 := by
      apply card_eq_zero.mpr
      apply filter_false_of_mem
      intro a ha hlevel
      apply hp
      refine mem_image.mpr ⟨(a,p),atom.mpr ⟨ha,?_⟩,rfl⟩
      rw [← Nat.support_factorization,Finsupp.mem_support_iff]
      exact (hj.trans_le hlevel).ne'
    rw [zero]
    exact Nat.zero_le _

#print axioms cover_wide_interval_strict

end Erdos708.WideIntervalUpper

/-! ## Wide Range Bridge -/

open Finset

/-!
Bridge between the Lean-core List representation of the positive interval
covering problem and the Mathlib Finset representation of the strict
wide-interval theorem.

No additional arithmetic assumption is introduced by this bridge.
-/
namespace Erdos708.IntegralBound

private theorem finset_card_eq_list_length (xs : List Nat) (h : xs.Nodup) :
    xs.toFinset.card = xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hx, ht⟩ := List.nodup_cons.mp h
    have hnot : x ∉ xs.toFinset := by simpa using hx
    simp [hnot, ih ht]

private theorem product_eq_finset_product (xs : List Nat) (h : xs.Nodup) :
    product xs = ∏ x ∈ xs.toFinset, x := by
  induction xs with
  | nil => simp [product]
  | cons x xs ih =>
    obtain ⟨hx, ht⟩ := List.nodup_cons.mp h
    have hnot : x ∉ xs.toFinset := by simpa using hx
    simp [product, hnot, ih ht]

private theorem mem_interval_iff_range (start M x : Nat) :
    x ∈ Finset.Ioc start (start + M) ↔
      x ∈ List.range' (start + 1) M := by
  constructor
  · intro h
    have hx := Finset.mem_Ioc.mp h
    apply List.mem_range'.mpr
    refine ⟨x-(start+1), ?_, ?_⟩
    · omega
    · omega
  · intro h
    obtain ⟨k,hk,heq⟩ := List.mem_range'.mp h
    apply Finset.mem_Ioc.mpr
    omega

theorem wide_range_proved : WideRange := by
  intro A M start hnodup hn hbound hwide
  let S : Finset Nat := A.toFinset
  have hScard : S.card = A.length := by
    exact finset_card_eq_list_length A hnodup
  have hS : S ⊆ Finset.Ioc 0 M := by
    intro a ha
    have haA : a ∈ A := by simpa [S] using ha
    have b := hbound a haA
    exact Finset.mem_Ioc.mpr ⟨by omega, b.2⟩
  have hnS : 0 < S.card := by omega
  have hwideS : 2*S.card^3 ≤ M := by
    rw [hScard]
    exact hwide
  obtain ⟨C,hCI,hcard,hproduct⟩ :=
    Erdos708.WideIntervalUpper.cover_wide_interval_strict
       (A := S) (s := start) (M := M) hS hnS hwideS
  let I := List.range' (start + 1) M
  let B := I.filter (fun x => decide (x ∈ C))
  have hsite : ∀ x ∈ C, x ∈ I := by
    intro x hx
    exact (mem_interval_iff_range start M x).mp (hCI hx)
  have hBsub : B.Sublist I := List.filter_sublist
  have hBnd : B.Nodup := hBsub.nodup (List.nodup_range' 1)
  have hBset : B.toFinset = C := by
    ext x
    simp only [List.mem_toFinset, B, List.mem_filter, decide_eq_true_eq]
    constructor
    · intro h
      exact h.2
    · intro h
      exact ⟨hsite x h, h⟩
  have hcB : B.length = C.card := by
    have h := finset_card_eq_list_length B hBnd
    rw [hBset] at h
    omega
  have hshort : B.length < 2 * A.length := by
    omega
  have hBprod := product_eq_finset_product B hBnd
  have hAprod := product_eq_finset_product A hnodup
  rw [hBset] at hBprod
  change (∏ a ∈ S, a) ∣ (∏ c ∈ C, c) at hproduct
  rw [← hAprod, ← hBprod] at hproduct
  exact ⟨B, hBsub, hBnd, hshort, hproduct⟩

theorem reduction_narrow_only
    (base : NarrowBase) (build : NarrowBuild) : IntervalClaim :=
  reduction_without_wide wide_range_proved base build

/-- For every shifted interval of length M, the entire source product
divides the product of all target sites. This transfers the already
kernel-checked Lean-core interval-factorial lemma to Mathlib Finset,
and is used to certify prime-power capacity of a failing divisor. -/
theorem full_supply_finset (A : Finset ℕ) (M start : ℕ)
    (hA : ∀ a ∈ A, 2 ≤ a ∧ a ≤ M) :
    (∏ a ∈ A, a) ∣ ∏ b ∈ Finset.Ioc start (start+M), b := by
  classical
  let xs := A.toList
  have hnd : xs.Nodup := Finset.nodup_toList A
  have hb : ∀ a ∈ xs, 2 ≤ a ∧ a ≤ M := by
    intro a ha
    exact hA a (by simpa [xs] using ha)
  have hd := full_supply xs M start hnd hb
  have hAprod : product xs = ∏ a ∈ A, a := by
    simpa only [xs, Finset.toList_toFinset] using
      (product_eq_finset_product xs hnd)
  have hIprod : product (List.range' (start+1) M) =
      ∏ b ∈ Finset.Ioc start (start+M), b := by
    rw [product_eq_finset_product _ (List.nodup_range' 1)]
    congr 1
    ext b
    simp only [List.mem_toFinset]
    exact (mem_interval_iff_range start M b).symm
  rw [hAprod, hIprod] at hd
  exact hd

#print axioms full_supply_finset

#print axioms wide_range_proved
#print axioms reduction_narrow_only
end Erdos708.IntegralBound
