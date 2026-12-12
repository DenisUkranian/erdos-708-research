import MinimalDivisor

/-!
# Hall inequalities for bounded interval lengths
-/

/-! ## Finite Cofactor Hall -/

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

/-! ## Base Hall -/

/-!
Finite base reduction, with just one full source row reserved.
The arithmetic input concerns the complete family of cofactor labels,
independently of the source and the chosen anchor.
-/
namespace Erdos708.IntegralBound
open Finset IntervalLevelCover PairCoverPipeline

def baseLabel (a : Nat) := a / (a.primeFactors.sup (fun p => p ^ a.factorization p))
def baseHard (M : Nat) := (Ioc 0 M).filter (fun a => 3 ≤ a.primeFactors.card)
def baseBank (M s d : Nat) := (Ioc s (s+M)).filter (fun x => d ∣ x)
def baseDemand (M d : Nat) := ((baseHard M).filter (fun a => baseLabel a = d)).card

def BaseHallAt (M : Nat) : Prop :=
  ∀ s : Nat, ∀ D : Finset Nat, D.Nonempty → D ⊆ (baseHard M).image baseLabel →
    1 + ∑ d ∈ D, baseDemand M d ≤ (D.biUnion (baseBank M s)).card

def BaseHallCondition : Prop := ∀ M : Nat, 2 ≤ M → M ≤ 2400 → BaseHallAt M

/-- One full source row, and a cofactor for every other hard row.
A family containing the full row incurs at most one extra request. -/
private theorem place_base (M s a₀ : Nat) (h₀ : a₀ ∈ Ioc 0 M)
    (U : Finset Nat) (hu : U.erase a₀ ⊆ baseHard M)
    (hall : BaseHallAt M) :
    ∃ f : Nat → Nat, Set.InjOn f (U : Set Nat) ∧
      ∀ a ∈ U, f a ∈ baseBank M s (if a = a₀ then a else baseLabel a) := by
  let cand (a : U) := baseBank M s (if a.val = a₀ then a.val else baseLabel a.val)
  have ok (T : Finset U) : T.card ≤ (T.biUnion cand).card := by
    by_cases empty : T = ∅
    · simp [empty]
    let L := T.image Subtype.val
    let R := L.erase a₀
    have len : L.card = T.card := card_image_of_injective _ Subtype.val_injective
    have size : T.card ≤ 1 + R.card := by
      by_cases yes : a₀ ∈ L
      · have hc : R.card + 1 = L.card := card_erase_add_one yes
        omega
      · simp only [R, erase_eq_of_notMem yes, len]
        omega
    have hard : R ⊆ baseHard M := by
      intro r hr
      obtain ⟨hne,hl⟩ := mem_erase.mp hr
      obtain ⟨a,_,rfl⟩ := mem_image.mp hl
      exact hu (mem_erase.mpr ⟨hne,a.property⟩)
    by_cases ne : R.Nonempty
    · let D := R.image baseLabel
      have bud : R.card ≤ ∑ d ∈ D, baseDemand M d := by
        apply FiniteCofactorHall.row_budget_of_fiber_caps R baseLabel (baseDemand M) _ R Subset.rfl
        exact fun _ _ => card_le_card (filter_subset_filter _ hard)
      have cnt := hall s D (ne.image _) (image_subset_image hard)
      have su : D.biUnion (baseBank M s) ⊆ T.biUnion cand := by
        intro b hb
        obtain ⟨d,hd,hit⟩ := mem_biUnion.mp hb
        obtain ⟨r,hr,rfl⟩ := mem_image.mp hd
        obtain ⟨hne,hl⟩ := mem_erase.mp hr
        obtain ⟨a,ha,rfl⟩ := mem_image.mp hl
        exact mem_biUnion.mpr ⟨a,ha,by simpa only [cand,if_neg hne] using hit⟩
      exact (show T.card ≤ (D.biUnion (baseBank M s)).card by omega).trans (card_le_card su)
    · obtain ⟨a,ha⟩ := nonempty_iff_ne_empty.mpr empty
      have eq : a.val = a₀ := by
        by_contra hn
        exact ne ⟨a.val,mem_erase.mpr ⟨hn,mem_image_of_mem _ ha⟩⟩
      have sub : baseBank M s a₀ ⊆ T.biUnion cand := by
        intro b hb
        exact mem_biUnion.mpr ⟨a,ha,by simpa only [cand,eq,if_pos rfl] using hb⟩
      have lo := (mem_Ioc.mp h₀).1
      have hdiv := (Nat.le_div_iff_mul_le lo).mpr (by simpa using (mem_Ioc.mp h₀).2 : 1*a₀ ≤ M)
      have floors : s/a₀ + M/a₀ ≤ (s+M)/a₀ := Nat.div_add_div_le_add_div
      have cnt : (baseBank M s a₀).card = (s+M)/a₀-s/a₀ := countMultiples s M a₀ lo
      have rz : R.card = 0 := by rw [not_nonempty_iff_eq_empty.mp ne, card_empty]
      exact (show T.card ≤ (baseBank M s a₀).card by omega).trans (card_le_card sub)
  obtain ⟨g,inj,hg⟩ := (all_card_le_biUnion_card_iff_existsInjective' cand).mp ok
  let f (a : Nat) := if ha : a ∈ U then g ⟨a,ha⟩ else 0
  refine ⟨f,?_,?_⟩
  · intro a ha b hb h
    have hfa : f a = g ⟨a,ha⟩ := dif_pos ha
    have hfb : f b = g ⟨b,hb⟩ := dif_pos hb
    exact congrArg Subtype.val (inj (hfa.symm.trans (h.trans hfb)))
  · intro a ha
    rw [show f a = g ⟨a,ha⟩ from dif_pos ha]
    exact hg ⟨a,ha⟩

private theorem drop_largest (a : Nat) (ha : 0 < a) (hh : 3 ≤ a.primeFactors.card) :
    ∃ p ∈ a.primeFactors, ∀ q ∈ a.primeFactors, q ≠ p →
      q ^ a.factorization q ∣ baseLabel a := by
  let w := fun p => p ^ a.factorization p
  obtain ⟨p,hp,eq⟩ := exists_mem_eq_sup a.primeFactors (card_pos.mp (by omega)) w
  have prod : (∏ q ∈ a.primeFactors.erase p, w q) * w p = a :=
    (prod_erase_mul _ _ hp).trans (Nat.prod_factorization_pow_eq_self ha.ne')
  have pos : 0 < w p := pow_pos (Nat.prime_of_mem_primeFactors hp).pos _
  have lab : baseLabel a = ∏ q ∈ a.primeFactors.erase p, w q := by
    change a / (a.primeFactors.sup w) = _
    rw [eq, ← Nat.mul_div_cancel (∏ q ∈ a.primeFactors.erase p, w q) pos, prod]
  refine ⟨p,hp,?_⟩
  intro q hq ne
  rw [lab]
  exact dvd_prod_of_mem w (mem_erase.mpr ⟨ne,hq⟩)

/-- Match the hard rows and recover the remaining prime powers by the
existing nested layer construction. At most one power per matched
cofactor and at most two per unmatched row remain. -/
theorem base_cover_of_hall (A : Finset Nat) (M s : Nat) (hn : 0 < A.card)
    (ha : A ⊆ Ioc 0 M) (hall : BaseHallAt M) :
    ∃ C ⊆ Ioc s (s+M), C.card < 2*A.card ∧ (∏ a ∈ A, a) ∣ ∏ c ∈ C, c := by
  obtain ⟨a₀,h₀⟩ := card_pos.mp hn
  let I := Ioc s (s+M)
  let U := insert a₀ (A ∩ baseHard M)
  have ua : U ⊆ A := insert_subset h₀ inter_subset_left
  have u₀ : a₀ ∈ U := mem_insert_self _ _
  have uh : U.erase a₀ ⊆ baseHard M := by
    intro a h
    obtain ⟨ne,hu⟩ := mem_erase.mp h
    exact (mem_inter.mp ((mem_insert.mp hu).resolve_left ne)).2
  obtain ⟨f,finj,loc⟩ := place_base M s a₀ (ha h₀) U uh hall
  let B := U.image f
  have hBI : B ⊆ I := by
    intro b hb
    obtain ⟨a,h,rfl⟩ := mem_image.mp hb
    exact (mem_filter.mp (loc a h)).1
  have hBc : B.card ≤ U.card := card_image_le
  have defer (a : Nat) : ∃ p, a ∈ U.erase a₀ → ∀ q ∈ a.primeFactors, q ≠ p →
      q ^ a.factorization q ∣ baseLabel a := by
    by_cases hu : a ∈ U.erase a₀
    · obtain ⟨p,_,h⟩ := drop_largest a (mem_Ioc.mp (ha (ua (mem_erase.mp hu).2))).1
        (mem_filter.mp (uh hu)).2
      exact ⟨p, fun _ => h⟩
    · exact ⟨0, fun h => (hu h).elim⟩
  choose p₀ hdef using defer
  let T := atoms A
  let paid := T.filter (fun x => x.1 ∈ U ∧ (x.1 = a₀ ∨ x.2 ≠ p₀ x.1))
  let value (p a : Nat) := a.factorization p
  let exponent (x : Nat × Nat) := x.1.factorization x.2
  have atom {a p : Nat} : (a,p) ∈ T ↔ a ∈ A ∧ p ∈ a.primeFactors := by
    simp [T,atoms,mem_biUnion,mem_image]
  have missing : T \ paid ⊆ atoms (A \ U) ∪ (U.erase a₀).image (fun a => (a,p₀ a)) := by
    rintro ⟨a,p⟩ hx
    obtain ⟨ht,hp⟩ := mem_sdiff.mp hx
    obtain ⟨ha',prime⟩ := atom.mp ht
    by_cases hu : a ∈ U
    · have neg : ¬ (a = a₀ ∨ p ≠ p₀ a) := fun h => hp (mem_filter.mpr ⟨ht,hu,h⟩)
      push Not at neg
      exact mem_union_right _ (mem_image.mpr ⟨a, mem_erase.mpr ⟨neg.1,hu⟩, by simp [neg.2]⟩)
    · exact mem_union_left _ (mem_biUnion.mpr
        ⟨a,mem_sdiff.mpr ⟨ha',hu⟩,mem_image_of_mem (fun p => (a,p)) prime⟩)
  have easy : (atoms (A \ U)).card ≤ (A \ U).card * 2 := by
    apply card_biUnion_le_card_mul
    intro a h
    apply card_image_le.trans
    obtain ⟨ha',hu⟩ := mem_sdiff.mp h
    by_contra! h
    exact hu (mem_insert_of_mem (mem_inter.mpr ⟨ha',mem_filter.mpr ⟨ha ha',h⟩⟩))
  have unplaced : (T \ paid).card ≤ (A \ U).card * 2 + (U.erase a₀).card :=
    (card_le_card missing).trans ((card_union_le _ _).trans (Nat.add_le_add easy card_image_le))
  have credit (p : Nat) (_ : p ∈ T.image Prod.snd) (j : Nat) :
      chargeCount paid Prod.snd exponent p j ≤ level B (value p) j := by
    unfold chargeCount level
    apply card_le_card_of_injOn (fun x => f x.1)
    · rintro ⟨a,q⟩ hx
      obtain ⟨hpaid,eq,hj⟩ := mem_filter.mp hx
      obtain ⟨ht,hu,hcov⟩ := mem_filter.mp hpaid
      change q = p at eq
      subst p
      have prime := (atom.mp ht).2
      have fb : f a ∈ B := mem_image_of_mem _ hu
      have nz : f a ≠ 0 := (Nat.zero_le s |>.trans_lt (mem_Ioc.mp (hBI fb)).1).ne'
      have dv := (mem_filter.mp (loc a hu)).2
      have hpow : q ^ a.factorization q ∣ f a := by
        by_cases eq : a = a₀
        · rw [if_pos eq] at dv
          exact (Nat.ordProj_dvd a q).trans dv
        · rw [if_neg eq] at dv
          exact (hdef a (mem_erase.mpr ⟨eq,hu⟩) q prime (hcov.resolve_left eq)).trans dv
      have leq := ((Nat.prime_of_mem_primeFactors prime).pow_dvd_iff_le_factorization nz).mp hpow
      exact mem_filter.mpr ⟨fb, le_trans hj leq⟩
    · intro x hx y hy eq
      obtain ⟨xh,xp,_⟩ := mem_filter.mp hx
      obtain ⟨yh,yp,_⟩ := mem_filter.mp hy
      exact Prod.ext (finj (mem_filter.mp xh).2.1 (mem_filter.mp yh).2.1 eq) (xp.trans yp.symm)
  have capacity (p : Nat) (hp : p ∈ T.image Prod.snd) (j : Nat) :
      chargeCount T Prod.snd exponent p j ≤ level I (value p) j := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
    exact atomCapacity ha s x.2 j (Nat.prime_of_mem_primeFactors (atom.mp hx).2)
  obtain ⟨C,cI,_,cost,levels⟩ := coverFromCredits (T.image Prod.snd) I B hBI T paid
    (filter_subset _ _) value Prod.snd exponent capacity credit
  have split := card_sdiff_add_card_eq_card ua
  have anchor := card_erase_add_one u₀
  refine ⟨C,cI,by omega,?_⟩
  apply productOfLevelCover A C
    (fun a h => (mem_Ioc.mp (ha h)).1.ne')
    (fun b h => (Nat.zero_le s |>.trans_lt (mem_Ioc.mp (cI h)).1).ne')
  intro p _ j hj
  by_cases hp : p ∈ T.image Prod.snd
  · rw [← charge_eq_level A p j hj]
    exact levels p hp j
  · have zero : level A (value p) j = 0 := by
      apply card_eq_zero.mpr
      apply filter_false_of_mem
      intro a ha' hlevel
      apply hp
      refine mem_image.mpr ⟨(a,p),atom.mpr ⟨ha',?_⟩,rfl⟩
      rw [← Nat.support_factorization,Finsupp.mem_support_iff]
      exact (hj.trans_le hlevel).ne'
    rw [zero]
    exact Nat.zero_le _

theorem narrow_from_hall (h : BaseHallCondition) : NarrowBaseResidue := by
  intro A M start nd hn bound sparse small _ _
  have hc := List.toFinset_card_of_nodup nd
  have ha : A.toFinset ⊆ Ioc 0 M := by
    intro a h
    obtain ⟨lo,hi⟩ := bound a (List.mem_toFinset.mp h)
    exact mem_Ioc.mpr ⟨by omega,hi⟩
  obtain ⟨C,sub,size,div⟩ := base_cover_of_hall A.toFinset M start (by omega) ha
    (h M (by omega) small)
  apply (list_finset_cover_iff A.length M start _ (by omega)).mpr
  rw [list_product_eq A nd] at div
  exact ⟨C,sub,by omega,div⟩

#print axioms base_cover_of_hall
#print axioms narrow_from_hall

end Erdos708.IntegralBound

/-! ## Base Hall Order -/

namespace Erdos708.IntegralBound
open Finset

/-- The bank of d, minus the banks of earlier requests in this order. -/
def privateBank (M s d : Nat) (prev : List Nat) :=
  baseBank M s d \ prev.toFinset.biUnion (baseBank M s)

end Erdos708.IntegralBound

/-! ## Base Hall Table -/

namespace Erdos708.IntegralBound
open Finset

/-- Upper bounds on the number of requests for each represented label. -/
abbrev HallTable := List (Nat × Nat)

/-- Nonnegative integer coefficients and the associated sequences of labels. -/
abbrev HallMix := List (Nat × List Nat)

def CoversTable (M : Nat) (t : HallTable) : Prop :=
  ∀ d ∈ (baseHard M).image baseLabel, ∃ u, (d,u) ∈ t ∧ baseDemand M d ≤ u

end Erdos708.IntegralBound

/-! ## Base Hall Weighted -/

/-!
Weighted Hall certificates. Every label sequence gives a disjoint collection of
private banks. Summing the associated bounds with nonnegative coefficients
handles every selected family of labels at once. The orders may be incomplete,
and the checker also permits repetitions.
-/
namespace Erdos708.IntegralBound
open Finset

def hallWeight : HallMix → Nat
  | [] => 0
  | w :: ws => w.1 + hallWeight ws

def hallGain (f : Nat → List Nat → Nat) (d : Nat) (prev : List Nat) : List Nat → Nat
  | [] => 0
  | q :: qs => (if d == q then f q prev else 0) + hallGain f d (q :: prev) qs

def hallWeighted (f : Nat → List Nat → Nat) (prev : List Nat) (d : Nat) : HallMix → Nat
  | [] => 0
  | w :: ws => w.1 * hallGain f d prev w.2 + hallWeighted f prev d ws

def hallPositive (w : HallMix) : Bool := w.all fun row => row.2.all fun q => !(q == 0)

def hallGlobal (f : Nat → List Nat → Nat) (t : HallTable) (w : HallMix) : Bool :=
  hallPositive w && t.all fun r => Nat.blt (hallWeight w * r.2) (hallWeighted f [] r.1 w)

/-- A lower bound on private sites. A separate arithmetic checker supplies f. -/
def PrivateLower (M : Nat) (f : Nat → List Nat → Nat) : Prop :=
  ∀ (s d : Nat) (prev : List Nat), 0 < d → (∀ e ∈ prev, 0 < e) →
    f d prev ≤ (privateBank M s d prev).card

private def remaining (M s : Nat) (D : Finset Nat) (prev : List Nat) :=
  D.biUnion (baseBank M s) \ prev.toFinset.biUnion (baseBank M s)

private theorem remaining_step (M s : Nat) (D : Finset Nat) (prev : List Nat) (q : Nat) :
    (if q ∈ D then (privateBank M s q prev).card else 0) +
      (remaining M s D (q :: prev)).card ≤ (remaining M s D prev).card := by
  have eq : remaining M s D (q :: prev) = remaining M s D prev \ baseBank M s q := by
    unfold remaining
    ext b
    simp only [List.toFinset_cons, biUnion_insert, mem_sdiff, mem_union]
    tauto
  rw [eq]
  by_cases h : q ∈ D
  · have inc : privateBank M s q prev ⊆ remaining M s D prev ∩ baseBank M s q := by
      intro x hx
      obtain ⟨hq,hprev⟩ := mem_sdiff.mp hx
      exact mem_inter.mpr ⟨mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨q,h,hq⟩,hprev⟩,hq⟩
    rw [if_pos h, add_comm]
    exact (Nat.add_le_add_left (card_le_card inc) _).trans_eq (card_sdiff_add_card_inter _ _)
  · rw [if_neg h, zero_add]
    exact card_le_card sdiff_subset

private theorem gain_le {M : Nat} {f : Nat → List Nat → Nat} (lb : PrivateLower M f)
    (s : Nat) (D : Finset Nat) (prev order : List Nat) (hp : ∀ e ∈ prev, 0 < e)
    (ho : ∀ e ∈ order, 0 < e) :
    ∑ d ∈ D, hallGain f d prev order ≤ (remaining M s D prev).card := by
  induction order generalizing prev with
  | nil => simp [hallGain]
  | cons q qs ih =>
    have hq := ho q List.mem_cons_self
    have hqs : ∀ e ∈ qs, 0 < e := fun e he => ho e (List.mem_cons_of_mem q he)
    have hp' : ∀ e ∈ q :: prev, 0 < e := by
      intro e he
      rcases List.mem_cons.mp he with rfl | h
      · exact hq
      · exact hp e h
    calc
      _ ≤ ∑ d ∈ D, ((if d = q then f q prev else 0) + hallGain f d (q::prev) qs) := by
        apply sum_le_sum
        intro d _
        by_cases eq : d = q <;> simp [hallGain,eq]
      _ ≤ _ := by
        rw [sum_add_distrib,sum_ite_eq']
        have step : (if q ∈ D then f q prev else 0) ≤
            (if q ∈ D then (privateBank M s q prev).card else 0) := by
          split
          · exact lb s q prev hq hp
          · exact le_rfl
        exact (Nat.add_le_add step (ih _ hp' hqs)).trans (remaining_step M s D prev q)

private theorem weighted_le {M : Nat} {f : Nat → List Nat → Nat} (lb : PrivateLower M f)
    (s : Nat) (D : Finset Nat) (prev : List Nat) (hp : ∀ e ∈ prev, 0 < e)
    (w : HallMix) (pos : hallPositive w = true) :
    ∑ d ∈ D, hallWeighted f prev d w ≤ hallWeight w * (remaining M s D prev).card := by
  induction w with
  | nil => simp [hallWeight,hallWeighted]
  | cons row ws ih =>
    rw [hallPositive,List.all_cons,Bool.and_eq_true] at pos
    have ho : ∀ e ∈ row.2, 0 < e := by
      intro e he
      have := List.all_eq_true.mp pos.1 e he
      simp at this
      omega
    simp only [hallWeight, hallWeighted, sum_add_distrib, ← Finset.mul_sum, add_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (gain_le lb s D prev row.2 hp ho)) (ih pos.2)

theorem hall_global_sound {M : Nat} {f : Nat → List Nat → Nat} {t : HallTable} {w : HallMix}
    (lb : PrivateLower M f) (tab : CoversTable M t) (checked : hallGlobal f t w = true) :
    BaseHallAt M := by
  intro s D ne sub
  obtain ⟨pos,ok⟩ := Bool.and_eq_true_iff.mp checked
  have strict : ∑ d ∈ D, hallWeight w * baseDemand M d < ∑ d ∈ D, hallWeighted f [] d w := by
    apply sum_lt_sum_of_nonempty ne
    intro d hd
    obtain ⟨u,hu,ud⟩ := tab d (sub hd)
    have h := List.all_eq_true.mp ok (d,u) hu
    exact lt_of_le_of_lt (Nat.mul_le_mul_left _ ud) (Nat.blt_eq.mp h)
  have r := weighted_le lb s D [] (by simp) w pos
  simp [remaining] at r
  rw [← Finset.mul_sum] at strict
  rw [add_comm]
  exact Nat.lt_of_mul_lt_mul_left (lt_of_lt_of_le strict r)

#print axioms hall_global_sound
end Erdos708.IntegralBound

/-! ## Base Private -/

/-! Counting new sites by taking the quotients of consecutive multiples of d.
A label e excludes a quotient exactly when e/gcd(d,e) divides it. -/
namespace Erdos708.IntegralBound
open Finset

private theorem quotient_dvd (d e x : Nat) (hd : 0 < d) :
    e / Nat.gcd d e ∣ x ↔ e ∣ x*d := by
  have eq : e / Nat.gcd d e * d = Nat.lcm d e := by
    apply Nat.mul_left_cancel (Nat.gcd_pos_of_pos_left e hd)
    rw [← Nat.mul_assoc, Nat.mul_div_cancel' (Nat.gcd_dvd_right d e),
        Nat.gcd_mul_lcm, Nat.mul_comm]
  constructor
  · intro h
    have div := Nat.dvd_lcm_right d e
    rw [← eq] at div
    exact div.trans (Nat.mul_dvd_mul_right h d)
  · intro h
    apply Nat.dvd_of_mul_dvd_mul_right hd
    rw [eq]
    exact Nat.lcm_dvd (Nat.dvd_mul_left _ _) h

/-- Among m consecutive quotients there are at most loss sites
occupied by earlier labels whenever their union is covered by qs. -/
theorem private_sites (M s d : Nat) (earlier qs : List Nat) (m loss : Nat)
    (hd : 0 < d) (hm : m ≤ M/d)
    (cov : ∀ e ∈ earlier, ∃ q ∈ qs, q ∣ e / Nat.gcd d e)
    (hloss : ∀ r : Nat, (qs.toFinset.biUnion (baseBank m r)).card ≤ loss) :
    m - loss ≤ (baseBank M s d \ earlier.toFinset.biUnion (baseBank M s)).card := by
  let r := s/d
  let U := Ioc r (r+m)
  let B := qs.toFinset.biUnion (baseBank m r)
  have count : U.card = m := by simp [U]
  have hb : B.card ≤ loss := hloss r
  have step : m - loss ≤ (U \ B).card := by
    have := le_card_sdiff B U
    omega
  apply step.trans
  refine card_le_card_of_injOn (fun x => x*d) ?_ ?_
  · intro x hx
    obtain ⟨hx,miss⟩ := mem_sdiff.mp hx
    obtain ⟨lo,hi⟩ := mem_Ioc.mp hx
    have low : s < x*d := (Nat.div_lt_iff_lt_mul hd).mp lo
    have up : x*d ≤ s + M := (Nat.le_div_iff_mul_le hd).mp
      (hi.trans ((Nat.add_le_add_left hm r).trans Nat.div_add_div_le_add_div))
    refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨low,up⟩,
      Nat.dvd_mul_left _ _⟩, ?_⟩
    intro old
    obtain ⟨e,he,he'⟩ := mem_biUnion.mp old
    obtain ⟨q,hq,div⟩ := cov e (List.mem_toFinset.mp he)
    have hxe : e ∣ x*d := (mem_filter.mp he').2
    have hxq : q ∣ x := div.trans ((quotient_dvd d e x hd).mpr hxe)
    exact miss (mem_biUnion.mpr ⟨q,List.mem_toFinset.mpr hq,mem_filter.mpr ⟨hx,hxq⟩⟩)
  · intro x _ y _ h
    exact Nat.mul_right_cancel hd h

/-- Conversely the available quotients are a subset of the quotients
avoiding every modulus in qs if each modulus is excluded by an earlier label. -/
theorem private_upper (M s d : Nat) (earlier qs : List Nat) (m u : Nat)
    (hd : 0 < d) (hm : (M+d-1)/d ≤ m)
    (cov : ∀ q ∈ qs, ∃ e ∈ earlier, e / Nat.gcd d e ∣ q)
    (hcount : ∀ r : Nat, ((Finset.Ioc r (r+m)).filter (fun x => ∀ q ∈ qs, ¬q ∣ x)).card ≤ u) :
    (baseBank M s d \ earlier.toFinset.biUnion (baseBank M s)).card ≤ u := by
  apply le_trans _ (hcount (s/d))
  refine card_le_card_of_injOn (fun x => x/d) ?_ ?_
  · intro x hx
    obtain ⟨hx,miss⟩ := mem_sdiff.mp hx
    obtain ⟨hx,div⟩ := mem_filter.mp hx
    have eq : x/d*d = x := Nat.div_mul_cancel div
    refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨?_, ?_⟩, ?_⟩
    · exact (Nat.div_lt_iff_lt_mul hd).mpr (eq.symm ▸ (mem_Ioc.mp hx).1)
    · have hs := (Nat.div_le_iff_le_mul hd).mp (le_refl (s/d))
      have hM := (Nat.div_le_iff_le_mul hd).mp hm
      have hi := (mem_Ioc.mp hx).2
      apply (Nat.div_le_iff_le_mul hd).mpr
      rw [Nat.add_mul]
      omega
    · intro q hq hdiv
      obtain ⟨e,he,divisor⟩ := cov q hq
      have he' := (quotient_dvd d e (x/d) hd).mp (divisor.trans hdiv)
      rw [eq] at he'
      exact miss (mem_biUnion.mpr ⟨e,List.mem_toFinset.mpr he,mem_filter.mpr ⟨hx,he'⟩⟩)
  · intro x hx y hy eq
    have dx : d ∣ x := (mem_filter.mp (mem_sdiff.mp hx).1).2
    have dy : d ∣ y := (mem_filter.mp (mem_sdiff.mp hy).1).2
    calc
      x = x/d*d := (Nat.div_mul_cancel dx).symm
      _ = y/d*d := congrArg (· * d) eq
      _ = y := Nat.div_mul_cancel dy

#print axioms private_sites
#print axioms private_upper
end Erdos708.IntegralBound

/-! ## Base Wheel -/

/-! Exact worst-case count of positions avoiding divisors of six.
Only the membership tests and constant divisions enter the evaluator. -/
namespace Erdos708.IntegralBound
open Finset IntervalLevelCover

def wheelUpper (m : Nat) (qs : List Nat) : Nat :=
  if 1 ∈ qs then 0
  else if 2 ∈ qs then
    if 3 ∈ qs then
      2 * (m / 6) + (if 3 ≤ m % 6 then 2 else if 1 ≤ m % 6 then 1 else 0)
    else m - m / 2
  else if 3 ∈ qs then m - m / 3
  else if 6 ∈ qs then m - m / 6
  else m

private theorem wheel_avoid_one (m r q : Nat) (qs : List Nat) (hp : 0 < q) (h : q ∈ qs) :
    ((Ioc r (r+m)).filter (fun x => ∀ a ∈ qs, ¬a ∣ x)).card ≤ m - m/q := by
  have low : m/q ≤ (r+m)/q - r/q := by
    have add : r/q + m/q ≤ (r+m)/q := by
      rw [Nat.le_div_iff_mul_le hp, add_mul]
      exact Nat.add_le_add (Nat.div_mul_le_self _ _) (Nat.div_mul_le_self _ _)
    omega
  apply le_trans (b := ((Ioc r (r+m)).filter (fun x => ¬ q ∣ x)).card)
  · apply card_le_card
    intro x hx
    obtain ⟨mem, ok⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨mem,ok q h⟩
  have split := card_filter_add_card_filter_not (s := Ioc r (r+m)) (fun x => q ∣ x)
  rw [countMultiples _ _ _ hp, Nat.card_Ioc] at split
  omega


private def prefixCount (n : Nat) : Int :=
  n - (↑(n/2) : Int) - (↑(n/3) : Int) + (↑(n/6) : Int)

private theorem prefix_add (r t : Nat) :
    prefixCount (r + 6*t) = prefixCount r + 2*(t : Int) := by
  have h2 : (r + 6*t)/2 = r/2 + 3*t := by omega
  have h3 : (r + 6*t)/3 = r/3 + 2*t := by omega
  have h6 : (r + 6*t)/6 = r/6 + t := by omega
  unfold prefixCount
  rw [h2,h3,h6]
  omega

private theorem prefix_diff (m r : Nat) :
    prefixCount (r+m) - prefixCount r ≤
      (↑(2 * (m / 6) + (if 3 ≤ m % 6 then 2 else if 1 ≤ m % 6 then 1 else 0)) : Int) := by
  have small : ∀ a b : Fin 6, prefixCount (a.val+b.val) - prefixCount a.val ≤
      (↑(if 3 ≤ b.val then 2 else if 1 ≤ b.val then 1 else 0 : Nat) : Int) := by decide
  have h := small ⟨r%6, by omega⟩ ⟨m%6, by omega⟩
  have one := prefix_add (r%6) (r/6)
  have two := prefix_add (r%6 + m%6) (r/6 + m/6)
  rw [show r%6 + 6*(r/6) = r by omega] at one
  rw [show r%6 + m%6 + 6*(r/6 + m/6) = r + m by omega] at two
  rw [two,one,Int.natCast_add]
  dsimp only at h
  omega

private theorem wheel_avoid_both (m r : Nat) (qs : List Nat)
    (h2 : 2 ∈ qs) (h3 : 3 ∈ qs) :
    ((Ioc r (r+m)).filter (fun x => ∀ q ∈ qs, ¬q ∣ x)).card ≤
      2 * (m / 6) + (if 3 ≤ m % 6 then 2 else if 1 ≤ m % 6 then 1 else 0) := by
  let J := Ioc r (r+m)
  let P := J.filter (fun x => ∀ q ∈ qs, ¬q ∣ x)
  let B := fun q : Nat => J.filter (fun x => q ∣ x)
  have cap : P.card + (B 2 ∪ B 3).card ≤ m := by
    have dis : Disjoint P (B 2 ∪ B 3) := by
      rw [disjoint_left]
      intro x hx hit
      have avoid := (mem_filter.mp hx).2
      rcases mem_union.mp hit with h | h
      · exact avoid 2 h2 (mem_filter.mp h).2
      · exact avoid 3 h3 (mem_filter.mp h).2
    rw [← card_union_of_disjoint dis]
    have inc : P ∪ (B 2 ∪ B 3) ⊆ J :=
      union_subset (filter_subset _ _) (union_subset (filter_subset _ _) (filter_subset _ _))
    exact (card_le_card inc).trans (by simp [J])
  have inter : B 2 ∩ B 3 = B 6 := by
    ext x
    simp only [B, mem_inter, mem_filter]
    constructor
    · rintro ⟨⟨hx,h⟩,_,k⟩
      exact ⟨hx,Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 2 3) h k⟩
    · rintro ⟨hx,h⟩
      exact ⟨⟨hx,Nat.dvd_trans (by decide : 2 ∣ 6) h⟩,hx,Nat.dvd_trans (by decide : 3 ∣ 6) h⟩
  have eq := card_union_add_card_inter (B 2) (B 3)
  rw [inter] at eq
  have cnt (q : Nat) (pos : 0 < q) : (B q).card = (r+m)/q - r/q := countMultiples r m q pos
  rw [cnt 2 (by decide), cnt 3 (by decide), cnt 6 (by decide)] at eq
  change P.card ≤ _
  have pd := prefix_diff m r
  unfold prefixCount at pd
  have h2' : r/2 ≤ (r+m)/2 := Nat.div_le_div_right (Nat.le_add_right _ _)
  have h3' : r/3 ≤ (r+m)/3 := Nat.div_le_div_right (Nat.le_add_right _ _)
  have h6' : r/6 ≤ (r+m)/6 := Nat.div_le_div_right (Nat.le_add_right _ _)
  omega

theorem wheel_upper (m r : Nat) (qs : List Nat) (_hq : ∀ q ∈ qs, q ∣ 6) :
    ((Finset.Ioc r (r+m)).filter (fun x => ∀ q ∈ qs, ¬q ∣ x)).card ≤ wheelUpper m qs := by
  unfold wheelUpper
  split
  · next h => simpa using wheel_avoid_one m r 1 qs (by decide) h
  split
  · next h =>
    split
    · next k => exact wheel_avoid_both m r qs h k
    · exact wheel_avoid_one m r 2 qs (by decide) h
  split
  · next h => exact wheel_avoid_one m r 3 qs (by decide) h
  split
  · next h => exact wheel_avoid_one m r 6 qs (by decide) h
  exact (card_le_card (filter_subset _ _)).trans (by simp)

#print axioms wheel_upper
end Erdos708.IntegralBound

/-! ## Base Floor -/

/-! Bound sites outside earlier banks. Only periods dividing six
are used to estimate the overlaps of the obstructing moduli. -/
namespace Erdos708.IntegralBound
open Finset

def hitsMod (m : Nat) : List Nat → Bool
  | [] => false
  | e :: es => (m % e == 0) || hitsMod m es

private theorem hits_iff (m : Nat) (es : List Nat) :
    hitsMod m es = true ↔ ∃ e ∈ es, e ∣ m := by
  induction es with
  | nil => simp [hitsMod]
  | cons e es ih =>
    simp only [hitsMod, Bool.or_eq_true, beq_iff_eq, ih, List.mem_cons, Nat.dvd_iff_mod_eq_zero]
    aesop

def wheelAt (q : Nat) (prev : List Nat) : List Nat :=
  [1,2,3,6].filter (fun t => hitsMod (t*q) prev)

private theorem wheel_cov (q : Nat) (hq : 0 < q) (prev : List Nat)
    (t : Nat) (ht : t ∈ wheelAt q prev) : ∃ e ∈ prev, e / Nat.gcd q e ∣ t := by
  obtain ⟨e,he,h⟩ := (hits_iff _ _).mp (List.mem_filter.mp ht).2
  refine ⟨e,he,?_⟩
  have g := Nat.gcd_pos_of_pos_left e hq
  apply (Nat.coprime_div_gcd_div_gcd g).symm.dvd_of_dvd_mul_right
  apply Nat.dvd_of_mul_dvd_mul_left g
  rw [Nat.mul_div_cancel' (Nat.gcd_dvd_right q e), mul_left_comm,
    Nat.mul_div_cancel' (Nat.gcd_dvd_left q e)]
  exact h

private theorem wheel_six (q : Nat) (prev : List Nat) :
    ∀ t ∈ wheelAt q prev, t ∣ 6 := by
  intro t ht
  have h := (List.mem_filter.mp ht).1
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl|rfl|rfl|rfl <;> decide

/-- Insert a new modulus in descending order. Subsumed smaller
constraints can be retained since their contribution will be zero. -/
def insertMod (q : Nat) : List Nat → List Nat
  | [] => [q]
  | e :: es => if q == e then e :: es
    else if e < q then q :: e :: es else e :: insertMod q es

private theorem mem_insertMod (q t : Nat) (es : List Nat) :
    t ∈ insertMod q es ↔ t = q ∨ t ∈ es := by
  induction es with
  | nil => simp [insertMod]
  | cons e es ih =>
    rw [insertMod]
    split
    · next h => simp [beq_iff_eq.mp h]
    · split
      · simp
      · simp only [List.mem_cons, ih]
        tauto

def reducedMods (d : Nat) : List Nat → List Nat
  | [] => []
  | e :: es => insertMod (e / Nat.gcd d e) (reducedMods d es)

private theorem mem_reduced (d t : Nat) (prev : List Nat) :
    t ∈ reducedMods d prev ↔ ∃ e ∈ prev, t = e / Nat.gcd d e := by
  induction prev with
  | nil => simp [reducedMods]
  | cons e es ih =>
    rw [reducedMods, mem_insertMod, ih]
    simp only [List.mem_cons]
    aesop

def upperLoss (m : Nat) : List Nat → Nat
  | [] => 0
  | q :: qs => upperLoss m qs + wheelUpper ((m+q-1)/q) (wheelAt q qs)

private theorem loss_correct (m r : Nat) (qs : List Nat) (pos : ∀ q ∈ qs, 0 < q) :
    (qs.toFinset.biUnion (baseBank m r)).card ≤ upperLoss m qs := by
  induction qs with
  | nil => simp [upperLoss]
  | cons q qs ih =>
    have hp := pos q (by simp)
    have step := private_upper m r q qs (wheelAt q qs) ((m+q-1)/q) _ hp
      le_rfl (wheel_cov q hp qs) (fun u => wheel_upper _ u _ (wheel_six q qs))
    have tail := ih (fun t ht => pos t (by simp [ht]))
    rw [List.toFinset_cons, biUnion_insert, upperLoss, union_comm]
    have ub := card_union_le (qs.toFinset.biUnion (baseBank m r))
      (baseBank m r q \ qs.toFinset.biUnion (baseBank m r))
    rw [union_sdiff_self_eq_union] at ub
    exact ub.trans (Nat.add_le_add tail step)

def privateFloor (L d : Nat) (prev : List Nat) : Nat :=
  L / d - upperLoss (L / d) (reducedMods d prev)

theorem privateFloor_le {L M : Nat} (h : L ≤ M) : PrivateLower M (privateFloor L) := by
  intro s d prev hd hp
  refine private_sites M s d prev (reducedMods d prev) (L / d) _ hd
    (Nat.div_le_div_right h) ?_ ?_
  · intro e he
    exact ⟨_, (mem_reduced d _ prev).mpr ⟨e,he,rfl⟩, dvd_refl _⟩
  · intro r
    apply loss_correct
    intro t ht
    obtain ⟨e,he,rfl⟩ := (mem_reduced d _ prev).mp ht
    rw [Nat.gcd_comm]
    exact Nat.div_gcd_pos_of_pos_left _ (hp e he)

#print axioms privateFloor_le
end Erdos708.IntegralBound

/-! ## Base Hall Packed -/

/-!
A packed evaluation of the weighted-order certificate. The coefficient at
position d records the weighted availability of label d. Choosing a radix
above the sum of all coefficients rules out carries into any tested digit.
Each order is traversed just twice, independently of the number of labels.
-/
namespace Erdos708.IntegralBound

noncomputable def packOrder (f : Nat → List Nat → Nat) (B : Nat) (prev xs : List Nat) : Nat :=
  List.rec (motive := fun _ => List Nat → Nat) (fun _ => 0)
    (fun q _ g h => f q h * B^q + g (q :: h)) xs prev

noncomputable def packMix (f : Nat → List Nat → Nat) (B : Nat) (xs : HallMix) : Nat :=
  List.rec (motive := fun _ => Nat) 0
    (fun w _ g => w.1 * packOrder f B [] w.2 + g) xs

noncomputable def hallPacked (f : Nat → List Nat → Nat) (t : HallTable) (w : HallMix) : Bool :=
  let B := packMix f 1 w + 1
  let slots := packMix f B w
  hallPositive w && t.all fun r => Nat.blt (hallWeight w * r.2) ((slots / B^r.1)%B)

private def Packed (B d x y C : Nat) : Prop :=
  ∃ k l : Nat, x = l + (y + k*B)*B^d ∧ B*l ≤ C*B^d

private theorem packed_zero (B d : Nat) : Packed B d 0 0 0 := by
  exact ⟨0,0,by simp,by simp⟩

private theorem packed_single (B d q v : Nat) (hb : 0 < B) :
    Packed B d (v*B^q) (if d == q then v else 0) (v*1^q) := by
  rcases lt_trichotomy d q with lt | eq | gt
  · obtain ⟨k,hk⟩ := Nat.pow_dvd_pow B (show d+1 ≤ q from lt)
    rw [hk, pow_succ]
    exact ⟨v*k,0,by simp [lt.ne]; ring, by simp⟩
  · subst q
    exact ⟨0,0,by simp,by simp⟩
  · refine ⟨0,v*B^q,by simp [gt.ne'],?_⟩
    rw [one_pow,mul_one,show B*(v*B^q) = v*B^(q+1) by rw [pow_succ]; ring]
    exact Nat.mul_le_mul_left v (Nat.pow_le_pow_right hb gt)

private theorem packed_add {B d x y c u v h : Nat}
    (hx : Packed B d x y c) (hu : Packed B d u v h) :
    Packed B d (x+u) (y+v) (c+h) := by
  obtain ⟨k,l,rfl,hx⟩ := hx
  obtain ⟨i,j,rfl,hu⟩ := hu
  exact ⟨k+i,l+j,by ring,by rw [mul_add, add_mul]; exact Nat.add_le_add hx hu⟩

private theorem packed_scale {B d x y c : Nat} (a : Nat) (hx : Packed B d x y c) :
    Packed B d (a*x) (a*y) (a*c) := by
  obtain ⟨k,l,rfl,hx⟩ := hx
  refine ⟨a*k,a*l,by ring,?_⟩
  rw [mul_left_comm B a l, mul_assoc a c]
  exact Nat.mul_le_mul_left _ hx

private theorem pack_order_spec (B d : Nat) (f : Nat → List Nat → Nat)
    (prev xs : List Nat) (hb : 0 < B) :
    Packed B d (packOrder f B prev xs) (hallGain f d prev xs) (packOrder f 1 prev xs) := by
  induction xs generalizing prev with
  | nil => exact packed_zero B d
  | cons q qs ih =>
    rw [hallGain]
    exact packed_add (packed_single B d q (f q prev) hb) (ih (q::prev))

private theorem pack_mix_spec (B d : Nat) (f : Nat → List Nat → Nat)
    (w : HallMix) (hb : 0 < B) :
    Packed B d (packMix f B w) (hallWeighted f [] d w) (packMix f 1 w) := by
  induction w with
  | nil => exact packed_zero B d
  | cons row ws ih =>
    rw [hallWeighted]
    exact packed_add (packed_scale row.1 (pack_order_spec B d f [] row.2 hb)) ih

private theorem digit_le {B d x y c : Nat} (h : Packed B d x y c) (hc : c < B) :
    (x / B^d)%B ≤ y := by
  obtain ⟨k,l,rfl,lo⟩ := h
  have pow : 0 < B^d := pow_pos (by omega) _
  have lt : l < B^d :=
    Nat.lt_of_mul_lt_mul_left (lt_of_le_of_lt lo (Nat.mul_lt_mul_of_pos_right hc pow))
  rw [Nat.add_mul_div_right _ _ pow, Nat.div_eq_of_lt lt, zero_add, Nat.add_mul_mod_self_right]
  exact Nat.mod_le _ _

theorem hall_packed_implies_global (f : Nat → List Nat → Nat) (t : HallTable) (w : HallMix)
    (checked : hallPacked f t w = true) : hallGlobal f t w = true := by
  obtain ⟨pos,ok⟩ := Bool.and_eq_true_iff.mp checked
  refine Bool.and_eq_true_iff.mpr ⟨pos,List.all_eq_true.mpr ?_⟩
  intro r hr
  have h := List.all_eq_true.mp ok r hr
  have upper := pack_mix_spec (packMix f 1 w + 1) r.1 f w (by omega)
  exact Nat.blt_eq.mpr (lt_of_lt_of_le (Nat.blt_eq.mp h) (digit_le upper (by omega)))

theorem hall_packed_sound {M : Nat} {f : Nat → List Nat → Nat} {t : HallTable} {w : HallMix}
    (lb : PrivateLower M f) (tab : CoversTable M t) (checked : hallPacked f t w = true) :
    BaseHallAt M :=
  hall_global_sound lb tab (hall_packed_implies_global _ _ _ checked)

#print axioms hall_packed_sound
end Erdos708.IntegralBound

/-! ## Base Hall Quick -/

namespace Erdos708.IntegralBound

/-! Reducible evaluation of the private-site bound. The kernel can evaluate
the ordered sieve by structural list recursors and direct Boolean tests. -/

noncomputable def quickHit (m : Nat) (xs : List Nat) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun e _ g => bif Nat.beq (Nat.mod m e) 0 then true else g) xs

noncomputable def quickWheel (m q : Nat) (xs : List Nat) : Nat :=
  bif quickHit q xs then 0
  else bif quickHit (Nat.mul 2 q) xs then
    bif quickHit (Nat.mul 3 q) xs then
      Nat.add (Nat.mul 2 (Nat.div m 6))
        (bif Nat.ble 3 (Nat.mod m 6) then 2 else bif Nat.ble 1 (Nat.mod m 6) then 1 else 0)
    else Nat.sub m (Nat.div m 2)
  else bif quickHit (Nat.mul 3 q) xs then Nat.sub m (Nat.div m 3)
  else bif quickHit (Nat.mul 6 q) xs then Nat.sub m (Nat.div m 6)
  else m

noncomputable def quickInsert (q : Nat) (xs : List Nat) : List Nat :=
  List.rec (motive := fun _ => List Nat) [q] (fun e es g =>
    bif Nat.beq q e then e :: es
    else bif Nat.blt e q then q :: e :: es else e :: g) xs

noncomputable def quickMods (d : Nat) (xs : List Nat) : List Nat :=
  List.rec (motive := fun _ => List Nat) []
    (fun e _ g => quickInsert (Nat.div e (Nat.gcd d e)) g) xs

noncomputable def quickLoss (m : Nat) (xs : List Nat) : Nat :=
  List.rec (motive := fun _ => Nat) 0
    (fun q qs g => Nat.add g (quickWheel (Nat.div (Nat.sub (Nat.add m q) 1) q) q qs)) xs

noncomputable def quickFloor (L d : Nat) (prev : List Nat) : Nat :=
  Nat.sub (Nat.div L d) (quickLoss (Nat.div L d) (quickMods d prev))
private theorem beq_bridge (x y : Nat) : Nat.beq x y = (x == y) := by
  apply Bool.eq_iff_iff.mpr
  simp only [Nat.beq_eq, beq_iff_eq]

private theorem qh_eq (m : Nat) (xs : List Nat) : quickHit m xs = hitsMod m xs := by
  induction xs with
  | nil => rfl
  | cons q qs ih =>
    change (bif Nat.beq (m % q) 0 then true else quickHit m qs) = _
    rw [beq_bridge,ih,hitsMod]
    cases m % q == 0 <;> rfl

private theorem hit_at_iff (m q : Nat) (xs : List Nat) (hm : m ∈ ([1,2,3,6] : List Nat)) :
    m ∈ wheelAt q xs ↔ quickHit (m*q) xs = true := by
  rw [wheelAt,List.mem_filter, qh_eq]
  exact ⟨And.right,fun h => ⟨hm,h⟩⟩

private theorem qw_eq (m q : Nat) (xs : List Nat) :
    quickWheel m q xs = wheelUpper m (wheelAt q xs) := by
  unfold quickWheel wheelUpper
  simp only [hit_at_iff 1 q xs (by decide), hit_at_iff 2 q xs (by decide),
    hit_at_iff 3 q xs (by decide), hit_at_iff 6 q xs (by decide), one_mul]
  change (bif quickHit q xs then 0 else
       bif quickHit (2*q) xs then
        bif quickHit (3*q) xs then
          2*(m/6) + (bif Nat.ble 3 (m%6) then 2 else bif Nat.ble 1 (m%6) then 1 else 0)
        else m - m/2
       else bif quickHit (3*q) xs then m - m/3
       else bif quickHit (6*q) xs then m - m/6 else m) = _
  simp only [Bool.cond_eq_ite,Nat.ble_eq]

private theorem qi_eq (q : Nat) (xs : List Nat) : quickInsert q xs = insertMod q xs := by
  induction xs with
  | nil => rfl
  | cons e es ih =>
    change (bif Nat.beq q e then e :: es else bif Nat.blt e q then q :: e :: es else
             e :: quickInsert q es) = _
    simp only [beq_bridge,insertMod,Bool.cond_eq_ite,Nat.blt_eq,ih]

private theorem qm_eq (d : Nat) (xs : List Nat) : quickMods d xs = reducedMods d xs := by
  induction xs with
  | nil => rfl
  | cons e es ih =>
    change quickInsert (e / Nat.gcd d e) (quickMods d es) = _
    rw [qi_eq,ih,reducedMods]

private theorem ql_eq (m : Nat) (xs : List Nat) : quickLoss m xs = upperLoss m xs := by
  induction xs with
  | nil => rfl
  | cons q qs ih =>
    change quickLoss m qs + quickWheel ((m+q-1)/q) q qs = _
    rw [ih,qw_eq,upperLoss]

theorem quickFloor_eq (L d : Nat) (prev : List Nat) :
    quickFloor L d prev = privateFloor L d prev := by
  unfold quickFloor privateFloor
  rw [qm_eq,ql_eq]
  rfl

theorem quickFloor_le {L M : Nat} (h : L ≤ M) : PrivateLower M (quickFloor L) := by
  intro s d prev hd hp
  rw [quickFloor_eq]
  exact privateFloor_le h s d prev hd hp

#print axioms quickFloor_le
end Erdos708.IntegralBound

/-! ## Base Demand -/

/-! The demand certificate gives a short prime-power factorization for
each integer. Testing divisibility up to 48 suffices below 2401.
The certificate carries no chosen cofactor labels. They are computed
from the verified prime powers by removing the largest full power. -/
namespace Erdos708.IntegralBound.BaseDemand
open Finset

private def smallPrimes : List Nat :=
  [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47]

private theorem small_ok (p : Nat) (hp : p ∈ smallPrimes) : Nat.Prime p := by
  simp only [smallPrimes, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem small_complete (p : Nat) (hp : Nat.Prime p) (h : p ≤ 48) :
    p ∈ smallPrimes := by
  interval_cases p <;> revert hp <;> decide

def testPrime (p : Nat) : Bool :=
  decide (p ∈ smallPrimes) ||
    (2 ≤ p && p ≤ 2400 && smallPrimes.all (fun q => p % q != 0))

theorem testPrime_sound {p : Nat} (h : testPrime p = true) : Nat.Prime p := by
  simp only [testPrime, Bool.or_eq_true, Bool.and_eq_true,
    decide_eq_true_eq, List.all_eq_true, bne_iff_ne] at h
  rcases h with h | ⟨⟨lo,hi⟩,test⟩
  · exact small_ok p h
  refine Nat.prime_def_le_sqrt.mpr ⟨lo, ?_⟩
  intro m hm hs hd
  have sq := Nat.le_sqrt.mp hs
  have ml : m ≤ 48 := by nlinarith
  have mp := Nat.minFac_prime (show m ≠ 1 by omega)
  have ma := Nat.le_of_dvd (show 0 < m by omega) (Nat.minFac_dvd m)
  exact test _ (small_complete _ mp (ma.trans ml))
    (Nat.dvd_iff_mod_eq_zero.mp ((Nat.minFac_dvd m).trans hd))

abbrev Factors := List (Nat × Nat)

def number : Factors → Nat
  | [] => 1
  | (p,k) :: fs => p^k * number fs

def greatest : Factors → Nat
  | [] => 0
  | (p,k) :: fs => max (p^k) (greatest fs)

def valid : Factors → Bool
  | [] => true
  | (p,k) :: fs => testPrime p && k != 0 && fs.all (fun r => p != r.1) && valid fs

private theorem valid_spec (fs : Factors) (h : valid fs = true) :
    0 < number fs ∧
    (number fs).primeFactors = (fs.map Prod.fst).toFinset ∧
    (number fs).primeFactors.card = fs.length ∧
    (number fs).primeFactors.sup (fun q => q^(number fs).factorization q) = greatest fs := by
  induction fs with
  | nil => simp [number,greatest]
  | cons b fs ih =>
    obtain ⟨p,k⟩ := b
    simp only [valid, Bool.and_eq_true, bne_iff_ne, List.all_eq_true] at h
    obtain ⟨⟨⟨hpr,hk⟩,distinct⟩,ht⟩ := h
    obtain ⟨pos,pr,len,top⟩ := ih ht
    have prime := testPrime_sound hpr
    have nz := (pow_pos prime.pos k).ne'
    have miss : p ∉ (number fs).primeFactors := by
      rw [pr,List.mem_toFinset]
      intro hmem
      obtain ⟨r,hr,eq⟩ := List.mem_map.mp hmem
      exact distinct r hr eq.symm
    have primes : (p^k * number fs).primeFactors = insert p (number fs).primeFactors := by
      rw [Nat.primeFactors_mul nz pos.ne', Nat.primeFactors_prime_pow hk prime,
          singleton_union]
    simp only [number, primes, greatest]
    refine ⟨mul_pos (pow_pos prime.pos k) pos, ?_, ?_, ?_⟩
    · rw [pr, List.map_cons, List.toFinset_cons]
    · rw [card_insert_of_notMem miss, len, List.length_cons]
    · have zero : (number fs).factorization p = 0 :=
        Nat.factorization_eq_zero_of_not_dvd (fun hd =>
          miss ((Nat.mem_primeFactors_of_ne_zero pos.ne').mpr ⟨prime,hd⟩))
      rw [sup_insert, Nat.factorization_mul nz pos.ne', prime.factorization_pow,
          Finsupp.add_apply, Finsupp.single_eq_same, zero, Nat.add_zero, ← top]
      congr 1
      refine sup_congr rfl ?_
      intro q hq
      have ne : p ≠ q := fun h => miss (h.symm ▸ hq)
      simp only [Finsupp.add_apply, Finsupp.single_eq_of_ne ne.symm, Nat.zero_add]

/-- Base 4096 leaves room for every occurrence count through 2400. -/
def score (M : Nat) := ∑ a ∈ baseHard M, 4096 ^ baseLabel a

theorem score_zero : score 0 = 0 := by simp [score,baseHard]

private theorem score_step {n : Nat} {fs : Factors} (v : valid fs = true)
    (eq : number fs = n+1) :
    score (n+1) = score n +
      if 3 ≤ fs.length then 4096^((n+1)/greatest fs) else 0 := by
  obtain ⟨_,_,cnt,top⟩ := valid_spec fs v
  rw [eq] at cnt top
  have grow : Ioc 0 (n+1) = insert (n+1) (Ioc 0 n) := by
    ext
    simp only [mem_Ioc,mem_insert]
    omega
  unfold score baseHard
  rw [grow, filter_insert]
  split
  · next h =>
    rw [sum_insert (by simp), add_comm, if_pos (by omega)]
    rw [baseLabel,top]
  · next h => rw [if_neg (by omega), add_zero]

def block (stop target : Nat) : Nat → Nat → List Factors → Bool
  | n, s, [] => n == stop && s == target
  | n, s, fs :: rows =>
      valid fs && number fs == n+1 &&
        block stop target (n+1)
          (s + if 3 ≤ fs.length then 4096^((n+1)/greatest fs) else 0) rows

theorem extend_score {n s : Nat} (stop target : Nat) (rows : List Factors)
    (start : score n = s) (check : block stop target n s rows = true) :
    score stop = target := by
  induction rows generalizing n s with
  | nil =>
    simp only [block, Bool.and_eq_true, beq_iff_eq] at check
    exact check.1 ▸ check.2 ▸ start
  | cons fs rows ih =>
    simp only [block, Bool.and_eq_true, beq_iff_eq] at check
    obtain ⟨⟨v,eq⟩,rest⟩ := check
    exact ih (by rw [score_step v eq,start]) rest

/-- Lower digits contribute strictly less than one unit in position d
whenever the number of rows is below the radix. -/
private theorem split_score (S : Finset Nat) (d : Nat) :
    ∃ l h : Nat, l * 4096 ≤ S.card * 4096^d ∧
      (∑ a ∈ S, 4096 ^ baseLabel a) =
        l + 4096^d * ((S.filter (fun a => baseLabel a = d)).card + 4096*h) := by
  induction S using Finset.induction_on with
  | empty => exact ⟨0,0,by simp⟩
  | @insert a S miss ih =>
    obtain ⟨l,h,b,e⟩ := ih
    rw [sum_insert miss,e,card_insert_of_notMem miss,add_mul,one_mul,filter_insert]
    have weak : l * 4096 ≤ S.card * 4096^d + 4096^d := b.trans (Nat.le_add_right _ _)
    rcases lt_trichotomy (baseLabel a) d with lt | eq | gt
    · have inc := Nat.pow_le_pow_right (by decide : 0 < 4096)
        (show baseLabel a + 1 ≤ d by omega)
      rw [pow_succ] at inc
      rw [if_neg (ne_of_lt lt)]
      exact ⟨4096^baseLabel a + l,h,by rw [add_mul,add_comm (_ * 4096)]; exact Nat.add_le_add b inc,by rw [add_assoc]⟩
    · rw [if_pos eq, card_insert_of_notMem (by exact fun hx => miss (mem_filter.mp hx).1),eq]
      exact ⟨l,h,weak,by ring⟩
    · rw [if_neg (ne_of_gt gt)]
      obtain ⟨m,hm⟩ := Nat.pow_dvd_pow 4096 (show d + 1 ≤ baseLabel a by omega)
      rw [pow_succ] at hm
      exact ⟨l,m+h,weak,by rw [hm]; ring⟩

theorem read_score (M d : Nat) (small : M ≤ 2400) :
    (score M / 4096^d) % 4096 = baseDemand M d := by
  have size : (baseHard M).card < 4096 := by
    have h := card_le_card (filter_subset (fun a : Nat => 3 ≤ a.primeFactors.card) (Ioc 0 M))
    rw [Nat.card_Ioc] at h
    unfold baseHard
    omega
  obtain ⟨l,h,b,e⟩ := split_score (baseHard M) d
  have pos : 0 < 4096^d := pow_pos (by decide) _
  have lt : l < 4096^d := by
    have t := b.trans_lt (Nat.mul_lt_mul_of_pos_right size pos)
    rw [mul_comm 4096] at t
    exact Nat.lt_of_mul_lt_mul_right t
  have cnt := (card_le_card (filter_subset (fun a => baseLabel a = d) (baseHard M))).trans_lt size
  rw [score,e,Nat.add_mul_div_left _ _ pos,Nat.div_eq_of_lt lt,zero_add,
      Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt cnt]
  rfl

/-- Check the increasing sparse table one segment at a time. The modulus
test checks the requested digit and all zeros skipped since the last one. -/
def checkTail : Nat → Nat → HallTable → Bool
  | n, _, [] => n == 0
  | n, k, (q,u) :: rest =>
      let step := 4096^(q-k+1)
      k ≤ q && n % step == 4096^(q-k)*u && checkTail (n / step) (q+1) rest

theorem checkTail_mem (t : HallTable) (k n d : Nat) (kd : k ≤ d)
    (ok : checkTail n k t = true) (pos : 0 < n / 4096^(d-k) % 4096) :
    (d, n / 4096^(d-k) % 4096) ∈ t := by
  induction t generalizing k n with
  | nil =>
    simp only [checkTail,beq_iff_eq] at ok
    simp [ok] at pos
  | cons r rest ih =>
    obtain ⟨q,u⟩ := r
    simp only [checkTail, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at ok
    obtain ⟨⟨kq,eq⟩,tail⟩ := ok
    rcases lt_trichotomy d q with lt | h | gt
    · have dv := Nat.pow_dvd_pow 4096 (show d-k+1 ≤ q-k by omega)
      have dv' := Nat.pow_dvd_pow 4096 (show d-k+1 ≤ q-k+1 by omega)
      have e := Nat.mod_mod_of_dvd n dv'
      rw [eq,Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left dv u),pow_succ,
          eq_comm] at e
      rw [← Nat.mod_mul_right_div_self,e, Nat.zero_div] at pos
      omega
    · subst q
      rw [pow_succ] at eq
      rw [← Nat.mod_mul_right_div_self,eq,Nat.mul_div_cancel_left _ (by positivity)]
      exact List.mem_cons_self
    · have shift :
          n / 4096^(q-k+1) / 4096^(d-(q+1)) = n / 4096^(d-k) := by
        rw [Nat.div_div_eq_div_mul, ← pow_add, show q-k+1+(d-(q+1)) = d-k by omega]
      have occ := ih (q+1) _ gt tail (by rw [shift]; exact pos)
      rw [shift] at occ
      exact List.mem_cons_of_mem _ occ

end Erdos708.IntegralBound.BaseDemand

namespace Erdos708.IntegralBound
open BaseDemand Finset

def demandCheck (n : Nat) (t : HallTable) : Bool := checkTail n 0 t

theorem cover_from_score {U M n : Nat} (small : U ≤ 2400)
    (eq : score U = n) (hm : M ≤ U) (t : HallTable) (ok : demandCheck n t = true) :
    CoversTable M t := by
  subst n
  intro d hd
  have inc : baseHard M ⊆ baseHard U := by
    intro i hi
    obtain ⟨hi,hard⟩ := mem_filter.mp hi
    obtain ⟨lo,up⟩ := mem_Ioc.mp hi
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨lo,up.trans hm⟩,hard⟩
  have le : baseDemand M d ≤ baseDemand U d :=
    card_le_card (filter_subset_filter _ inc)
  have pos : 0 < baseDemand U d := by
    obtain ⟨a,ha,lab⟩ := mem_image.mp hd
    exact card_pos.mpr ⟨a,mem_filter.mpr ⟨inc ha,lab⟩⟩
  refine ⟨baseDemand U d, ?_, le⟩
  rw [← read_score U d small] at pos ⊢
  exact checkTail_mem t 0 _ d (Nat.zero_le _) ok pos

#print axioms cover_from_score
end Erdos708.IntegralBound
