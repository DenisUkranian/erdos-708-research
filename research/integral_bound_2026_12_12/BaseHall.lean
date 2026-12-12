import NarrowBaseResidue
import MinimalListPower
import FiniteCofactorHall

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
