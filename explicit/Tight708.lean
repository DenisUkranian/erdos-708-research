import BaseBlocks4
import WideTwo708
import Batteries.Tactic.OpenPrivate

/-!
# Two reserves from a one-unit Hall surplus

Pick the two
reserved inputs inside a minimal tight family. Any tight family avoiding
the reserved inputs meets its neighbourhood in at most one site.
-/

namespace Erdos708.IntegralBound.Tight
open Finset WideTwo IntervalLevelCover
open private Erdos708.WideTwo.one_hit Erdos708.WideTwo.two_map from WideTwo708

def bank (M s a : ℕ) := baseBank M s (baseLabel a)

def Reserved (H W : Finset ℕ) : Prop :=
  ∀ p : ℕ, ∃ f : ℕ → ℕ, Set.InjOn f (↑H : Set ℕ) ∧
    ∀ i ∈ H, f i ∈ W ∧ i.factorization p ≤ (f i).factorization p

variable {M s : ℕ} {A U H W : Finset ℕ}

private theorem label {a : ℕ} (h : a ∈ baseHard M) :
    0 < baseLabel a ∧ baseLabel a ∣ a ∧ 4*baseLabel a ≤ M := by
  obtain ⟨ha,hc⟩ := mem_filter.mp h
  obtain ⟨pa,ua⟩ := mem_Ioc.mp ha
  let w := fun p => p ^ a.factorization p
  obtain ⟨p,hp,hq⟩ := exists_mem_eq_sup a.primeFactors (card_pos.mp (by omega)) w
  have d : a.primeFactors.sup w ∣ a := hq ▸ (Nat.ordProj_dvd a p)
  have hi : 4 ≤ a.primeFactors.sup w := by
    by_contra! lt
    have sub : a.primeFactors ⊆ Icc 2 3 := by
      intro q hq'
      have nz : a.factorization q ≠ 0 :=
        Finsupp.mem_support_iff.mp (by rw [Nat.support_factorization]; exact hq')
      have h := (Nat.le_self_pow nz q).trans (le_sup (f := w) hq')
      exact mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors hq').two_le,by omega⟩
    have := card_le_card sub
    rw [Nat.card_Icc] at this
    omega
  have eq : a.primeFactors.sup w * baseLabel a = a := Nat.mul_div_cancel' d
  exact ⟨Nat.pos_of_mul_pos_left (eq.symm ▸ pa : 0 < a.primeFactors.sup w * baseLabel a),
    ⟨a.primeFactors.sup w, by rw [mul_comm,eq]⟩,
    (Nat.mul_le_mul_right _ hi).trans (eq.le.trans ua)⟩

private theorem hit {a x : ℕ} (ha : a ∈ U) (hu : U ⊆ baseHard M)
    (hx : x ∈ Ioc s (s+M)) (dv : a ∣ x) : x ∈ U.biUnion (bank M s) :=
  mem_biUnion.mpr ⟨a,ha,mem_filter.mpr ⟨hx,(label (hu ha)).2.1.trans dv⟩⟩

private theorem repeated {a b : ℕ} (ha : a ∈ U) (hb : b ∈ U) (ne : a ≠ b)
    (eq : baseLabel a = baseLabel b) (hu : U ⊆ baseHard M)
    (wi : W ⊆ Ioc s (s+M)) (wc : W.card = 2) (hw : Reserved {a,b} W) :
    W ⊆ U.biUnion (bank M s) := by
  intro x hx
  refine mem_biUnion.mpr ⟨a,ha,mem_filter.mpr ⟨wi hx,?_⟩⟩
  have px : 0 < x := (Nat.zero_le _).trans_lt (mem_Ioc.mp (wi hx)).1
  have la := label (hu ha)
  apply (Nat.factorization_le_iff_dvd la.1.ne' px.ne').mp
  intro p
  obtain ⟨f,inj,k⟩ := hw p
  have sub : ({a,b} : Finset ℕ).image f ⊆ W := image_subset_iff.mpr fun i hi => (k i hi).1
  have all : ({a,b} : Finset ℕ).image f = W :=
    eq_of_subset_of_card_le sub (by rw [card_image_iff.mpr inj,card_pair_eq_two_iff.mpr ne,wc])
  obtain ⟨u,hu',rfl⟩ := mem_image.mp (all.symm ▸ hx : x ∈ ({a,b} : Finset ℕ).image f)
  apply le_trans _ (k u hu').2
  have dv : baseLabel a ∣ u := by
    simp only [mem_insert,mem_singleton] at hu'
    rcases hu' with rfl|rfl
    · exact la.2.1
    · rw [eq]; exact (label (hu hb)).2.1
  have pos : 0 < u := la.1.trans_le (by
    have : u ∈ U := (insert_subset ha (singleton_subset_iff.mpr hb)) hu'
    exact Nat.le_of_dvd (mem_Ioc.mp (mem_filter.mp (hu this)).1).1 dv)
  exact ((Nat.factorization_le_iff_dvd la.1.ne' pos.ne').mpr dv) p

/-- If all full hits can be taken at the same site and labels are distinct,
there is room for the centre, one translate per label, and a double step
for the largest label. -/
private theorem star (hu : U ⊆ baseHard M) (ne : U.Nonempty)
    (inj : Set.InjOn baseLabel (↑U : Set ℕ)) {x : ℕ} (hx : x ∈ Ioc s (s+M))
    (all : ∀ a ∈ U, a ∣ x) :
    U.card + 2 ≤ (U.biUnion (bank M s)).card := by
  obtain ⟨a,ha,top⟩ := exists_mem_eq_sup U ne baseLabel
  let d := baseLabel a
  have pd : 0 < d := (label (hu ha)).1
  have bd : 4*d ≤ M := (label (hu ha)).2.2
  let f : ℕ → ℕ := fun k => if 2*x ≤ 2*s+M then x+k else x-k
  have range' (k : ℕ) (hk : k ≤ 2*d) : f k ∈ Ioc s (s+M) := by
    rw [mem_Ioc] at hx ⊢
    unfold f
    split <;> omega
  have fi (i j : ℕ) (hi : i ≤ 2*d) (hj : j ≤ 2*d) (h : f i = f j) : i = j := by
    rw [mem_Ioc] at hx
    unfold f at h
    split at h <;> omega
  have put (b : ℕ) (hb : b ∈ U) (k : ℕ) (hk : k ≤ 2*d) (div : baseLabel b ∣ k) :
      f k ∈ U.biUnion (bank M s) := by
    have dvd := (label (hu hb)).2.1.trans (all b hb)
    refine mem_biUnion.mpr ⟨b,hb,mem_filter.mpr ⟨range' k hk,?_⟩⟩
    unfold f
    split
    · exact dvd_add dvd div
    · exact Nat.dvd_sub dvd div
  let L := U.image baseLabel
  let T := insert 0 (insert (2*d) L)
  have lab (i : ℕ) (hi : i ∈ L) : 0 < i ∧ i ≤ d := by
    obtain ⟨u,h,rfl⟩ := mem_image.mp hi
    exact ⟨(label (hu h)).1,(le_sup (f := baseLabel) h).trans top.le⟩
  have ct : T.card = U.card+2 := by
    have out : 2*d ∉ L := fun h => by have := lab _ h; omega
    have out' : 0 ∉ insert (2*d) L := by
      intro h
      rcases mem_insert.mp h with eq|h
      · omega
      · exact (lab _ h).1.false
    rw [show T = insert 0 (insert (2*d) L) from rfl,card_insert_of_notMem out',
      card_insert_of_notMem out,show L.card = U.card from card_image_iff.mpr inj]
  have hi (i : ℕ) (h : i ∈ T) : i ≤ 2*d := by
    simp only [T,mem_insert] at h
    rcases h with rfl|rfl|h
    · omega
    · omega
    · have := lab _ h; omega
  rw [← ct]
  apply card_le_card_of_injOn f _ (fun i h j k => fi i j (hi i h) (hi j k))
  intro i h
  have k := hi i h
  change i ∈ T at h
  simp only [T,mem_insert] at h
  rcases h with rfl|rfl|h
  · exact put a ha _ k (dvd_zero _)
  · exact put a ha _ k (dvd_mul_left _ _)
  · obtain ⟨b,hb,rfl⟩ := mem_image.mp h
    exact put b hb _ k (dvd_refl _)


private theorem reserve_inside (hu : U ⊆ baseHard M) (ne : U.Nonempty)
    (ht : (U.biUnion (bank M s)).card = U.card + 1) :
    ∃ H ⊆ U, H.card = 2 ∧ ∃ W ⊆ U.biUnion (bank M s), W.card = 2 ∧ Reserved H W := by
  have pair {a b : ℕ} (ha : a ∈ U) (hb : b ∈ U) (ab : a ≠ b)
      (eq : baseLabel a = baseLabel b) :
      ∃ H ⊆ U, H.card = 2 ∧ ∃ W ⊆ U.biUnion (bank M s), W.card = 2 ∧ Reserved H W := by
    obtain ⟨W,wi,wc,hw⟩ := reserve_two s (mem_filter.mp (hu ha)).1 (mem_filter.mp (hu hb)).1 ab
    exact ⟨{a,b},insert_subset ha (singleton_subset_iff.mpr hb),card_pair_eq_two_iff.mpr ab,
      W,repeated ha hb ab eq hu wi wc hw,wc,hw⟩
  by_cases inj : Set.InjOn baseLabel (↑U : Set ℕ)
  · obtain ⟨a,ha⟩ := ne
    obtain ⟨pa,ua⟩ := mem_Ioc.mp (mem_filter.mp (hu ha)).1
    obtain ⟨x,hx,ax⟩ := Erdos708.WideTwo.one_hit s pa ua
    have miss : ¬ ∀ b ∈ U, b ∣ x := fun h => by have := star hu ⟨a,ha⟩ inj hx h; omega
    push Not at miss
    obtain ⟨b,hb,nd⟩ := miss
    obtain ⟨pb,ub⟩ := mem_Ioc.mp (mem_filter.mp (hu hb)).1
    obtain ⟨y,hy,by'⟩ := Erdos708.WideTwo.one_hit s pb ub
    have ab : a ≠ b := by rintro rfl; contradiction
    have xy : x ≠ y := by rintro rfl; contradiction
    have px : 0 < x := (Nat.zero_le _).trans_lt (mem_Ioc.mp hx).1
    have py : 0 < y := (Nat.zero_le _).trans_lt (mem_Ioc.mp hy).1
    exact ⟨{a,b},insert_subset ha (singleton_subset_iff.mpr hb),card_pair_eq_two_iff.mpr ab,
      {x,y},insert_subset (hit ha hu hx ax) (singleton_subset_iff.mpr (hit hb hu hy by')),
      card_pair_eq_two_iff.mpr xy,fun p => Erdos708.WideTwo.two_map ab xy
        (((Nat.factorization_le_iff_dvd pa.ne' px.ne').mpr ax) p)
        (((Nat.factorization_le_iff_dvd pb.ne' py.ne').mpr by') p)⟩
  · unfold Set.InjOn at inj
    push Not at inj
    obtain ⟨a,ha,b,hb,eq,ab⟩ := inj
    exact pair ha hb ab eq

private theorem surplus (h : BaseHallAt M) (s : ℕ) (hu : U ⊆ baseHard M) (ne : U.Nonempty) :
    U.card + 1 ≤ (U.biUnion (bank M s)).card := by
  have bud : U.card ≤ ∑ d ∈ U.image baseLabel, baseDemand M d := by
    apply FiniteCofactorHall.row_budget_of_fiber_caps U baseLabel (baseDemand M) _ U Subset.rfl
    exact fun _ _ => card_le_card (filter_subset_filter _ hu)
  have cnt := h s _ (ne.image baseLabel) (image_subset_image hu)
  rw [image_biUnion] at cnt
  exact (by simpa only [bank,add_comm] using (Nat.add_le_add_left bud 1).trans cnt)

private theorem match_rows (U W : Finset ℕ) (M s : ℕ)
    (enough : ∀ E ⊆ U, E.Nonempty → E.card ≤ (E.biUnion (bank M s) \ W).card) :
    ∃ f : ℕ → ℕ, Set.InjOn f (↑U : Set ℕ) ∧ ∀ a ∈ U, f a ∈ bank M s a \ W := by
  let cand (a : U) := bank M s a.val \ W
  have ok (T : Finset U) : T.card ≤ (T.biUnion cand).card := by
    by_cases ne : T.Nonempty
    · have sub : T.image Subtype.val ⊆ U := image_subset_iff.mpr fun i _ => i.property
      have c := enough _ sub (ne.image _)
      rw [card_image_of_injective _ Subtype.val_injective, image_biUnion] at c
      apply c.trans
      apply card_le_card
      intro x hx
      obtain ⟨h,nw⟩ := mem_sdiff.mp hx
      obtain ⟨a,ha,hb⟩ := mem_biUnion.mp h
      exact mem_biUnion.mpr ⟨a,ha,mem_sdiff.mpr ⟨hb,nw⟩⟩
    · simp [not_nonempty_iff_eq_empty.mp ne]
  obtain ⟨g,inj,hg⟩ := (all_card_le_biUnion_card_iff_existsInjective' cand).mp ok
  let f (a : ℕ) := if ha : a ∈ U then g ⟨a,ha⟩ else 0
  refine ⟨f,?_,?_⟩
  · intro a ha b hb h
    have hfa : f a = g ⟨a,ha⟩ := dif_pos ha
    have hfb : f b = g ⟨b,hb⟩ := dif_pos hb
    exact congrArg Subtype.val (inj (hfa.symm.trans (h.trans hfb)))
  · intro a ha
    rw [show f a = g ⟨a,ha⟩ from dif_pos ha]
    exact hg ⟨a,ha⟩

/-- A two-site assignment. The tabulated Hall hypothesis has only one unit
of surplus. The two reserved rows are chosen after the shift is known. -/
theorem two_sites (ha : A ⊆ Ioc 0 M) (big : 2 ≤ A.card) (hall : BaseHallAt M) (s : ℕ) :
    ∃ H ⊆ A, H.card = 2 ∧ ∃ W ⊆ Ioc s (s+M), W.card = 2 ∧ Reserved H W ∧
      ∃ f : ℕ → ℕ, Set.InjOn f (↑((A ∩ baseHard M) \ H) : Set ℕ) ∧
        ∀ a ∈ (A ∩ baseHard M) \ H, f a ∈ bank M s a \ W := by
  let R := A ∩ baseHard M
  let B := bank M s
  let S := R.powerset.filter (fun E => E.Nonempty ∧ (E.biUnion B).card = E.card+1)
  have bound (E : Finset ℕ) (hE : E ⊆ R) (h : E.Nonempty) :
      E.card + 1 ≤ (E.biUnion B).card :=
    surplus hall s (hE.trans inter_subset_right) h
  by_cases ne : S.Nonempty
  · obtain ⟨V,hV,small⟩ := exists_min_image S Finset.card ne
    obtain ⟨sub,nv,eq⟩ := mem_filter.mp hV
    have vs : V ⊆ R := mem_powerset.mp sub
    obtain ⟨H,hs,hc,W,ws,wc,hw⟩ := reserve_inside (vs.trans inter_subset_right) nv eq
    have wi : W ⊆ Ioc s (s+M) := by
      intro x hx
      obtain ⟨a,_,h⟩ := mem_biUnion.mp (ws hx)
      exact (mem_filter.mp h).1
    refine ⟨H,hs.trans (vs.trans inter_subset_left),hc,W,wi,wc,hw,match_rows _ _ M s ?_⟩
    intro E he en
    change E ⊆ R \ H at he
    change E.card ≤ (E.biUnion B \ W).card
    have es := he.trans sdiff_subset
    have e := bound E es en
    have u := bound (V ∪ E) (union_subset vs es) (nv.mono subset_union_left)
    rw [union_biUnion] at u
    have c := card_union_add_card_inter V E
    have d := card_union_add_card_inter (V.biUnion B) (E.biUnion B)
    have f := card_sdiff_add_card_inter (E.biUnion B) W
    have k := card_le_card (inter_subset_right (s₁ := E.biUnion B) (s₂ := W))
    have inc : E.biUnion B ∩ W ⊆ V.biUnion B ∩ E.biUnion B :=
      fun _ hx => mem_inter.mpr ⟨ws (mem_inter.mp hx).2,(mem_inter.mp hx).1⟩
    have t := card_le_card inc
    by_contra! fail
    have nx : (V ∩ E).Nonempty := card_pos.mp (by omega)
    have xs := (inter_subset_left (s₁ := V) (s₂ := E)).trans vs
    have hi := bound _ xs nx
    have inc' : (V ∩ E).biUnion B ⊆ V.biUnion B ∩ E.biUnion B := by
      intro x hx
      obtain ⟨a,ha',h⟩ := mem_biUnion.mp hx
      exact mem_inter.mpr ⟨mem_biUnion.mpr ⟨a,(mem_inter.mp ha').1,h⟩,
        mem_biUnion.mpr ⟨a,(mem_inter.mp ha').2,h⟩⟩
    have := card_le_card inc'
    have isMin := small (V ∩ E) (mem_filter.mpr ⟨mem_powerset.mpr xs,nx,by omega⟩)
    have ev := eq_of_subset_of_card_le inter_subset_left isMin
    obtain ⟨i,ih⟩ := card_pos.mp (show 0 < H.card by omega)
    have ie : i ∈ E := (mem_inter.mp (show i ∈ V ∩ E by rw [ev]; exact hs ih)).2
    exact (mem_sdiff.mp (he ie)).2 ih
  · obtain ⟨a,aa,b,ab,hn⟩ := one_lt_card.mp big
    obtain ⟨W,wi,wc,hw⟩ := reserve_two s (ha aa) (ha ab) hn
    refine ⟨{a,b},insert_subset aa (singleton_subset_iff.mpr ab),
      card_pair_eq_two_iff.mpr hn,W,wi,wc,hw,match_rows _ _ M s ?_⟩
    intro E he en
    have es : E ⊆ R := he.trans sdiff_subset
    have e := bound E es en
    have t : (E.biUnion B).card ≠ E.card + 1 :=
      fun h => ne ⟨E,mem_filter.mpr ⟨mem_powerset.mpr es,en,h⟩⟩
    have f := card_sdiff_add_card_inter (E.biUnion B) W
    have k := card_le_card (inter_subset_right (s₁ := E.biUnion B) (s₂ := W))
    change E.card ≤ (E.biUnion B \ W).card
    omega

end Erdos708.IntegralBound.Tight
