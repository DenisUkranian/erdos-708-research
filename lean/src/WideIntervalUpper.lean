import IntervalLevelCover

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

  VERIFIED: Lean 4.30.0 + Mathlib v4.30.0 compiled this exact theorem in
  GitHub Actions run 48903823304, commit
  926dd7da297feeb7a5825c417e477a1e81342921.
  The run printed:
    'cover_wide_interval_strict' depends on axioms:
      [propext, Classical.choice, Quot.sound]
  No `sorryAx` or extra assumption was present. Recheck the current branch
  with .github/workflows/wide-strict-audit.yml.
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
        have : fR b ∈ ({anchor} : Finset ℕ) := by simpa [←ee]
        exact (no this).elim
    · have har : a ∈ R := mem_erase.mpr ⟨ea,ha⟩
      by_cases eb : b = a₀
      · subst b
        have no : fR a ∉ ({anchor} : Finset ℕ) :=
          (mem_sdiff.mp (hfR a har).1).2
        have ee : fR a = anchor := by simpa [f,ea] using heq
        have : fR a ∈ ({anchor} : Finset ℕ) := by simpa [ee]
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
