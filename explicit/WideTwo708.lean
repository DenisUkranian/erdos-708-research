import RootRecords
import IntervalLevelCover

/-!
# Two reserved inputs in the wide range

Adapted from Denis Paliy's WideIntervalUpper.lean, revision 9726e36.
The private crossing and placement lemmas are included here to keep
the original development unchanged. The assignment of the two
reserved entries depends on the prime but not on its exponent.
-/
namespace Erdos708.WideTwo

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


private theorem gcd_bound {a b M : ℕ} (ha : 0 < a) (haM : a ≤ M)
    (hb : 0 < b) (hbM : b ≤ M) (ne : a ≠ b) : 2*Nat.gcd a b ≤ M := by
  have aux (d i : ℕ) (pos : 0 < i) (up : i ≤ M) (div : d ∣ i)
      (small : M < 2*d) : i = d := by
    obtain ⟨k,hk⟩ := div
    have kpos : 0 < k := Nat.pos_of_mul_pos_left (hk ▸ pos : 0 < d*k)
    have : k = 1 := by
      by_contra! notOne
      have h := Nat.mul_le_mul_left d (show 2 ≤ k by omega)
      omega
    rw [hk,this,mul_one]
  by_contra! small
  exact ne ((aux _ a ha haM (Nat.gcd_dvd_left a b) small).trans
    (aux _ b hb hbM (Nat.gcd_dvd_right a b) small).symm)

private theorem one_hit (s : ℕ) {m M : ℕ} (hm : 0 < m) (le : m ≤ M) :
    ∃ x ∈ Ioc s (s+M), m ∣ x := by
  refine ⟨m*(s/m+1), mem_Ioc.mpr ⟨?_,?_⟩, dvd_mul_right _ _⟩
  · rw [mul_comm,← Nat.div_lt_iff_lt_mul hm]
    exact Nat.lt_succ_self _
  · rw [Nat.mul_add,mul_one]
    exact Nat.add_le_add (Nat.mul_div_le _ _) le

private theorem two_map {a b x y p : ℕ} (ha : a ≠ b) (hx : x ≠ y)
    (ax : a.factorization p ≤ x.factorization p)
    (by' : b.factorization p ≤ y.factorization p) :
    ∃ f : ℕ → ℕ, Set.InjOn f (↑({a,b} : Finset ℕ) : Set ℕ) ∧
      ∀ u ∈ ({a,b} : Finset ℕ), f u ∈ ({x,y} : Finset ℕ) ∧
        u.factorization p ≤ (f u).factorization p := by
  refine ⟨fun u => if u = a then x else y,?_,?_⟩
  · intro i hi j hj h
    change i ∈ ({a,b} : Finset ℕ) at hi
    change j ∈ ({a,b} : Finset ℕ) at hj
    simp only [mem_insert,mem_singleton] at hi hj
    rcases hi with rfl|rfl <;> rcases hj with rfl|rfl <;> simp_all [Ne.symm ha,Ne.symm hx]
  · intro i hi
    simp only [mem_insert,mem_singleton] at hi
    rcases hi with rfl|rfl <;> simp_all [Ne.symm ha,Ne.symm hx]

/-- Select two sites simultaneously for all primes. If the initial
multiples collide, add a second multiple of the gcd. -/
theorem reserve_two {a b M : ℕ} (s : ℕ) (ha : a ∈ Ioc 0 M)
    (hb : b ∈ Ioc 0 M) (ne : a ≠ b) :
    ∃ W ⊆ Ioc s (s+M), W.card = 2 ∧
      ∀ p : ℕ, ∃ f : ℕ → ℕ, Set.InjOn f (↑({a,b} : Finset ℕ) : Set ℕ) ∧
        ∀ i ∈ ({a,b} : Finset ℕ), f i ∈ W ∧ i.factorization p ≤ (f i).factorization p := by
  obtain ⟨pa,ua⟩ := mem_Ioc.mp ha
  obtain ⟨pb,ub⟩ := mem_Ioc.mp hb
  obtain ⟨x,hx,ax⟩ := one_hit s pa ua
  obtain ⟨y,hy,by'⟩ := one_hit s pb ub
  have xp : 0 < x := (Nat.zero_le _).trans_lt (mem_Ioc.mp hx).1
  have yp : 0 < y := (Nat.zero_le _).trans_lt (mem_Ioc.mp hy).1
  have valA := (Nat.factorization_le_iff_dvd pa.ne' xp.ne').mpr ax
  have valB := (Nat.factorization_le_iff_dvd pb.ne' yp.ne').mpr by'
  by_cases eq : x = y
  · subst y
    let d := Nat.gcd a b
    have dp : 0 < d := Nat.gcd_pos_of_pos_left b pa
    have lo := gcd_bound pa ua pb ub ne
    have cnt := countMultiples s M d dp
    have fit : 2 ≤ M/d := (Nat.le_div_iff_mul_le dp).mpr lo
    have floors : s/d + M/d ≤ (s+M)/d := Nat.div_add_div_le_add_div
    have room : ({x} : Finset ℕ).card <
        ((Ioc s (s+M)).filter fun i => d ∣ i).card := by rw [card_singleton]; omega
    obtain ⟨w,hw,nw⟩ := exists_mem_notMem_of_card_lt_card room
    obtain ⟨hw',dw⟩ := mem_filter.mp hw
    have wx : w ≠ x := fun e => nw (mem_singleton.mpr e)
    have wp : 0 < w := (Nat.zero_le _).trans_lt (mem_Ioc.mp hw').1
    have valD := (Nat.factorization_le_iff_dvd dp.ne' wp.ne').mpr dw
    refine ⟨{x,w},insert_subset hx (singleton_subset_iff.mpr hw'),
      card_pair_eq_two_iff.mpr wx.symm,?_⟩
    intro p
    have mn : min (a.factorization p) (b.factorization p) ≤ w.factorization p := by
      have step := valD p
      unfold d at step
      rw [Nat.factorization_gcd pa.ne' pb.ne'] at step
      exact step
    rcases le_total (b.factorization p) (a.factorization p) with h | h
    · exact two_map ne wx.symm (valA p) ((min_eq_right h).symm.le.trans mn)
    · rw [show ({x,w}:Finset ℕ) = {w,x} from pair_comm _ _]
      exact two_map ne wx ((min_eq_left h).symm.le.trans mn) (valB p)
  · exact ⟨{x,y},insert_subset hx (singleton_subset_iff.mpr hy),
      card_pair_eq_two_iff.mpr eq, fun p => two_map ne eq (valA p) (valB p)⟩

/-- Wide-interval bound with two reserved entries. -/
theorem cover_wide_two {A : Finset ℕ} {s M : ℕ}
    (hAM : A ⊆ Ioc 0 M) (hn : 2 ≤ A.card)
    (wide : 2*A.card^3 ≤ M) :
    ∃ C ⊆ Ioc s (s+M), C.card + 2 ≤ 2*A.card ∧
      (∏ a ∈ A,a) ∣ ∏ c ∈ C,c := by
  classical
  obtain ⟨a₀,ha₀,b₀,hb₀,ne⟩ := one_lt_card.mp hn
  let K : Finset ℕ := {a₀,b₀}
  let R := A \ K
  let I := Ioc s (s+M)
  have rsub : R ⊆ A := sdiff_subset
  have ksub : K ⊆ A := insert_subset ha₀ (singleton_subset_iff.mpr hb₀)
  have rcard : R.card + 2 = A.card := by
    have h := card_sdiff_add_card_eq_card ksub
    rwa [show K.card = 2 from card_pair_eq_two_iff.mpr ne] at h
  obtain ⟨W,wI,wcard,anchors⟩ := reserve_two s (hAM ha₀) (hAM hb₀) ne
  choose gK injK hitK using anchors
  have pos : 0 < A.card := by omega
  have row (a : R) := split_blocks
    (mem_Ioc.mp (hAM (rsub a.property))).1.ne'
    (mem_Ioc.mp (hAM (rsub a.property))).2 pos wide
  choose second chosen firstBudget secondBudget using row
  let S (a : ℕ) := if ha : a ∈ R then second ⟨a,ha⟩ else ∅
  have rowSub (a : ℕ) (ha : a ∈ R) : S a ⊆ a.primeFactors := by
    simpa only [S, dif_pos ha] using chosen ⟨a,ha⟩
  let w₁ (a : ℕ) := ∏ p ∈ a.primeFactors \ S a, p^a.factorization p
  let w₂ (a : ℕ) := ∏ p ∈ S a, p^a.factorization p
  have wpos (a : ℕ) (F : Finset ℕ) (hF : F ⊆ a.primeFactors) :
      0 < ∏ p ∈ F, p^a.factorization p :=
    prod_pos fun p hp => pow_pos (Nat.prime_of_mem_primeFactors (hF hp)).pos _
  have fcapacity : ∀ a ∈ R,
      (R.card + W.card)*w₁ a ≤ M := by
    intro a ha
    have cost := firstBudget ⟨a,ha⟩
    have eqsize : R.card + W.card = A.card := by
      simpa only [wcard] using rcard
    rw [eqsize]
    simpa only [w₁,S,dif_pos ha] using cost
  obtain ⟨fR, finjR, hfR⟩ := placeBlocks R W s M w₁
    (fun a _ => wpos a _ sdiff_subset) fcapacity
  let F := W ∪ R.image fR
  have fI : F ⊆ I := union_subset wI (by
    intro i hi
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hi
    exact (mem_sdiff.mp (hfR a ha).1).1)
  have fcard : F.card ≤ A.card := by
    have h := card_union_le W (R.image fR)
    rw [card_image_of_injOn finjR] at h
    exact h.trans (by omega)
  let f (p a : ℕ) := if a ∈ K then gK p a else fR a
  have finj (p : ℕ) : Set.InjOn (f p) (A : Set ℕ) := by
    intro a ha b hb heq
    by_cases ea : a ∈ K <;> by_cases eb : b ∈ K
    · rw [show f p a = gK p a from if_pos ea,show f p b = gK p b from if_pos eb] at heq
      exact injK p ea eb heq
    · rw [show f p a = gK p a from if_pos ea,show f p b = fR b from if_neg eb] at heq
      have no := (mem_sdiff.mp (hfR b (mem_sdiff.mpr ⟨hb,eb⟩)).1).2
      exact (no (heq ▸ (hitK p a ea).1)).elim
    · rw [show f p a = fR a from if_neg ea,show f p b = gK p b from if_pos eb] at heq
      have no := (mem_sdiff.mp (hfR a (mem_sdiff.mpr ⟨ha,ea⟩)).1).2
      exact (no (heq.symm ▸ (hitK p b eb).1)).elim
    · rw [show f p a = fR a from if_neg ea,show f p b = fR b from if_neg eb] at heq
      exact finjR (mem_sdiff.mpr ⟨ha,ea⟩) (mem_sdiff.mpr ⟨hb,eb⟩) heq
  have memberF (p a : ℕ) (ha : a ∈ A) : f p a ∈ F := by
    by_cases h : a ∈ K
    · rw [show f p a = gK p a from if_pos h]
      exact mem_union_left _ (hitK p a h).1
    · rw [show f p a = fR a from if_neg h]
      exact mem_union_right _ (mem_image_of_mem _ (mem_sdiff.mpr ⟨ha,h⟩))
  let G := R.filter (fun a => 2*A.card*w₂ a ≤ M)
  have gsub : G ⊆ R := filter_subset _ _
  have gbsub : G ⊆ A := gsub.trans rsub
  obtain ⟨g,ginj,hg⟩ := placeBlocks G F s M w₂
    (fun a ha => wpos a _ (rowSub a (gsub ha))) (fun a ha => by
      have hcost := (mem_filter.mp ha).2
      have gc : G.card ≤ A.card := card_le_card gbsub
      exact (Nat.mul_le_mul_right _ (by omega : G.card+F.card ≤ 2*A.card)).trans hcost)
  let B := F ∪ G.image g
  have bI : B ⊆ I := union_subset fI (by
    intro b hb
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hb
    exact (mem_sdiff.mp (hg a ha).1).1)
  have bCost : B.card ≤ A.card + G.card := by
    unfold B
    exact (card_union_le _ _).trans (Nat.add_le_add fcard card_image_le)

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
  have fval {p a : ℕ} (ha : a ∈ A) (hp : p ∈ a.primeFactors) (hs : p ∉ S a) :
      a.factorization p ≤ (f p a).factorization p := by
    by_cases h : a ∈ K
    · rw [show f p a = gK p a from if_pos h]
      exact (hitK p a h).2
    · rw [show f p a = fR a from if_neg h]
      have spec := hfR a (mem_sdiff.mpr ⟨ha,h⟩)
      exact layer (mem_sdiff.mp spec.1).1 (mem_sdiff.mpr ⟨hp,hs⟩)
        (Nat.prime_of_mem_primeFactors hp) spec.2
  let loc (p : ℕ) (x : ℕ × ℕ) := if x.2 ∈ S x.1 then g x.1 else f p x.1
  have credit (p : ℕ) (_ : p ∈ T.image Prod.snd) (j : ℕ) :
      chargeCount paid Prod.snd exponent p j ≤ level B (value p) j := by
    unfold chargeCount level
    apply card_le_card_of_injOn (loc p)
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
      · have fb : f p x.1 ∈ B := mem_union_left _ (memberF p x.1 aA)
        have bp : x.2 = p := base
        have ps : p ∉ S x.1 := bp ▸ hs
        have px : p ∈ x.1.primeFactors := bp ▸ (atom.mp hT).2
        have hval := fval aA px ps
        have tot : j ≤ (f p x.1).factorization p := (bp ▸ jx : j ≤ x.1.factorization p).trans hval
        exact mem_filter.mpr ⟨by simpa only [loc,if_neg hs] using fb,by
          simpa only [loc,if_neg hs,value] using tot⟩
    · intro x hx y hy eq
      obtain ⟨hx, xp, _⟩ := mem_filter.mp hx
      obtain ⟨hy, yp, _⟩ := mem_filter.mp hy
      obtain ⟨xt, xa⟩ := mem_filter.mp hx
      obtain ⟨yt, ya⟩ := mem_filter.mp hy
      have xy : x.2 = y.2 := xp.trans yp.symm
      by_cases xs : x.2 ∈ S x.1 <;> by_cases ys : y.2 ∈ S y.1
      · rw [show loc p x = g x.1 from if_pos xs, show loc p y = g y.1 from if_pos ys] at eq
        exact Prod.ext (ginj (xa.resolve_left (not_not_intro xs))
          (ya.resolve_left (not_not_intro ys)) eq) xy
      · have xf := (mem_sdiff.mp (hg x.1 (xa.resolve_left (not_not_intro xs))).1).2
        have yf : f p y.1 ∈ F := memberF p y.1 (atom.mp yt).1
        rw [show loc p x = g x.1 from if_pos xs, show loc p y = f p y.1 from if_neg ys] at eq
        exact (xf (by rwa [eq])).elim
      · have yf := (mem_sdiff.mp (hg y.1 (ya.resolve_left (not_not_intro ys))).1).2
        have xf : f p x.1 ∈ F := memberF p x.1 (atom.mp xt).1
        rw [show loc p x = f p x.1 from if_neg xs, show loc p y = g y.1 from if_pos ys] at eq
        exact (yf (by rwa [← eq])).elim
      · rw [show loc p x = f p x.1 from if_neg xs, show loc p y = f p y.1 from if_neg ys] at eq
        exact Prod.ext (finj p (atom.mp xt).1 (atom.mp yt).1 eq) xy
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

end Erdos708.WideTwo

namespace Erdos708.IntegralBound.Root
open Finset

theorem Record.cubic17 {n M s : ℕ} {A : Finset ℕ} (r : Record 17 n A M s)
    (one : deficit n = 1) : M < 2*n^3 := by
  by_contra! wide
  have hn : 290 ≤ n := r.big
  rw [← r.size] at wide
  have sub : A ⊆ Ioc 0 M := fun i hi => mem_Ioc.mpr
    ⟨(by have := (r.bound i hi).1; omega),(r.bound i hi).2⟩
  obtain ⟨C,CI,saved,dvd⟩ := Erdos708.WideTwo.cover_wide_two (s := s) sub
    (by rw [r.size]; omega) wide
  have l := Nat.sInf_le (s := coverSizes A M s) (m := C.card) ⟨C,CI,rfl,dvd⟩
  change tau A M s ≤ C.card at l
  rw [r.attains] at l
  rw [r.size] at saved
  unfold deficit at one
  omega

end Erdos708.IntegralBound.Root
