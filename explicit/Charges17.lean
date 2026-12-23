import Mixed17

/-!
# Combining the charges in Proposition 1

The counting theorem isolates the structural hypotheses on the replacement
and the accounting sets from the numerical coefficients in the argument.
-/
namespace Erdos708.Records17
open Finset Erdos708.IntegralBound
noncomputable section

def highPowers (p M : ℕ) (w : ℝ) : Finset ℕ :=
  ((Icc 1 M).filter fun j => p^j ≤ M).filter fun j => 15/8 ≤ w*j

/-- Each high power contributes at least 7/8. The predecessor of the
first one covers the subtraction in the pure-power remainder. -/
theorem pure_count (p M : ℕ) {w : ℝ} (pr : p.Prime) (hw : w ≤ 1) :
    ((highPowers p M w).card : ℝ) ≤ 4*max (Root.pure p M w - (1-w)) 0 := by
  let S := (Icc 1 M).filter fun j => p^j ≤ M
  let A := highPowers p M w
  let f (j : ℕ) := Root.layer (w*j)
  by_cases h : A.Nonempty
  · let j := A.min' h
    have hj : j ∈ A := min'_mem A h
    obtain ⟨hjS,high⟩ := mem_filter.mp hj
    obtain ⟨hI,fit⟩ := mem_filter.mp hjS
    have j2 : 2 ≤ j := by
      by_contra! lt
      have hj1 := (mem_Icc.mp hI).1
      rw [show j = 1 by omega,Nat.cast_one,mul_one] at high
      linarith
    have pred : j-1 ∈ S := by
      have le := (mem_Icc.mp hI).2
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,
        (Nat.pow_le_pow_right pr.pos (Nat.sub_le j 1)).trans fit⟩
    have fresh : j-1 ∉ A := by
      intro hm
      have he : j ≤ j-1 := min'_le A _ hm
      omega
    have sub : insert (j-1) A ⊆ S := insert_subset_iff.mpr ⟨pred,filter_subset _ _⟩
    have paid : f (j-1) + (∑ i ∈ A, f i) ≤ Root.pure p M w := by
      rw [← sum_insert fresh]
      exact sum_le_sum_of_subset_of_nonneg sub
        (fun i _ _ => le_min zero_le_one (le_max_right _ _))
    have hpred : 7/8 - w ≤ f (j-1) := by
      have nn : 0 ≤ w := by
        by_contra! bad
        linarith [mul_nonpos_of_nonpos_of_nonneg bad.le (Nat.cast_nonneg (α := ℝ) j)]
      apply le_min (by linarith)
      apply le_max_of_le_left
      rw [Nat.cast_sub (by omega : 1 ≤ j),Nat.cast_one,mul_sub,mul_one]
      linarith
    have many : (A.card : ℝ)*(7/8) ≤ ∑ i ∈ A, f i := by
      rw [← nsmul_eq_mul, ← sum_const]
      apply sum_le_sum
      intro i hi
      have t : 15/8 ≤ w*i := (mem_filter.mp hi).2
      exact le_min (by norm_num) (le_max_of_le_left (by linarith))
    have count : 1 ≤ (A.card : ℝ) := by
      exact_mod_cast (show 1 ≤ A.card from card_pos.mpr h)
    change (A.card : ℝ) ≤ _
    linarith only [paid,hpred,many,count,le_max_left (Root.pure p M w - (1-w)) 0]
  · change (A.card : ℝ) ≤ _
    rw [not_nonempty_iff_eq_empty.mp h,card_empty,Nat.cast_zero]
    exact mul_nonneg (by norm_num) (le_max_right _ _)

theorem small_count {P : Finset ℕ} (pr : ∀ p ∈ P, Nat.Prime p) :
    (P.filter (fun p => p ≤ 37)).card ≤ 12 := by
  let L := (range 38).filter Nat.Prime
  have size : L.card = 12 := by decide +kernel
  rw [← size]
  apply card_le_card
  intro p hp
  obtain ⟨hm,hl⟩ := mem_filter.mp hp
  exact mem_filter.mpr ⟨mem_range.mpr (by omega),pr p hm⟩

/-- Combined cost over the pure powers and all mixed fibers at q≤37.
The set F q contains exactly the mixed terms charged at q in an application. -/
theorem power_budget {P : Finset ℕ} {M : ℕ} {z : ℕ → ℝ}
    (F : ℕ → Finset ℕ) (pr : ∀ p ∈ P, Nat.Prime p) (up : ∀ p ∈ P, z p ≤ 1)
    (cost : ∀ q ∈ P, q ≤ 37 → ∀ a ∈ F q, 1/4 ≤ Root.loss P z a ∧
      (1-z q)-1/8 ≤ Root.loss P z a) :
    (∑ p ∈ P, ((highPowers p M (z p)).card : ℝ)) +
      (∑ p ∈ P.filter (fun p => p ≤ 37), ((F p).card : ℝ)) ≤
      18 + 4 * (∑ p ∈ P, max (Root.pure p M (z p) +
        (∑ a ∈ F p, Root.loss P z a) - (1-z p)) 0) := by
  let X (p : ℕ) := Root.pure p M (z p)
  let H := Root.loss P z
  let R (p : ℕ) := max (X p - (1-z p)) 0
  let J (p : ℕ) := max (X p + (∑ a ∈ F p, H a) - (1-z p)) 0
  let Q := P.filter (fun p => p ≤ 37)
  have sub : Q ⊆ P := filter_subset _ _
  have inc (p : ℕ) : R p ≤ J p := by
    apply max_le_max _ le_rfl
    exact sub_le_sub (le_add_of_nonneg_right
      (sum_nonneg fun a _ => Root.loss_nonneg P z a)) le_rfl
  have ht : (∑ p ∈ Q, ((F p).card : ℝ)) + 4*(∑ p ∈ Q, R p) ≤ 18 + 4*(∑ p ∈ Q, J p) := by
    apply small_mix_count (small_count pr) F H X (fun p => 1-z p)
    · intro p _
      exact sum_nonneg fun _ _ => le_min zero_le_one (le_max_right _ _)
    · intro p hp
      exact cost p (mem_filter.mp hp).1 (mem_filter.mp hp).2
  have hoff : (∑ p ∈ P \ Q, R p) ≤ ∑ p ∈ P \ Q, J p := sum_le_sum fun p _ => inc p
  have hfull : (∑ p ∈ P, ((highPowers p M (z p)).card : ℝ)) ≤ 4*(∑ p ∈ P, R p) := by
    rw [mul_sum]
    exact sum_le_sum fun p hp => pure_count p M (pr p hp) (up p hp)
  rw [← sum_sdiff (f := R) sub] at hfull
  change _ ≤ 18 + 4 * (∑ p ∈ P, J p)
  rw [← sum_sdiff (f := J) sub]
  linarith only [ht,hoff,hfull]


def pairRows (P A : Finset ℕ) (z : ℕ → ℝ) : Finset ℕ :=
  A.filter fun a => ∃ p ∈ P, ∃ q ∈ P, p ≠ q ∧ a = p*q ∧ 15/8 ≤ z p + z q

def pureRows (M : ℕ) (P : Finset ℕ) (z : ℕ → ℝ) : Finset ℕ :=
  P.biUnion (fun p => (highPowers p M (z p)).image fun j => p^j)

def smallRows (P : Finset ℕ) (F : ℕ → Finset ℕ) : Finset ℕ :=
  (P.filter fun p => p ≤ 37).biUnion F

def shortfall (A P : Finset ℕ) (z : ℕ → ℝ) (b : ℕ → ℕ) : ℝ :=
  (∑ a ∈ A, max (2 - Root.mass P z (b a)) 0)/10

def mixedRemainder (P : Finset ℕ) (M : ℕ) (z : ℕ → ℝ) (F : ℕ → Finset ℕ) : ℝ :=
  ∑ p ∈ P, max (Root.pure p M (z p) + (∑ a ∈ F p, Root.loss P z a) - (1-z p)) 0

theorem mixed_dominates (P : Finset ℕ) (M : ℕ) (z : ℕ → ℝ) (F : ℕ → Finset ℕ) :
    Root.remainder P z M ≤ mixedRemainder P M z F := by
  apply sum_le_sum
  intro p hp
  apply max_le_max _ le_rfl
  exact sub_le_sub (le_add_of_nonneg_right (sum_nonneg fun a _ => Root.loss_nonneg P z a)) le_rfl

theorem power_rows {P : Finset ℕ} {M : ℕ} {z : ℕ → ℝ}
    (F : ℕ → Finset ℕ) (pr : ∀ p ∈ P, Nat.Prime p) (up : ∀ p ∈ P, z p ≤ 1)
    (cost : ∀ q ∈ P, q ≤ 37 → ∀ a ∈ F q, 1/4 ≤ Root.loss P z a ∧
      (1-z q)-1/8 ≤ Root.loss P z a) :
    ((pureRows M P z).card : ℝ) + (smallRows P F).card ≤
      18 + 4 * mixedRemainder P M z F := by
  have h₁ : (pureRows M P z).card ≤ ∑ p ∈ P, (highPowers p M (z p)).card :=
    card_biUnion_le.trans (sum_le_sum fun _ _ => card_image_le)
  have h₂ : (smallRows P F).card ≤ ∑ p ∈ P.filter (fun p => p ≤ 37), (F p).card :=
    card_biUnion_le
  apply le_trans _ (power_budget (M := M) F pr up cost)
  exact_mod_cast Nat.add_le_add h₁ h₂

theorem low_rows {P A : Finset ℕ} {z : ℕ → ℝ} {b : ℕ → ℕ}
    (mono : ∀ a ∈ A, Root.mass P z (b a) ≤ Root.mass P z a) :
    ((A.filter fun a => Root.mass P z a < 15/8).card : ℝ) ≤
      80 * shortfall A P z b := by
  let L := A.filter fun a => Root.mass P z a < 15/8
  have h : (L.card : ℝ)*(1/8) ≤ (∑ a ∈ A, max (2-Root.mass P z (b a)) 0) := by
    rw [← nsmul_eq_mul, ← sum_const]
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg
      (show L ⊆ A from filter_subset _ _) (fun _ _ _ => le_max_right _ _))
    apply sum_le_sum
    intro a ha
    obtain ⟨hm,hl⟩ := mem_filter.mp ha
    exact le_max_of_le_left (by linarith only [hl,mono a hm])
  unfold shortfall
  change (L.card : ℝ) ≤ _
  linarith only [h]

theorem card_loss {P T : Finset ℕ} {z : ℕ → ℝ} :
    ((T.filter fun a => 1/20 ≤ Root.loss P z a).card : ℝ) ≤
      20*(∑ a ∈ T, Root.loss P z a) := by
  let S := T.filter fun a => 1/20 ≤ Root.loss P z a
  have h : (S.card : ℝ)*(1/20) ≤ (∑ a ∈ T, Root.loss P z a) := by
    rw [← nsmul_eq_mul, ← sum_const]
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg
      (show S ⊆ T from filter_subset _ _) (fun a _ _ => Root.loss_nonneg P z a))
    exact sum_le_sum fun _ ha => (mem_filter.mp ha).2
  change (S.card : ℝ) ≤ _
  linarith only [h]


private theorem cover_count {A L D G S E O B R : Finset ℕ} {f : ℕ → ℕ}
    (cover : A ⊆ L ∪ D ∪ G ∪ S ∪ E ∪ O ∪ B)
    (inj : Set.InjOn f B) (extra : B.image f ⊆ E ∪ R) :
    (A.card : ℝ) ≤ L.card + (D.card : ℝ) + G.card + S.card + 2*E.card + O.card + R.card := by
  have h := card_le_card cover
  have he := card_le_card extra
  rw [card_image_of_injOn inj] at he
  have h₁ := card_union_le L D
  have h₂ := card_union_le (L ∪ D) G
  have h₃ := card_union_le (L ∪ D ∪ G) S
  have h₄ := card_union_le (L ∪ D ∪ G ∪ S) E
  have h₅ := card_union_le (L ∪ D ∪ G ∪ S ∪ E) O
  have h₆ := card_union_le (L ∪ D ∪ G ∪ S ∪ E ∪ O) B
  have h₇ := card_union_le E R
  exact_mod_cast (show A.card ≤ L.card + D.card + G.card + S.card + 2*E.card + O.card + R.card
    by omega)

/-- Proposition 1 under structural input hypotheses. The family F q
consists of loss-charged mixed powers, B contains the rows with a
replacement, and T is the residual set in the definition of X. -/
theorem aggregate {δ M : ℕ} {A P T B : Finset ℕ} {z : ℕ → ℝ}
    (F : ℕ → Finset ℕ) (b f : ℕ → ℕ)
    (hδ : 0 < δ) (hM : 2304 ≤ M)
    (pr : ∀ p ∈ P, Nat.Prime p) (hz : ∀ p ∈ P, 0 ≤ z p ∧ z p ≤ 1)
    (aM : A ⊆ Ioc 0 M) (mono : ∀ a ∈ A, Root.mass P z (b a) ≤ Root.mass P z a)
    (cost : ∀ q ∈ P, q ≤ 37 → ∀ a ∈ F q, 1/4 ≤ Root.loss P z a ∧
      (1-z q)-1/8 ≤ Root.loss P z a)
    (cover : ∀ a ∈ A, 15/8 ≤ Root.mass P z a → (¬ ∃ d, IsRecord δ M P z (a,d)) →
      a ∈ pureRows M P z ∨ a ∈ smallRows P F ∨ a ∈ B ∨ a ∈ T ∨ a ∈ pairRows P A z)
    (inj : Set.InjOn f B) (inT : ∀ a ∈ B, f a ∈ T)
    (recs : ∀ a ∈ B, Root.loss P z (f a) < 1/20 →
      ∃ d e : ℕ, d ≠ e ∧ IsRecord δ M P z (f a,d) ∧ IsRecord δ M P z (f a,e))
    {J e q : ℝ} (hJ : mixedRemainder P M z F ≤ J) (he : J ≤ e)
    (budget : e ≤ 28/25 * δ + 1/2)
    (hq : ((partners M P z).card : ℝ) ≤ q) :
    ∃ U : Finset (ℕ × ℕ), (∀ u ∈ U, IsRecord δ M P z u) ∧
      (A.card : ℝ) ≤ (U.card : ℝ) + 18 + 80*shortfall A P z b +
      40*(∑ a ∈ T, Root.loss P z a) + (4 + 8/5*(q + 4/5*e))*J := by
  classical
  let L := A.filter fun a => Root.mass P z a < 15/8
  let D := pairRows P A z
  let G := pureRows M P z
  let S := smallRows P F
  let E := T.filter fun a => 1/20 ≤ Root.loss P z a
  let O := A.filter fun a => ∃ d, IsRecord δ M P z (a,d)
  let R := (B.image f).filter fun a => Root.loss P z a < 1/20
  have pureJ := (mixed_dominates P M z F).trans hJ
  have hs := small_prices_of_remainder hM (pureJ.trans (he.trans budget))
  have sub : A ⊆ L ∪ D ∪ G ∪ S ∪ E ∪ O ∪ B := by
    intro a ha
    simp only [mem_union]
    by_cases lo : Root.mass P z a < 15/8
    · have : a ∈ L := mem_filter.mpr ⟨ha,lo⟩
      tauto
    by_cases mark : ∃ d, IsRecord δ M P z (a,d)
    · have : a ∈ O := mem_filter.mpr ⟨ha,mark⟩
      tauto
    have cases : a ∈ G ∨ a ∈ S ∨ a ∈ B ∨ a ∈ T ∨ a ∈ D :=
      cover a ha (not_lt.mp lo) mark
    have rest : a ∈ T → a ∈ E ∨ a ∈ D := by
      intro ht
      rcases le_or_gt (1/20) (Root.loss P z a) with h|h
      · exact Or.inl (mem_filter.mpr ⟨ht,h⟩)
      obtain ⟨lap,fit⟩ := mem_Ioc.mp (aM ha)
      obtain ⟨p,hp,r,hr,pp,rr,ne,eq,_,_⟩ :=
        unmarked_pair hδ hs hz lap fit (not_lt.mp lo) h mark
      rw [eq,Root.mass_mul P z pp.ne_zero rr.ne_zero,
        Root.prime_mass P z pp,Root.prime_mass P z rr,if_pos hp,if_pos hr] at lo
      exact Or.inr (mem_filter.mpr ⟨ha,p,hp,r,hr,ne,eq,not_lt.mp lo⟩)
    tauto
  have extra : B.image f ⊆ E ∪ R := by
    intro a ha
    rcases le_or_gt (1/20) (Root.loss P z a) with h|h
    · obtain ⟨t,ht,rfl⟩ := mem_image.mp ha
      exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨inT t ht,h⟩))
    · exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨ha,h⟩))
  have first (a : ℕ) (ha : a ∈ O) : ∃ d, IsRecord δ M P z (a,d) := (mem_filter.mp ha).2
  have second (a : ℕ) (ha : a ∈ R) :
      ∃ d e : ℕ, d ≠ e ∧ IsRecord δ M P z (a,d) ∧ IsRecord δ M P z (a,e) := by
    obtain ⟨hm,h⟩ := mem_filter.mp ha
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hm
    exact recs t ht h
  obtain ⟨U,hu,all⟩ := disjoint_records first second
  refine ⟨U,all,?_⟩
  have low : (L.card : ℝ) ≤ 80*shortfall A P z b := low_rows mono
  have pairs : (D.card : ℝ) ≤ 8/5*(q + 4/5*e)*J :=
    pair_budget M pr (fun p hp => (hz p hp).2) (fun a ha =>
      ⟨(mem_Ioc.mp (aM (mem_filter.mp ha).1)).2,(mem_filter.mp ha).2⟩) pureJ he hq
  have powers : (G.card : ℝ) + S.card ≤ 18 + 4*mixedRemainder P M z F :=
    power_rows F pr (fun p hp => (hz p hp).2) cost
  have loss : (E.card : ℝ) ≤ 20*(∑ a ∈ T, Root.loss P z a) := card_loss
  rw [hu,Nat.cast_add]
  linarith only [cover_count sub inj extra,low,pairs,powers,hJ,loss]

end
end Erdos708.Records17
