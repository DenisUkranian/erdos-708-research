import Finite17
import Records17

/-!
# High-weight inputs with small loss

We select a single record in Proposition 1 of the effective supplement.
A prime repeated in the input always gives a small loss of capped weight
upon removing one occurrence. Thus any unmarked input satisfying the
weight and loss inequalities must be squarefree, where counting the
contributions of three or more primes gives a contradiction.
-/

namespace Erdos708.Records17
open Finset Erdos708.IntegralBound
noncomputable section

/-- The small-prime hypotheses in the paragraph before Lemma 6. -/
def SmallPrices (δ : ℕ) (P : Finset ℕ) (z : ℕ → ℝ) : Prop :=
  (δ = 1 → (2 ∈ P → z 2 ≤ 1/5) ∧ (3 ∈ P → z 3 ≤ 8/25)) ∧
  (2 ≤ δ → δ ≤ 5 → 2 ∈ P → z 2 ≤ 13/40)

theorem small_prices_cutoff {δ p : ℕ} {P : Finset ℕ} {z : ℕ → ℝ}
    (hδ : 0 < δ) (hsmall : SmallPrices δ P z) (hp : p ∈ P)
    (ht : 1/4 < threshold δ p) : z p + threshold δ p ≤ 33/40 := by
  unfold threshold at ht ⊢
  split_ifs with h₁ h₂
  · obtain ⟨rfl,rfl⟩ := h₁
    linarith [(hsmall.1 rfl).1 hp]
  · rcases h₂ with ⟨rfl,h⟩|⟨rfl,rfl⟩
    · linarith [hsmall.2 (by omega) (by omega) hp]
    · linarith [(hsmall.1 rfl).2 hp]
  · split_ifs at ht
    linarith

theorem threshold_le (δ p : ℕ) : threshold δ p ≤ 5/8 := by
  unfold threshold
  split_ifs <;> norm_num

theorem score_of_capped {δ p a : ℕ} {P : Finset ℕ} {z : ℕ → ℝ}
    (hc : 1 + threshold δ p ≤ hotCapped P z a) : threshold δ p ≤ score P z a := by
  have ht := threshold_le δ p
  exact le_min (by linarith) (le_max_of_le_left (by linarith))

theorem loss_to_cap {a : ℕ} {P : Finset ℕ} {z : ℕ → ℝ}
    (hm : 15/8 ≤ Root.mass P z a) (hl : Root.loss P z a < 1/20) :
    73/40 < hotCapped P z a := by
  have h : 7/8 ≤ Root.layer (Root.mass P z a) :=
    le_min (by norm_num) (le_max_of_le_left (by linarith))
  unfold Root.loss at hl
  have hc : 33/40 < Root.layer (hotCapped P z a) := by linarith
  unfold Root.layer at hc
  rcases lt_max_iff.mp (lt_min_iff.mp hc).2 with h'|h' <;> linarith

theorem remove_outside {P : Finset ℕ} {z : ℕ → ℝ} {p d : ℕ}
    (pr : p.Prime) (hd : 0 < d) (hp : p ∉ P) :
    hotCapped P z (p*d) = hotCapped P z d := by
  apply sum_congr rfl
  intro q hq
  have ne : q ≠ p := by rintro rfl; exact hp hq
  simp [Nat.factorization_mul pr.ne_zero hd.ne',pr.factorization,ne]

theorem remove_inside {P : Finset ℕ} {z : ℕ → ℝ} {p d : ℕ}
    (pr : p.Prime) (hd : 0 < d) (hp : p ∈ P) :
    hotCapped P z (p*d) - hotCapped P z d =
    min 1 (z p * (1 + d.factorization p : ℝ)) - min 1 (z p * (d.factorization p : ℝ)) := by
  have he : hotCapped (P.erase p) z (p*d) = hotCapped (P.erase p) z d :=
    remove_outside pr hd (notMem_erase _ _)
  unfold hotCapped at he ⊢
  rw [← sum_erase_add _ _ hp, ← sum_erase_add P (fun q => min 1 (z q * (d.factorization q : ℝ))) hp, he]
  simp [Nat.factorization_mul pr.ne_zero hd.ne',pr.factorization]

theorem remove_cost {P : Finset ℕ} {z : ℕ → ℝ} {p d : ℕ}
    (pr : p.Prime) (hd : 0 < d) (hp : p ∈ P) (nn : 0 ≤ z p) :
    hotCapped P z (p*d) - hotCapped P z d ≤ z p := by
  rw [remove_inside pr hd hp]
  rcases min_choice 1 (z p * (d.factorization p : ℝ)) with he|he
  · rw [he]
    linarith [min_le_left 1 (z p * (1 + (d.factorization p : ℝ)))]
  · rw [he]
    linarith [min_le_right 1 (z p * (1 + (d.factorization p : ℝ)))]

theorem remove_repeated {P : Finset ℕ} {z : ℕ → ℝ} {p d : ℕ}
    (pr : p.Prime) (hd : 0 < d) (hp : p ∈ P) (nn : 0 ≤ z p)
    (h : p ∣ d) : hotCapped P z (p*d) - hotCapped P z d ≤ 1/2 := by
  rcases le_total (z p) (1/2) with hs|hs
  · exact (remove_cost pr hd hp nn).trans hs
  have e : (1 : ℝ) ≤ d.factorization p := by
    exact_mod_cast (show 1 ≤ d.factorization p from pr.factorization_pos_of_dvd hd.ne' h)
  have hmin : 1/2 ≤ min 1 (z p * (d.factorization p : ℝ)) :=
    le_min (by norm_num) (hs.trans (le_mul_of_one_le_right nn e))
  rw [remove_inside pr hd hp]
  linarith [min_le_left 1 (z p * (1 + (d.factorization p : ℝ)))]


/-- An unmarked factor receives a positive weight and occurs exactly once. -/
private theorem forced {δ M a p : ℕ} {P : Finset ℕ} {z : ℕ → ℝ}
    (hδ : 0 < δ) (hsmall : SmallPrices δ P z)
    (nn : ∀ q ∈ P, 0 ≤ z q)
    (ha : 0 < a) (hM : a ≤ M) (hc : 73/40 < hotCapped P z a)
    (no : ¬ ∃ d : ℕ, IsRecord δ M P z (a,d))
    (hp : p ∈ a.primeFactors) :
    p ∈ P ∧ a.factorization p = 1 ∧ hotCapped P z a - 5/4 < z p := by
  obtain ⟨pr,⟨d,eq⟩,_⟩ := Nat.mem_primeFactors.mp hp
  have hd : 0 < d := Nat.pos_of_ne_zero (by intro he; simp [he] at eq; omega)
  have low : hotCapped P z d < 1 + threshold δ p := by
    by_contra! h
    exact no ⟨d,hd,hM,p,eq,pr,score_of_capped h⟩
  have hP : p ∈ P := by
    by_contra h
    rw [eq, remove_outside pr hd h] at hc
    linarith [threshold_le δ p]
  have bound := remove_cost pr hd hP (nn p hP)
  rw [← eq] at bound
  have ordinary : threshold δ p ≤ 1/4 := by
    by_contra! h
    linarith [small_prices_cutoff hδ hsmall hP h]
  have once : ¬ p ∣ d := by
    intro dv
    have rep := remove_repeated pr hd hP (nn p hP) dv
    rw [← eq] at rep
    linarith
  refine ⟨hP,?_,by linarith⟩
  rw [eq,Nat.factorization_mul pr.ne_zero hd.ne',Finsupp.add_apply,pr.factorization_self,
    Nat.factorization_eq_zero_of_not_dvd once,add_zero]

/-- If no record exists and the loss is small, only the distinct
semiprime case of Proposition 1 remains. -/
theorem unmarked_pair {δ M a : ℕ} {P : Finset ℕ} {z : ℕ → ℝ}
    (hδ : 0 < δ) (hsmall : SmallPrices δ P z)
    (hz : ∀ p ∈ P, 0 ≤ z p ∧ z p ≤ 1)
    (ha : 0 < a) (hM : a ≤ M) (hm : 15/8 ≤ Root.mass P z a)
    (hl : Root.loss P z a < 1/20)
    (no : ¬ ∃ d : ℕ, IsRecord δ M P z (a,d)) :
    ∃ p ∈ P, ∃ q ∈ P, p.Prime ∧ q.Prime ∧ p ≠ q ∧ a = p*q ∧
      7/8 ≤ z p ∧ 7/8 ≤ z q := by
  have h := fun p (hp : p ∈ a.primeFactors) =>
    forced hδ hsmall (fun q hq => (hz q hq).1) ha hM (loss_to_cap hm hl) no hp
  have sub : a.primeFactors ⊆ P := fun p hp => (h p hp).1
  have off (p : ℕ) (hp : p ∉ a.primeFactors) : a.factorization p = 0 := by
    simpa only [← Nat.support_factorization, Finsupp.notMem_support_iff] using hp
  have mc : Root.mass P z a = ∑ p ∈ a.primeFactors, z p := by
    unfold Root.mass
    rw [← sum_subset sub (fun p _ hp => by rw [off p hp,Nat.cast_zero,mul_zero])]
    apply sum_congr rfl
    intro p hp
    rw [(h p hp).2.1,Nat.cast_one,mul_one]
  have vc : hotCapped P z a = ∑ p ∈ a.primeFactors, z p := by
    unfold hotCapped
    rw [← sum_subset sub (fun p _ hp => by rw [off p hp,Nat.cast_zero,mul_zero,min_eq_right zero_le_one])]
    apply sum_congr rfl
    intro p hp
    rw [(h p hp).2.1,Nat.cast_one,mul_one,min_eq_right (hz p (sub hp)).2]
  rw [mc] at hm
  have lower : 2 ≤ a.primeFactors.card := by
    have t : (∑ p ∈ a.primeFactors, z p) ≤ ∑ _p ∈ a.primeFactors, (1 : ℝ) :=
      sum_le_sum fun p hp => (hz p (sub hp)).2
    simp at t
    by_contra! hlt
    have le : (a.primeFactors.card : ℝ) ≤ 1 := by
      exact_mod_cast (show a.primeFactors.card ≤ 1 by omega)
    linarith
  have upper : a.primeFactors.card ≤ 2 := by
    by_contra! hgt
    have h3 : (3 : ℝ) ≤ a.primeFactors.card := by
      exact_mod_cast (show 3 ≤ a.primeFactors.card by omega)
    have hsum : (∑ _p ∈ a.primeFactors, (hotCapped P z a - 5/4)) <
        ∑ p ∈ a.primeFactors, z p :=
      sum_lt_sum_of_nonempty (card_pos.mp (by omega)) fun p hp => (h p hp).2.2
    rw [sum_const, nsmul_eq_mul, vc] at hsum
    exact (not_lt_of_ge (show (∑ p ∈ a.primeFactors, z p) ≤
        (a.primeFactors.card : ℝ) * ((∑ p ∈ a.primeFactors, z p) - 5/4) by
      apply le_trans _ (mul_le_mul_of_nonneg_right h3 (by linarith))
      linarith)) hsum
  obtain ⟨p,q,ne,he⟩ := card_eq_two.mp (le_antisymm upper lower)
  have hp : p ∈ a.primeFactors := by simp [he]
  have hq : q ∈ a.primeFactors := by simp [he]
  have eq : a = p*q := by
    have pr : (∏ x ∈ a.primeFactors, x ^ a.factorization x) = a :=
      Nat.prod_factorization_pow_eq_self ha.ne'
    rw [he,prod_pair ne,(h p hp).2.1,(h q hq).2.1,pow_one,pow_one] at pr
    exact pr.symm
  rw [he,sum_pair ne] at hm
  exact ⟨p,sub hp,q,sub hq,Nat.prime_of_mem_primeFactors hp,Nat.prime_of_mem_primeFactors hq,
    ne,eq,by linarith [(hz q (sub hq)).2],by linarith [(hz p (sub hp)).2]⟩



/-- Select one record for each input not accounted for by a pair or by H. -/
theorem count_remaining {δ M : ℕ} {P A : Finset ℕ} {z : ℕ → ℝ}
    (hδ : 0 < δ) (hsmall : SmallPrices δ P z)
    (hz : ∀ p ∈ P, 0 ≤ z p ∧ z p ≤ 1) (s : ℕ)
    (hA : A ⊆ Ioc 0 M)
    (hm : ∀ a ∈ A, 15/8 ≤ Root.mass P z a)
    (hl : ∀ a ∈ A, Root.loss P z a < 1/20)
    (nonpair : ∀ a ∈ A, ∀ p ∈ P, ∀ q ∈ P, p.Prime → q.Prime → p ≠ q →
      7/8 ≤ z p → 7/8 ≤ z q → a ≠ p*q) :
    Bound δ (N P z s M (1/4)) (N P z s M (1/2)) (N P z s M (5/8)) A.card := by
  classical
  have recs (a : ℕ) (ha : a ∈ A) : ∃ d, IsRecord δ M P z (a,d) := by
    obtain ⟨lo,hi⟩ := mem_Ioc.mp (hA ha)
    by_contra no
    obtain ⟨p,hp,q,hq,pr,qr,ne,eq,u,v⟩ :=
      unmarked_pair hδ hsmall hz lo hi (hm a ha) (hl a ha) no
    exact nonpair a ha p hp q hq pr qr ne u v eq
  let pick (a : ℕ) := if h : a ∈ A then (recs a h).choose else 0
  let f (a : ℕ) : ℕ × ℕ := (a,pick a)
  have valid (u : ℕ × ℕ) (hu : u ∈ A.image f) : IsRecord δ M P z u := by
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hu
    simpa only [f,pick,dif_pos ha] using (recs a ha).choose_spec
  have h := capped_record_bound hδ (fun p hp => (hz p hp).1) s valid
  rw [card_image_of_injective A (show Function.Injective f from
    fun _ _ he => congrArg Prod.fst he)] at h
  exact h

private theorem cutoff {P : Finset ℕ} {z : ℕ → ℝ} {p M k : ℕ} {x : ℝ}
    (hp : p ∈ P) (pr : p.Prime) (hm : p^k ≤ M) (hk : k ≤ M)
    (he : Root.remainder P z M ≤
      (∑ j ∈ Icc 1 k, Root.layer (x * j)) - (1-x)) :
    z p ≤ x := by
  by_contra! hx
  have inc : (∑ j ∈ Icc 1 k, Root.layer (x * j)) ≤ Root.pure p M (z p) := by
    have sub : Icc 1 k ⊆ (Icc 1 M).filter (fun j => p^j ≤ M) := by
      intro j hj
      obtain ⟨lo,hi⟩ := mem_Icc.mp hj
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨lo,hi.trans hk⟩,
        (Nat.pow_le_pow_right pr.pos hi).trans hm⟩
    calc
      _ ≤ ∑ j ∈ Icc 1 k, Root.layer (z p * j) :=
        sum_le_sum fun j _ => min_le_min le_rfl (max_le_max
          (sub_le_sub (mul_le_mul_of_nonneg_right hx.le (Nat.cast_nonneg j)) le_rfl) le_rfl)
      _ ≤ Root.pure p M (z p) :=
        sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => le_min zero_le_one (le_max_right _ _))
  have low : Root.pure p M (z p) - (1-z p) ≤ Root.remainder P z M := by
    apply le_trans (le_max_left _ 0)
    exact single_le_sum (f := fun q => max (Root.pure q M (z q) - (1-z q)) 0)
      (fun q _ => le_max_right _ _) hp
  linarith

/-- Direct computation of the cutoffs from the pure-power remainder. -/
theorem small_prices_of_remainder {δ M : ℕ} {P : Finset ℕ} {z : ℕ → ℝ}
    (hM : 2304 ≤ M) (h : Root.remainder P z M ≤ 28/25 * δ + 1/2) :
    SmallPrices δ P z := by
  have h₁₁ : Icc 1 11 = ({1,2,3,4,5,6,7,8,9,10,11} : Finset ℕ) := by decide
  have h₇ : Icc 1 7 = ({1,2,3,4,5,6,7} : Finset ℕ) := by decide
  have h₂ : 2^11 ≤ M := by omega
  have h₃ : 3^7 ≤ M := by omega
  constructor
  · intro he
    subst δ
    rw [Nat.cast_one] at h
    constructor
    · intro hp
      apply cutoff hp Nat.prime_two h₂ (by omega)
      apply h.trans
      norm_num [h₁₁,Root.layer,sum_insert]
    · intro hp
      apply cutoff hp Nat.prime_three h₃ (by omega)
      apply h.trans
      norm_num [h₇,Root.layer,sum_insert]
  · intro _ h5 hp
    have small : (δ : ℝ) ≤ 5 := by exact_mod_cast h5
    apply cutoff hp Nat.prime_two h₂ (by omega)
    apply h.trans
    norm_num [h₁₁,Root.layer,sum_insert]
    linarith


theorem N_antitone (P : Finset ℕ) (z : ℕ → ℝ) (s M : ℕ) :
    Antitone (N P z s M) := by
  intro a b h
  apply card_le_card
  intro u hu
  obtain ⟨hu,hb⟩ := mem_filter.mp hu
  exact mem_filter.mpr ⟨hu,h.trans hb⟩

/-- Translate Lemma 6 directly into the finite checker’s integer bound. -/
theorem Bound.to_marks12 {δ x y z n : ℕ} (hb : Bound δ x y z n)
    (hδ : 1 ≤ δ) (h5 : δ ≤ 5) (b : Bool) :
    12*n ≤ Finite17.marks12 (Finite17.row δ b) x y z := by
  rw [Finite17.marks12, Finite17.row_delta hδ h5 b]
  have ht : z*z/4 ≤ C z := by
    by_cases h : z ≤ 1
    · obtain rfl|rfl : z = 0 ∨ z = 1 := by omega
      · decide
      · decide
    have t := Nat.mul_le_mul_left z (show z ≤ 2*(z-1) by omega)
    rw [← mul_assoc, mul_comm z 2, mul_assoc] at t
    unfold C
    omega
  have he (t : ℕ) : Finite17.C t = C t := rfl
  simp only [he]
  unfold Bound at hb
  rw [sq] at hb
  split_ifs at hb ⊢ <;> omega

theorem marks12_capped {δ M : ℕ} (hδ : 1 ≤ δ) (h5 : δ ≤ 5) (b : Bool)
    {P : Finset ℕ} {z : ℕ → ℝ} (nn : ∀ p ∈ P, 0 ≤ z p)
    (s : ℕ) {U : Finset (ℕ × ℕ)} (hU : ∀ u ∈ U, IsRecord δ M P z u) :
    12*U.card ≤ Finite17.marks12 (Finite17.row δ b)
      (N P z s M (1/4)) (N P z s M (1/2)) (N P z s M (5/8)) :=
  (capped_record_bound hδ nn s hU).to_marks12 hδ h5 b

/-- Use Mantel for every regime by assigning the highest level to
every point with score at least 1/4. -/
theorem large_mark {δ M : ℕ} {P : Finset ℕ} {z : ℕ → ℝ}
    (nn : ∀ p ∈ P, 0 ≤ z p) (s : ℕ) {U : Finset (ℕ × ℕ)}
    (hU : ∀ u ∈ U, IsRecord δ M P z u) :
    16*U.card ≤ 7*(N P z s M (1/4))^2 := by
  let w (d : ℕ) : ℕ := if 1/4 ≤ score P z d then 3 else 0
  have hw (u v : ℕ) (hu : u ∣ v) (hv : 0 < v) : w u ≤ w v := by
    unfold w
    by_cases high : 1/4 ≤ score P z u
    · rw [if_pos high, if_pos (high.trans (score_mono P z nn u v hu hv))]
    · rw [if_neg high]
      exact Nat.zero_le _
  have hu (u : ℕ × ℕ) (h : u ∈ U) : Record 1 M w u := by
    obtain ⟨hd,hM,p,he,hp,ht⟩ := hU u h
    have hh : 1/4 ≤ score P z u.2 := by
      apply le_trans _ ht
      unfold threshold
      split_ifs <;> norm_num
    refine ⟨hd,hM,p,he,hp,?_⟩
    rw [show w u.2 = 3 from if_pos hh]
    norm_num [rank]
  have same (i : ℕ) (hi : 1 ≤ i) (hi' : i ≤ 3) :
      (marked w s M i).card = N P z s M (1/4) := by
    unfold marked N
    congr 1
    ext v
    simp only [mem_filter,w]
    split_ifs with h
    · simp only [h,hi']
    · simp only [h,show ¬ i ≤ 0 by omega]
  have h := record_bound (by decide : 0 < 1) hw s hu
  rw [same 1 (by decide) (by decide),same 2 (by decide) (by decide),
    same 3 (by decide) (by decide),Bound,if_pos rfl] at h
  let x := N P z s M (1/4)
  have hc : 2*C x ≤ x^2 := by
    have hs := Nat.mul_le_mul_left x (Nat.sub_le x 1)
    unfold C
    rw [sq]
    omega
  dsimp only [x] at hc
  omega

end
end Erdos708.Records17
