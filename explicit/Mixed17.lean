import Classify17
import Mathlib.Data.Nat.Sqrt

/-!
# Counting high pairs and treating mixed powers

Local parts of Proposition 1 in the effective supplement.
-/
namespace Erdos708.Records17
open Finset Erdos708.IntegralBound
noncomputable section

def heavy (M : ℕ) (P : Finset ℕ) (z : ℕ → ℝ) :=
  P.filter fun p => p ≤ M.sqrt ∧ 7/8 ≤ z p

def partners (M : ℕ) (P : Finset ℕ) (z : ℕ → ℝ) :=
  P.filter fun q => M.sqrt < q ∧ ∃ p ∈ P, p*q ≤ M ∧ 15/8 ≤ z p + z q

theorem pair_count (M : ℕ) {P A : Finset ℕ} {z : ℕ → ℝ}
    (hz : ∀ p ∈ P, z p ≤ 1)
    (hA : ∀ a ∈ A, a ≤ M ∧ ∃ p ∈ P, ∃ q ∈ P, p ≠ q ∧ a = p*q ∧ 15/8 ≤ z p + z q) :
    A.card ≤ (heavy M P z).card * (partners M P z).card + C (heavy M P z).card := by
  let B := heavy M P z
  let Q := partners M P z
  let f (u : ℕ × ℕ) := u.1 * u.2
  have sub : A ⊆ ((B ×ˢ Q) ∪ pairs B).image f := by
    intro a ha
    obtain ⟨hl,p,hp,q,hq,ne,eq,hi⟩ := hA a ha
    obtain ⟨u,hu,v,hv,lt,eu,high⟩ :
      ∃ u ∈ P, ∃ v ∈ P, u < v ∧ a = u*v ∧ 15/8 ≤ z u + z v := by
      rcases lt_or_gt_of_ne ne with h|h
      · exact ⟨p,hp,q,hq,h,eq,hi⟩
      · exact ⟨q,hq,p,hp,h,eq.trans (mul_comm p q),by linarith⟩
    have fit : u*v ≤ M := eu ▸ hl
    have small : u ≤ M.sqrt := Nat.le_sqrt.mpr ((Nat.mul_le_mul_left _ lt.le).trans fit)
    have bu : u ∈ B := mem_filter.mpr ⟨hu,small,by linarith [hz v hv]⟩
    refine mem_image.mpr ⟨(u,v),mem_union.mpr ?_,eu.symm⟩
    rcases le_or_gt v M.sqrt with h|h
    · have bv : v ∈ B := mem_filter.mpr ⟨hv,h,by linarith [hz u hu]⟩
      exact Or.inr (mem_pairs.mpr ⟨bu,bv,lt⟩)
    · have qv : v ∈ Q := mem_filter.mpr ⟨hv,h,u,hu,fit,high⟩
      exact Or.inl (mem_product.mpr ⟨bu,qv⟩)
  have he := (card_le_card sub).trans (card_image_le.trans (card_union_le _ _))
  rw [card_product,card_pairs] at he
  exact he

theorem heavy_charge (M : ℕ) {P : Finset ℕ} {z : ℕ → ℝ}
    (pr : ∀ p ∈ P, Nat.Prime p) :
    5/8 * ((heavy M P z).card : ℝ) ≤ Root.remainder P z M := by
  let B := heavy M P z
  calc
    _ = ∑ _p ∈ B, (5/8 : ℝ) := by rw [sum_const,nsmul_eq_mul,mul_comm]
    _ ≤ ∑ p ∈ B, max (Root.pure p M (z p) - (1-z p)) 0 := by
      apply sum_le_sum
      intro p hp
      obtain ⟨h,hp',hz⟩ := mem_filter.mp hp
      have fit : p^2 ≤ M := Nat.le_sqrt'.mp hp'
      have hm : 2 ≤ M := by
        have := (Nat.pow_le_pow_left (pr p h).two_le 2).trans fit
        omega
      have mem : 2 ∈ (Icc 1 M).filter (fun j => p^j ≤ M) :=
        mem_filter.mpr ⟨mem_Icc.mpr ⟨by decide,hm⟩,fit⟩
      have lo : Root.layer (z p * ((2:ℕ):ℝ)) ≤ Root.pure p M (z p) :=
        single_le_sum (f := fun j : ℕ => Root.layer (z p * (j:ℝ)))
          (fun _ _ => le_min zero_le_one (le_max_right _ _)) mem
      have h3 : 3/4 ≤ Root.layer (z p * ((2:ℕ):ℝ)) :=
        le_min (by norm_num) (le_max_of_le_left (by push_cast; linarith))
      exact le_max_of_le_left (by linarith only [h3.trans lo, hz])
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => le_max_right _ _)

theorem pair_budget (M : ℕ) {P A : Finset ℕ} {z : ℕ → ℝ}
    (pr : ∀ p ∈ P, Nat.Prime p) (hz : ∀ p ∈ P, z p ≤ 1)
    (hA : ∀ a ∈ A, a ≤ M ∧ ∃ p ∈ P, ∃ q ∈ P, p ≠ q ∧ a = p*q ∧ 15/8 ≤ z p + z q)
    {J e q : ℝ} (hJ : Root.remainder P z M ≤ J) (he : J ≤ e)
    (hq : ((partners M P z).card : ℝ) ≤ q) :
    (A.card : ℝ) ≤ 8/5*(q + 4/5*e)*J := by
  let b := (heavy M P z).card
  let r := (partners M P z).card
  have h₁ : (A.card : ℝ) ≤ (b:ℝ)*r + C b := by
    exact_mod_cast pair_count M hz hA
  have h₂ : (2:ℝ)*C b ≤ (b:ℝ)*b := by
    have h := Nat.mul_le_mul_left b (Nat.sub_le b 1)
    exact_mod_cast (show 2*C b ≤ b*b by unfold C; omega)
  have hb : 5/8*(b:ℝ) ≤ J := (heavy_charge M pr).trans hJ
  have hq' : (r:ℝ) ≤ q := hq
  have hq0 : 0 ≤ q := (Nat.cast_nonneg _).trans hq'
  have hj0 : 0 ≤ J := by linarith [Nat.cast_nonneg (α := ℝ) b]
  have he0 : 0 ≤ e := hj0.trans he
  have hu : (b:ℝ) * (r + (b:ℝ)/2) ≤ (8/5*J) * (q + 4/5*e) :=
    mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
  linarith


theorem mix_values {P : Finset ℕ} {z : ℕ → ℝ} {p q : ℕ} (j : ℕ)
    (hp : p ∈ P) (pp : p.Prime) (pq : q.Prime) (ne : p ≠ q) (up : z q ≤ 1) :
    Root.mass P z (p^j*q) = z p * (j:ℝ) + (if q ∈ P then z q else 0) ∧
    hotCapped P z (p^j*q) = min 1 (z p * (j:ℝ)) + (if q ∈ P then z q else 0) := by
  have fact : (p^j*q).factorization = Finsupp.single p j + Finsupp.single q 1 := by
    rw [Nat.factorization_mul (pow_ne_zero j pp.ne_zero) pq.ne_zero,
        pp.factorization_pow,pq.factorization]
  constructor
  · rw [Root.mass_mul P z (pow_ne_zero j pp.ne_zero) pq.ne_zero, Root.prime_mass P z pq]
    congr 1
    unfold Root.mass
    rw [sum_eq_single_of_mem p hp]
    · simp [pp.factorization_pow]
    · intro r _ hne
      simp [pp.factorization_pow,hne]
  · have aux (r : ℕ) :
        min 1 (z r * ((p^j*q).factorization r : ℝ)) =
          (if p = r then min 1 (z r * (j:ℝ)) else 0) +
          (if q = r then z r else 0) := by
      by_cases pr : p = r
      · subst r
        simp [fact,ne,ne.symm]
      by_cases qr : q = r
      · subst r
        simp [fact,ne,ne.symm,min_eq_right up]
      simp [fact,pr,qr,Ne.symm pr,Ne.symm qr]
    unfold hotCapped
    simp_rw [aux]
    simp [sum_add_distrib,hp]

/-- Every mixed power which fails the record test at p gives both
lower bounds on the loss, even when the other prime is outside P. -/
theorem mix_loss {δ M p q j : ℕ} {P : Finset ℕ} {z : ℕ → ℝ}
    (hδ : 0 < δ) (hsmall : SmallPrices δ P z) (hp : p ∈ P)
    (pp : p.Prime) (pq : q.Prime) (ne : p ≠ q) (hj : 2 ≤ j)
    (hz : 0 ≤ z p) (hq : 0 ≤ z q ∧ z q ≤ 1) (hm : p^j*q ≤ M)
    (high : 15/8 ≤ Root.mass P z (p^j*q))
    (no : ¬ IsRecord δ M P z (p^j*q,p^(j-1)*q)) :
    5/4 < z p * (j:ℝ) ∧ 1/4 ≤ Root.loss P z (p^j*q) ∧
      (1-(if q ∈ P then z q else 0))-1/8 ≤ Root.loss P z (p^j*q) := by
  have hd : 0 < p^(j-1)*q := Nat.mul_pos (pow_pos pp.pos _) pq.pos
  have eq : p^j*q = p*(p^(j-1)*q) := by
    rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ j)]
  have hlow : hotCapped P z (p^(j-1)*q) < 1 + threshold δ p := by
    by_contra! h
    exact no ⟨hd,hm,p,eq,pp,score_of_capped h⟩
  obtain ⟨mass,cap⟩ := mix_values (z := z) j hp pp pq ne hq.2
  rw [(mix_values (z := z) (j-1) hp pp pq ne hq.2).2,
      Nat.cast_sub (by omega : 1 ≤ j), Nat.cast_one, mul_sub, mul_one] at hlow
  rw [mass] at high
  have half : 2*z p ≤ z p * (j:ℝ) := by
    rw [mul_comm 2]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hj) hz
  have special (h : 1/4 < threshold δ p) := small_prices_cutoff hδ hsmall hp h
  have top := threshold_le δ p
  have highp : 5/4 < z p * (j:ℝ) := by
    by_contra! h
    rcases min_choice 1 (z p*(j:ℝ) - z p) with h'|h'
    · rw [h'] at hlow
      linarith
    · rw [h'] at hlow
      rcases le_or_gt (threshold δ p) (1/4) with ht|ht
      · linarith
      · linarith [special ht]
  have lowq : (if q ∈ P then z q else 0) < 5/8 := by
    rcases min_choice 1 (z p*(j:ℝ) - z p) with h'|h'
    · rw [h'] at hlow
      linarith
    · rw [h'] at hlow
      rcases le_or_gt (threshold δ p) (1/4) with ht|ht
      · linarith
      · linarith [special ht]
  have lo : 7/8 ≤ Root.layer (Root.mass P z (p^j*q)) :=
    le_min (by norm_num) (le_max_of_le_left (by rw [mass]; linarith))
  have hi : Root.layer (hotCapped P z (p^j*q)) ≤ if q ∈ P then z q else 0 := by
    rw [cap,min_eq_left (by linarith : 1 ≤ z p*(j:ℝ))]
    apply (min_le_right _ _).trans
    apply max_le (by linarith)
    split <;> linarith [hq.1]
  unfold Root.loss
  exact ⟨highp,by linarith,by linarith⟩


/-- Add the counts of all nonempty mixed fibers, reserving the
positive part of the pure-power costs at each prime. -/
private theorem fiber_charge (F : Finset ℕ) (H : ℕ → ℝ) (x w : ℝ)
    (hx : 0 ≤ x)
    (cost : ∀ a ∈ F, 1/4 ≤ H a ∧ w-1/8 ≤ H a) :
    (F.card : ℝ) + 4 * max (x-w) 0 ≤
      3/2 + 4 * max (x + (∑ a ∈ F, H a) - w) 0 := by
  by_cases h : F.Nonempty
  · obtain ⟨a,ha⟩ := h
    have low : ((F.erase a).card : ℝ) * (1/4) ≤ ∑ b ∈ F.erase a, H b := by
      rw [← nsmul_eq_mul,← sum_const]
      exact sum_le_sum fun b hb => (cost b (mem_erase.mp hb).2).1
    have hc : ((F.erase a).card : ℝ) + 1 = F.card := by
      exact_mod_cast card_erase_add_one ha
    rw [← sum_erase_add F H ha]
    apply le_trans _ (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num)))
    rcases max_choice (x-w) 0 with e|e
    · rw [e]
      linarith only [low,hc,(cost a ha).1]
    · rw [e]
      linarith only [low,hc,hx,(cost a ha).2]
  · rw [not_nonempty_iff_eq_empty.mp h]
    norm_num

theorem small_mix_count {Q : Finset ℕ} (small : Q.card ≤ 12)
    (F : ℕ → Finset ℕ) (H x w : ℕ → ℝ)
    (hx : ∀ q ∈ Q, 0 ≤ x q)
    (cost : ∀ q ∈ Q, ∀ a ∈ F q, 1/4 ≤ H a ∧ w q - 1/8 ≤ H a) :
    (∑ q ∈ Q, ((F q).card : ℝ)) + 4 * (∑ q ∈ Q, max (x q-w q) 0) ≤
      18 + 4 * (∑ q ∈ Q, max (x q + (∑ a ∈ F q, H a) - w q) 0) := by
  have h := sum_le_sum fun q hq => fiber_charge (F q) H (x q) (w q) (hx q hq) (cost q hq)
  rw [sum_add_distrib, ← mul_sum, sum_add_distrib, ← mul_sum, sum_const,nsmul_eq_mul] at h
  have q12 : (Q.card : ℝ) ≤ 12 := by exact_mod_cast small
  linarith only [h,q12]

theorem replacement_cap {P : Finset ℕ} {z : ℕ → ℝ} {p a : ℕ} (hp : p ∈ P)
    (sat : 5/4 < z p * (a.factorization p : ℝ))
    (low : Root.loss P z a < 1/20) (nn : ∀ q ∈ P, 0 ≤ z q) :
    39/20 < hotCapped P z a := by
  have h : 1/4 < Root.mass P z a - hotCapped P z a := by
    unfold Root.mass hotCapped
    rw [← sum_sub_distrib]
    have h₁ : 1/4 < z p * (a.factorization p : ℝ) - min 1 (z p * (a.factorization p : ℝ)) := by
      rw [min_eq_left (by linarith)]
      linarith
    exact h₁.trans_le (single_le_sum
      (f := fun q => z q * (a.factorization q : ℝ) - min 1 (z q * (a.factorization q : ℝ)))
      (fun _ _ => sub_nonneg.mpr (min_le_right _ _)) hp)
  have h₂ : 1 ≤ hotCapped P z a := by
    have h₃ := single_le_sum (f := fun q => min 1 (z q * (a.factorization q : ℝ)))
      (fun q hq => le_min zero_le_one (mul_nonneg (nn _ hq) (Nat.cast_nonneg _))) hp
    dsimp only at h₃
    rw [min_eq_left (by linarith : 1 ≤ z p * (a.factorization p : ℝ))] at h₃
    exact h₃
  unfold Root.loss Root.layer at low
  rw [max_eq_left (by linarith : 0 ≤ Root.mass P z a - 1),
      max_eq_left (by linarith : 0 ≤ hotCapped P z a - 1)] at low
  have hu := min_le_right (1:ℝ) (hotCapped P z a-1)
  rcases min_choice (1:ℝ) (Root.mass P z a-1) with e|e <;> rw [e] at low <;> linarith

private theorem nonrecord_large {δ M p a : ℕ} {P : Finset ℕ} {z : ℕ → ℝ}
    (hδ : 0 < δ) (hsmall : SmallPrices δ P z) (nn : ∀ q ∈ P, 0 ≤ z q)
    (ha : 0 < a) (hm : a ≤ M)
    (high : 39/20 < hotCapped P z a)
    (pp : p.Prime) (hp : p ∣ a)
    (no : ¬ IsRecord δ M P z (a,a/p)) :
    p ∈ P ∧ hotCapped P z a - 5/4 < z p ∧ ¬p ∣ a/p := by
  have eq := (Nat.mul_div_cancel' hp).symm
  have hd : 0 < a/p := Nat.div_pos (Nat.le_of_dvd ha hp) pp.pos
  have lo : hotCapped P z (a/p) < 1 + threshold δ p := by
    by_contra! h
    exact no ⟨hd,hm,p,eq,pp,score_of_capped h⟩
  have hP : p ∈ P := by
    by_contra h
    have t := remove_outside (z := z) pp hd h
    rw [← eq] at t
    linarith only [lo,t,high,threshold_le δ p]
  have hu := remove_cost pp hd hP (nn p hP)
  rw [← eq] at hu
  have ordinary : threshold δ p ≤ 1/4 := by
    by_contra! h
    linarith only [hu,lo,high,small_prices_cutoff hδ hsmall hP h]
  refine ⟨hP,by linarith,?_⟩
  intro dv
  have dh := remove_repeated pp hd hP (nn p hP) dv
  rw [← eq] at dh
  linarith


/-- Every replacement with a repeated heavy p and two other distinct
prime factors has two available records unless H pays for it. -/
theorem two_records {δ M a p q r : ℕ} {P : Finset ℕ} {z : ℕ → ℝ}
    (hδ : 0 < δ) (hsmall : SmallPrices δ P z)
    (hz : ∀ t ∈ P, 0 ≤ z t ∧ z t ≤ 1)
    (ha : 0 < a) (hm : a ≤ M)
    (hp : p ∈ P) (pp : p.Prime) (pq : q.Prime) (pr : r.Prime)
    (ne₁ : p ≠ q) (ne₂ : p ≠ r) (ne₃ : q ≠ r)
    (dp : p ∣ a) (dp₂ : p ∣ a/p) (dq : q ∣ a) (dr : r ∣ a)
    (sat : 5/4 < z p * (a.factorization p : ℝ))
    (low : Root.loss P z a < 1/20) :
    ∃ d e : ℕ, d ≠ e ∧ IsRecord δ M P z (a,d) ∧ IsRecord δ M P z (a,e) := by
  have nn := fun t ht => (hz t ht).1
  have high := replacement_cap hp sat low nn
  have recp : IsRecord δ M P z (a,a/p) := by
    by_contra h
    exact (nonrecord_large hδ hsmall nn ha hm high pp dp h).2.2 dp₂
  have two : IsRecord δ M P z (a,a/q) ∨ IsRecord δ M P z (a,a/r) := by
    by_contra! no
    obtain ⟨hq,hq',_⟩ := nonrecord_large hδ hsmall nn ha hm high pq dq no.1
    obtain ⟨hr,hr',_⟩ := nonrecord_large hδ hsmall nn ha hm high pr dr no.2
    have weight (u : ℕ) (hu : u ∈ P) (pu : u.Prime) (du : u ∣ a) :
        z u ≤ min 1 (z u * (a.factorization u : ℝ)) := by
      apply le_min (hz u hu).2
      apply le_mul_of_one_le_right (nn u hu)
      exact_mod_cast (show 1 ≤ a.factorization u from pu.factorization_pos_of_dvd ha.ne' du)
    have sub : ({p,q,r} : Finset ℕ) ⊆ P := by simp [insert_subset_iff,singleton_subset_iff,hp,hq,hr]
    have total : (∑ t ∈ ({p,q,r} : Finset ℕ), min 1 (z t * (a.factorization t : ℝ))) ≤
        hotCapped P z a :=
      sum_le_sum_of_subset_of_nonneg sub (fun t ht _ =>
        le_min zero_le_one (mul_nonneg (nn t ht) (Nat.cast_nonneg _)))
    rw [sum_insert (by simp [ne₁,ne₂]),sum_pair ne₃,
      min_eq_left (by linarith : 1 ≤ z p * (a.factorization p : ℝ))] at total
    linarith only [total,hq',hr',weight q hq pq dq,weight r hr pr dr,high]
  have neq (t : ℕ) (dt : t ∣ a) (nt : p ≠ t) : a/p ≠ a/t := by
    intro he
    have ep := Nat.mul_div_cancel' dp
    rw [he] at ep
    have pos := Nat.div_pos (Nat.le_of_dvd ha dp) pp.pos
    rw [he] at pos
    exact nt (Nat.eq_of_mul_eq_mul_right pos (ep.trans (Nat.mul_div_cancel' dt).symm))
  rcases two with hq|hr
  · exact ⟨a/p,a/q,neq q dq ne₁,recp,hq⟩
  · exact ⟨a/p,a/r,neq r dr ne₂,recp,hr⟩


theorem replacement_records {δ M p j v q r : ℕ} {P : Finset ℕ} {z : ℕ → ℝ}
    (hδ : 0 < δ) (hsmall : SmallPrices δ P z)
    (hz : ∀ t ∈ P, 0 ≤ z t ∧ z t ≤ 1)
    (hv : 0 < v) (hm : p^j*v ≤ M)
    (hp : p ∈ P) (pp : p.Prime) (np : ¬p ∣ v) (hj : 2 ≤ j)
    (pq : q.Prime) (pr : r.Prime) (ne : q ≠ r)
    (dq : q ∣ v) (dr : r ∣ v)
    (sat : 5/4 < z p * (j:ℝ)) (low : Root.loss P z (p^j*v) < 1/20) :
    ∃ d e : ℕ, d ≠ e ∧ IsRecord δ M P z (p^j*v,d) ∧ IsRecord δ M P z (p^j*v,e) := by
  have hpow : (p^j*v).factorization p = j := by
    rw [Nat.factorization_mul (pow_ne_zero _ pp.ne_zero) hv.ne',Finsupp.add_apply,
      pp.factorization_pow,Finsupp.single_eq_same,Nat.factorization_eq_zero_of_not_dvd np,add_zero]
  have dp₂ : p*p ∣ p^j*v := by
    rw [← sq]
    exact (pow_dvd_pow p hj).trans (dvd_mul_right _ _)
  obtain ⟨k,hk⟩ := dp₂
  have dp : p ∣ p^j*v := ⟨p*k,by rw [hk,mul_assoc]⟩
  have dp' : p ∣ p^j*v/p := by rw [hk,mul_assoc,Nat.mul_div_cancel_left _ pp.pos]; exact dvd_mul_right _ _
  refine two_records hδ hsmall hz (Nat.mul_pos (pow_pos pp.pos _) hv) hm hp pp pq pr
    (by rintro rfl; exact np dq) (by rintro rfl; exact np dr) ne dp dp'
    (dq.trans (dvd_mul_left _ _)) (dr.trans (dvd_mul_left _ _)) ?_ low
  rwa [hpow]

theorem replacement_unique {p r j k v w : ℕ}
    (pp : p.Prime) (pr : r.Prime) (hj : 2 ≤ j)
    (hv : 0 < v) (hw : 0 < w) (np : ¬p ∣ v) (nr : ¬r ∣ w)
    (sf : ∀ t : ℕ, t.Prime → w.factorization t ≤ 1)
    (he : p^j*v = r^k*w) : p = r ∧ j = k ∧ v = w := by
  have u : (p^j*v).factorization p = j := by
    rw [Nat.factorization_mul (pow_ne_zero _ pp.ne_zero) hv.ne',Finsupp.add_apply,
      pp.factorization_pow,Finsupp.single_eq_same,Nat.factorization_eq_zero_of_not_dvd np,add_zero]
  rw [he,Nat.factorization_mul (pow_ne_zero _ pr.ne_zero) hw.ne',Finsupp.add_apply,
    pr.factorization_pow] at u
  have same : p = r := by
    by_contra hn
    rw [Finsupp.single_eq_of_ne hn,zero_add] at u
    have := sf p pp
    omega
  subst r
  rw [Finsupp.single_eq_same,Nat.factorization_eq_zero_of_not_dvd nr,add_zero] at u
  subst k
  exact ⟨rfl,rfl,Nat.eq_of_mul_eq_mul_left (pow_pos pp.pos _) he⟩


/-- Overlap between inputs and replacements is allowed. At each overlap
choose a different record for the replacement. -/
theorem disjoint_records {δ M : ℕ} {P A R : Finset ℕ} {z : ℕ → ℝ}
    (first : ∀ a ∈ A, ∃ d : ℕ, IsRecord δ M P z (a,d))
    (second : ∀ a ∈ R, ∃ d e : ℕ, d ≠ e ∧ IsRecord δ M P z (a,d) ∧ IsRecord δ M P z (a,e)) :
    ∃ U : Finset (ℕ × ℕ), U.card = A.card + R.card ∧ ∀ u ∈ U, IsRecord δ M P z u := by
  classical
  let f (a : ℕ) : ℕ := if ha : a ∈ A then (first a ha).choose else 0
  have hf (a : ℕ) (ha : a ∈ A) : IsRecord δ M P z (a,f a) := by
    simpa only [f,dif_pos ha] using (first a ha).choose_spec
  have extra (a : ℕ) (ha : a ∈ R) : ∃ d : ℕ, d ≠ f a ∧ IsRecord δ M P z (a,d) := by
    obtain ⟨d,e,ne,hd,he⟩ := second a ha
    by_cases h : d = f a
    · exact ⟨e,h ▸ ne.symm,he⟩
    · exact ⟨d,h,hd⟩
  let g (a : ℕ) : ℕ := if ha : a ∈ R then (extra a ha).choose else 0
  have hg (a : ℕ) (ha : a ∈ R) : g a ≠ f a ∧ IsRecord δ M P z (a,g a) := by
    simpa only [g,dif_pos ha] using (extra a ha).choose_spec
  let F (a : ℕ) : ℕ × ℕ := (a,f a)
  let G (a : ℕ) : ℕ × ℕ := (a,g a)
  have dis : Disjoint (A.image F) (R.image G) := by
    apply disjoint_left.mpr
    intro u hu hv
    obtain ⟨a,_,rfl⟩ := mem_image.mp hu
    obtain ⟨b,hb,eq⟩ := mem_image.mp hv
    have e : b = a := congrArg Prod.fst eq
    subst b
    exact (hg a hb).1 (congrArg Prod.snd eq)
  refine ⟨A.image F ∪ R.image G,?_,?_⟩
  · rw [card_union_of_disjoint dis,
        card_image_of_injective A (show Function.Injective F from fun _ _ he => congrArg Prod.fst he),
        card_image_of_injective R (show Function.Injective G from fun _ _ he => congrArg Prod.fst he)]
  · intro u hu
    rcases mem_union.mp hu with h|h
    · obtain ⟨a,ha,rfl⟩ := mem_image.mp h
      exact hf a ha
    · obtain ⟨a,ha,rfl⟩ := mem_image.mp h
      exact (hg a ha).2

private theorem charged {P A T : Finset ℕ} {z : ℕ → ℝ}
    (sub : ∀ a ∈ A, 1/20 ≤ Root.loss P z a → a ∈ T) :
    (A.card : ℝ) ≤ ((A.filter fun a => Root.loss P z a < 1/20).card : ℝ)
      + 20*(∑ a ∈ T, Root.loss P z a) := by
  let F := A.filter fun a => ¬Root.loss P z a < 1/20
  have low : (F.card : ℝ)*(1/20) ≤ ∑ a ∈ T, Root.loss P z a := by
    have inc : F ⊆ T := fun a ha => sub a (mem_filter.mp ha).1 (not_lt.mp (mem_filter.mp ha).2)
    rw [← nsmul_eq_mul, ← sum_const]
    exact (sum_le_sum fun a ha => (not_lt.mp (mem_filter.mp ha).2 :
      1/20 ≤ Root.loss P z a)).trans
      (sum_le_sum_of_subset_of_nonneg inc (fun a _ _ => Root.loss_nonneg P z a))
  have eq : ((A.filter fun a => Root.loss P z a < 1/20).card : ℝ) + F.card = A.card := by
    exact_mod_cast card_filter_add_card_filter_not (s := A) (fun a => Root.loss P z a < 1/20)
  linarith only [low,eq]

/-- If H pays for a subset of rows inside T, then the remaining
originals and replacements can use the counting lemma simultaneously. -/
theorem records_or_loss {δ M : ℕ} {P A R T : Finset ℕ} {z : ℕ → ℝ}
    (subA : ∀ a ∈ A, 1/20 ≤ Root.loss P z a → a ∈ T)
    (subR : ∀ a ∈ R, 1/20 ≤ Root.loss P z a → a ∈ T)
    (first : ∀ a ∈ A, Root.loss P z a < 1/20 → ∃ d : ℕ, IsRecord δ M P z (a,d))
    (second : ∀ a ∈ R, Root.loss P z a < 1/20 →
      ∃ d e : ℕ, d ≠ e ∧ IsRecord δ M P z (a,d) ∧ IsRecord δ M P z (a,e)) :
    ∃ U : Finset (ℕ × ℕ), (∀ u ∈ U, IsRecord δ M P z u) ∧
      (A.card : ℝ) + R.card ≤ (U.card : ℝ) + 40*(∑ a ∈ T, Root.loss P z a) := by
  obtain ⟨U,hu,hU⟩ := disjoint_records
    (A := A.filter fun a => Root.loss P z a < 1/20)
    (R := R.filter fun a => Root.loss P z a < 1/20)
    (fun a ha => first a (mem_filter.mp ha).1 (mem_filter.mp ha).2)
    (fun a ha => second a (mem_filter.mp ha).1 (mem_filter.mp ha).2)
  refine ⟨U,hU,?_⟩
  rw [hu,Nat.cast_add]
  linarith only [charged subA,charged subR]

end
end Erdos708.Records17
