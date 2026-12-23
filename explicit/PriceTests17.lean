import Fees17

/-! # Local tests on a positive unpaid share -/
namespace Erdos708.Endgame17
open Finset Records17 IntegralBound
open scoped Classical
noncomputable section

variable {P : Finset ℕ} {M q p d j : ℕ} {z : ℕ → ℝ}

theorem peak_nonneg (P : Finset ℕ) (z : ℕ → ℝ) (M q : ℕ) :
    0 ≤ Explicit.peak P z M q :=
  le_trans (le_min zero_le_one (le_max_right _ _))
    (Explicit.score_le_peak P z (d:=0) (Nat.zero_le _))

theorem blockCost_nonneg (pr : ∀ p ∈ P, Nat.Prime p) (hq : q ∈ P)
    (M : ℕ) (z : ℕ → ℝ) : 0 ≤ blockCost P M z q := by
  rw [blockCost_sum M z pr hq]
  exact sum_nonneg fun a _ => Root.loss_nonneg P z a

theorem unpaid_fee (pr : ∀ p ∈ P, Nat.Prime p) (hq : q ∈ P)
    (up : z q ≤ 1) (M : ℕ) : unpaid P M z q ≤ 1 - z q := by
  unfold unpaid
  apply max_le
  · linarith only [blockCost_nonneg pr hq M z, peak_nonneg P z M q]
  · linarith

theorem price_prime (hp : p ∈ P) (pp : p.Prime) (z : ℕ → ℝ) :
    Root.mass P z p = z p := by
  unfold Root.mass
  rw [sum_eq_single_of_mem p hp]
  · simp [pp.factorization]
  intro q _ ne
  simp [pp.factorization,ne]

private theorem member_index (hp : p ∈ P) (pp : p.Prime) (pq : q.Prime)
    (hj : 2 ≤ j) (hm : p^j*q ≤ M) : p^j*q ∈ blockIndices P M q := by
  unfold blockIndices
  rw [mem_union]
  by_cases h : p = q
  · subst p
    left
    rw [← pow_succ] at hm ⊢
    have hle := (Nat.lt_two_pow_self (n := j+1)).le.trans
      ((Nat.pow_le_pow_left pp.two_le _).trans hm)
    exact mem_image.mpr ⟨j+1,mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,hle⟩,hm⟩,rfl⟩
  right
  exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨Nat.mul_pos (pow_pos pp.pos _) pq.pos,hm⟩,p,hp,j,h,hj,rfl⟩

private theorem index_cap (hq : q ∈ P) (hp : p ∈ P) (pp : p.Prime) (pq : q.Prime)
    (hz : 0 ≤ z q) (j : ℕ) : hotCapped P z (p^j*q) ≤ 1 + z q := by
  unfold hotCapped
  have hf (t : ℕ) (h : t ≠ p) (h' : t ≠ q) :
      min 1 (z t * ((p^j*q).factorization t : ℝ)) = 0 := by
    rw [Nat.factorization_mul (pow_ne_zero _ pp.ne_zero) pq.ne_zero,
      pp.factorization_pow,pq.factorization]
    simp [h,h']
  by_cases he : p = q
  · subst p
    rw [sum_eq_single_of_mem q hq]
    · exact (min_le_left _ _).trans (by linarith)
    exact fun t _ h => hf t h h
  have hsub : ({p,q} : Finset ℕ) ⊆ P :=
    insert_subset hp (singleton_subset_iff.mpr hq)
  rw [← sum_subset hsub (fun t _ h => hf t
      (fun e => h (by simp [e])) (fun e => h (by simp [e]))), sum_pair he]
  apply add_le_add (min_le_left _ _)
  apply le_trans (min_le_right _ _)
  rw [Nat.factorization_mul (pow_ne_zero _ pp.ne_zero) pq.ne_zero,
      pp.factorization_pow,pq.factorization]
  simp [he]

private theorem index_pays (pr : ∀ p ∈ P, Nat.Prime p)
    (hq : q ∈ P) (hp : p ∈ P) (hz : 0 ≤ z q)
    (hm : p^j*q ∈ blockIndices P M q)
    (h : 0 < unpaid P M z q) :
    z p * j - 1 ≤ Root.loss P z (p^j*q) := by
  have pp := pr _ hp
  have pq := pr _ hq
  have hsum : Root.loss P z (p^j*q) ≤ blockCost P M z q := by
    rw [blockCost_sum _ _ pr hq]
    exact single_le_sum (fun a _ => Root.loss_nonneg P z a) hm
  have hlt : Root.loss P z (p^j*q) < 1-z q := by
    unfold unpaid at h
    have hh := (lt_max_iff.mp h).resolve_right (lt_irrefl _)
    linarith only [hh,hsum,peak_nonneg P z M q]
  have hc : Root.layer (hotCapped P z (p^j*q)) ≤ z q :=
    (min_le_right _ _).trans (max_le (by linarith [index_cap hq hp pp pq hz j]) hz)
  have he : Root.mass P z (p^j*q) = (j:ℝ) * z p + z q := by
    rw [Root.mass_mul P z (pow_ne_zero _ pp.ne_zero) pq.ne_zero,Root.mass_power _ _ _ _ pp.pos,
      price_prime hp pp,price_prime hq pq]
  unfold Root.loss at *
  rw [he] at hlt ⊢
  have hh : Root.layer ((j:ℝ)*z p + z q) < 1 := by linarith
  unfold Root.layer at hh
  rw [min_lt_iff] at hh
  have ht := hh.resolve_left (lt_irrefl _)
  have hlow : (j:ℝ)*z p+z q-1 ≤ Root.layer ((j:ℝ)*z p+z q) :=
    le_min ((le_max_left _ _).trans ht.le) (le_max_left _ _)
  linarith

private theorem excess_paid (pr : ∀ p ∈ P, Nat.Prime p)
    (hz : ∀ p ∈ P, 0 ≤ z p ∧ z p ≤ 1) (hq : q ∈ P)
    (hd : 0 < d) (fit : q*d ≤ M) (h : 0 < unpaid P M z q) :
    Root.mass P z d - hotCapped P z d ≤ blockCost P M z q := by
  let L := P.filter fun p => 2 ≤ d.factorization p
  let i (p : ℕ) := p^(d.factorization p)*q
  have sub : L ⊆ P := filter_subset _ _
  have idx (p : ℕ) (hp : p ∈ L) : i p ∈ blockIndices P M q := by
    have le := Nat.le_of_dvd hd (Nat.ordProj_dvd d p)
    apply member_index (sub hp) (pr _ (sub hp)) (pr _ hq) (mem_filter.mp hp).2
    rw [mul_comm]
    exact (Nat.mul_le_mul_left _ le).trans fit
  have inj : Set.InjOn i (L : Set ℕ) := by
    intro a ha b hb eq
    have same := Nat.eq_of_mul_eq_mul_right (pr _ hq).pos eq
    have dv : a ∣ b^(d.factorization b) := by
      rw [← same]
      exact dvd_pow_self _ (by have := (mem_filter.mp ha).2; omega)
    have pa := pr a (sub ha)
    exact (Nat.prime_dvd_prime_iff_eq pa (pr b (sub hb))).mp (pa.dvd_of_dvd_pow dv)
  unfold Root.mass hotCapped
  rw [← sum_sub_distrib, ← sum_subset sub (by
    intro p hp hn
    have hl : d.factorization p ≤ 1 := by
      by_contra! gt
      exact hn (mem_filter.mpr ⟨hp,gt⟩)
    have le := mul_le_of_le_one_right (hz _ hp).1
      (show (d.factorization p:ℝ) ≤ 1 by exact_mod_cast hl)
    rw [min_eq_right (le.trans (hz _ hp).2),sub_self])]
  rw [blockCost_sum _ _ pr hq]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
    (show L.image i ⊆ blockIndices P M q from image_subset_iff.mpr idx)
    (fun a _ _ => Root.loss_nonneg _ _ a))
  rw [sum_image inj]
  apply sum_le_sum
  intro p hp
  rcases min_choice 1 (z p * d.factorization p) with he|he <;> rw [he]
  · exact index_pays pr hq (sub hp) (hz _ hq).1 (idx p hp) h
  · rw [sub_self]
    exact Root.loss_nonneg _ _ _

variable {x : ℕ}

theorem unpaid_base (pr : ∀ q ∈ P, Nat.Prime q)
    (hz : ∀ q ∈ P, 0 ≤ z q ∧ z q ≤ 1) (hp : p ∈ P) :
    unpaid P M z p ≤ 1 - z p :=
  unpaid_fee pr hp (hz p hp).2 M

/-- The test input may have arbitrary support, and need not divide T. -/
theorem unpaid_lin (pr : ∀ q ∈ P, Nat.Prime q)
    (hz : ∀ q ∈ P, 0 ≤ z q ∧ z q ≤ 1) (hp : p ∈ P)
    (hx : 0 < x) (fit : p*x ≤ M) (h : 0 < unpaid P M z p) :
    unpaid P M z p ≤ 2 - z p - Root.mass P z x := by
  have ex := excess_paid pr hz hp hx fit h
  have hi := Explicit.score_le_peak P z (p:=p)
    ((Nat.le_div_iff_mul_le (pr p hp).pos).mpr ((mul_comm x p).trans_le fit))
  unfold unpaid at h ⊢
  have pos := (lt_max_iff.mp h).resolve_right (lt_irrefl _)
  rw [max_eq_left pos.le]
  have lt : Explicit.peak P z M p < 1 := by
    linarith only [pos,(hz p hp).1,blockCost_nonneg pr hp M z]
  unfold score Root.layer at hi
  have hcap := (max_le_iff.mp ((min_le_iff.mp hi).resolve_left (not_le.mpr lt))).1
  linarith only [ex,hcap]

theorem unpaid_pow (pr : ∀ q ∈ P, Nat.Prime q)
    (hz : ∀ q ∈ P, 0 ≤ z q ∧ z q ≤ 1) (hp : p ∈ P)
    (fit : p^j ≤ M) (h : 0 < unpaid P M z p) :
    unpaid P M z p ≤ 2 - ((j:ℝ)+1)*z p := by
  by_cases zero : j = 0
  · subst j
    push_cast
    linarith only [unpaid_base (M:=M) pr hz hp]
  have pp := pr p hp
  have hj : j ≤ M := (Nat.lt_two_pow_self (n:=j)).le.trans
    ((Nat.pow_le_pow_left pp.two_le _).trans fit)
  have hm : j ∈ (Icc 1 M).filter (fun i => p^i ≤ M) :=
    mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,hj⟩,fit⟩
  have lo : Root.layer (z p * (j:ℝ)) ≤ Root.pure p M (z p) :=
    single_le_sum (f := fun t : ℕ => Root.layer (z p * t))
      (fun _ _ => le_min zero_le_one (le_max_right _ _)) hm
  have le : Root.layer (z p * (j:ℝ)) ≤ blockCost P M z p :=
    lo.trans (le_add_of_nonneg_right (sum_nonneg fun _ _ => Root.loss_nonneg _ _ _))
  unfold unpaid at h ⊢
  have pos := (lt_max_iff.mp h).resolve_right (lt_irrefl _)
  rw [max_eq_left pos.le]
  have lt : blockCost P M z p < 1 := by
    linarith only [pos,(hz p hp).1,peak_nonneg P z M p]
  have bound := (max_le_iff.mp ((min_le_iff.mp le).resolve_left (not_le.mpr lt))).1
  linarith only [bound,peak_nonneg P z M p]

theorem unpaid_missing (pr : ∀ q ∈ P, Nat.Prime q)
    (hz : ∀ q ∈ P, 0 ≤ z q ∧ z q ≤ 1) (hp : p ∈ P)
    (dv : p ∣ x) (hx : 0 < x) (fit : x ≤ M) : unpaid P M z p ≤ missing P z x := by
  obtain ⟨d,rfl⟩ := dv
  rcases le_or_gt (unpaid P M z p) 0 with h|h
  · exact h.trans (le_max_right _ _)
  have hd := Nat.pos_of_mul_pos_left hx
  have test := unpaid_lin pr hz hp hd fit h
  apply le_max_of_le_left
  rw [Root.mass_mul _ _ (pr p hp).ne_zero hd.ne',price_prime hp (pr p hp)]
  linarith only [test]

theorem unpaid_square (pr : ∀ q ∈ P, Nat.Prime q)
    (hz : ∀ q ∈ P, 0 ≤ z q ∧ z q ≤ 1) (hp : p ∈ P)
    (dv : p ∣ x) (hx : 0 < x) (fit : x*x ≤ M) :
    unpaid P M z p ≤ 2*max (1-Root.mass P z x) 0 := by
  have test := unpaid_missing pr hz hp (dv.trans (dvd_mul_right _ _)) (Nat.mul_pos hx hx) fit
  unfold missing at test
  rw [Root.mass_mul _ _ hx.ne' hx.ne'] at test
  rw [mul_max_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2),mul_zero]
  exact test.trans (max_le_max (by linarith) le_rfl)

end
end Erdos708.Endgame17
