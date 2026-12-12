import CapShift

/-!
# Scalar estimates for the interval comparison
-/

/-! ## Cap Shift Bill -/

/-! The small primes and at most one prime above N/3 fit in the
unit constant of the lower scalar recurrence. -/
namespace Erdos708.IntegralBound.CapShift
open Finset

def priceTail (N p : Nat) : ℚ :=
  if p ≤ 3 then (if p*p ≤ N then 1/4 else 1/2)
  else if N < 9 then 1/4 else if p ≤ N/3 then 0 else 1/2

private theorem tail_bounds (N p : Nat) : 0 ≤ priceTail N p ∧ priceTail N p ≤ 1/2 := by
  unfold priceTail
  split_ifs <;> norm_num

private theorem small_bill (N q : Nat) (ps : Finset Nat) (small : N < 9)
    (hq : Nat.Prime q) (le : q ≤ N) (pr : ∀ p ∈ ps, Nat.Prime p ∧ p < q) :
    ∑ p ∈ ps, priceTail N p ≤ 1 := by
  have nn := fun p => (tail_bounds N p).1
  have q7 : q ≤ 7 := by
    by_contra! h
    have eq : q = 8 := by omega
    rw [eq] at hq
    norm_num at hq
  by_cases hN : 7 ≤ N
  · have sub : ps ⊆ {2,3,5} := by
      intro p hp
      obtain ⟨pp,lt⟩ := pr p hp
      have hi : p ≤ 6 := by omega
      interval_cases p <;> (norm_num at pp <;> norm_num)
    apply le_trans (sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => nn i))
    have h4 : 2*2 ≤ N := by omega
    have h9 : ¬ 3*3 ≤ N := by omega
    simp only [sum_insert (by decide : 2 ∉ ({3,5} : Finset Nat)),
      sum_insert (by decide : 3 ∉ ({5} : Finset Nat)), sum_singleton, priceTail, h4, h9, small]
    norm_num
  · have q5 : q ≤ 5 := by
      by_contra! h
      have eq : q = 6 := by omega
      rw [eq] at hq
      norm_num at hq
    have sub : ps ⊆ {2,3} := by
      intro p hp
      obtain ⟨pp,lt⟩ := pr p hp
      have hi : p ≤ 4 := by omega
      interval_cases p <;> (norm_num at pp <;> norm_num)
    apply le_trans (sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => nn i))
    rw [sum_insert (by decide : 2 ∉ ({3} : Finset Nat)), sum_singleton]
    linarith [(tail_bounds N 2).2, (tail_bounds N 3).2]

theorem cheap_bill (N r : Nat) (ps : List Nat) (nd : ps.Nodup)
    (full : ∀ p, p ∈ ps ↔ Nat.Prime p ∧ p < r)
    (ex : ∃ q, Nat.Prime q ∧ r ≤ q ∧ q ≤ N)
    (cnt : N < 9 ∨ ps.length < ((Finset.range (N/3+1)).filter Nat.Prime).card + 2) :
    (ps.map (priceTail N)).sum ≤ 1 := by
  rw [← List.sum_toFinset _ nd]
  by_cases small : N < 9
  · obtain ⟨q,pq,rq,qN⟩ := ex
    apply small_bill N q ps.toFinset small pq qN
    intro p hp
    obtain ⟨pp,lt⟩ := (full p).mp (List.mem_toFinset.mp hp)
    exact ⟨pp,by omega⟩
  let low := ps.toFinset.filter (fun p => p ≤ N/3)
  let high := ps.toFinset.filter (fun p => ¬ p ≤ N/3)
  have lone : high.card ≤ 1 := by
    by_cases hr : r ≤ N/3+1
    · have em : high = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro p hp
        obtain ⟨hp,gt⟩ := mem_filter.mp hp
        have lt := ((full p).mp (List.mem_toFinset.mp hp)).2
        omega
      rw [em,card_empty]
      omega
    · have sub : (range (N/3+1)).filter Nat.Prime ⊆ low := by
        intro p hp
        obtain ⟨mem,pp⟩ := mem_filter.mp hp
        have lt := mem_range.mp mem
        exact mem_filter.mpr ⟨List.mem_toFinset.mpr ((full p).mpr ⟨pp,by omega⟩),by omega⟩
      have eq : low.card + high.card = ps.toFinset.card := card_filter_add_card_filter_not _
      rw [List.toFinset_card_of_nodup nd] at eq
      have h := card_le_card sub
      omega
  have hi : ∑ p ∈ high, priceTail N p ≤ 1/2 := by
    apply le_trans (sum_le_card_nsmul high _ (1/2) (fun p _ => (tail_bounds N p).2))
    rw [nsmul_eq_mul]
    exact mul_le_of_le_one_left (by norm_num) (by exact_mod_cast lone)
  have lo : ∑ p ∈ low, priceTail N p ≤ 1/2 := by
    have sub : low.filter (fun p => p ≤ 3) ⊆ {2,3} := by
      intro p hp
      obtain ⟨hp,le⟩ := mem_filter.mp hp
      have two := ((full p).mp (List.mem_toFinset.mp (mem_filter.mp hp).1)).1.two_le
      simp only [mem_insert,mem_singleton]
      omega
    have vanish : ∀ p ∈ low, priceTail N p ≠ 0 → p ≤ 3 := by
      intro p hp ne
      by_contra h
      exact ne (by simp [priceTail, h, small, (mem_filter.mp hp).2])
    rw [← sum_filter_of_ne vanish]
    apply le_trans (sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => (tail_bounds N i).1))
    rw [sum_insert (by decide : 2 ∉ ({3} : Finset Nat)), sum_singleton]
    have h4 : 2*2 ≤ N := by omega
    have h9 : 3*3 ≤ N := by omega
    simp only [priceTail, h4, h9]
    norm_num
  rw [← sum_filter_add_sum_filter_not ps.toFinset (fun p => p ≤ N/3)]
  change low.sum _ + high.sum _ ≤ 1
  linarith

#print axioms cheap_bill
end Erdos708.IntegralBound.CapShift

/-! ## Cap Shift Weight -/

/-! Exact scalar recurrences for one newly included prime. -/
namespace Erdos708.IntegralBound.CapShift
open Finset

/-- Telescope the half-power contribution one valuation layer at a time.
The special case d = 1 of the level identity requires no restriction on
the old list of bases. -/
theorem weight_extension (s N p L : Nat) (ps : List Nat) (pp : Nat.Prime p)
    (_miss : p ∉ ps) (_pr : ∀ q ∈ ps, Nat.Prime q) (hi : s+N ≤ L) :
    W (p::ps) s N = W ps s N -
      ∑ j ∈ Finset.range L, (1/2 : ℚ)^(j+1) * tally s N (p^(j+1)) (prob ps) := by
  have h := tally_levels s N 1 p L hi pp (Nat.coprime_one_left _)
    (fun i k => (1/2 : ℚ)^k * prob ps i)
  simp only [tally_one, pow_zero, one_mul] at h
  change (∑ i ∈ Ioc s (s+N), (1/2 : ℚ)^(i.factorization p) * prob ps i) = _
  rw [h,sub_eq_add_neg,← sum_neg_distrib]
  apply congrArg (fun v => W ps s N + v)
  apply sum_congr rfl
  intro j _
  unfold tally
  rw [mul_sum, ← sum_neg_distrib]
  apply sum_congr rfl
  intro i _
  rw [pow_succ]
  ring

/-- Multiples in the shifted interval correspond bijectively to a full
interval of consecutive quotients. Removing the indicated prime power
leaves every previously included valuation unchanged. -/
theorem weight_quotient (s N p j : Nat) (ps : List Nat) (pp : Nat.Prime p)
    (miss : p ∉ ps) (_pr : ∀ q ∈ ps, Nat.Prime q) :
    tally s N (p^j) (prob ps) =
      W ps (s / p^j) ((s + N) / p^j - s / p^j) := by
  have pos : 0 < p^j := pow_pos pp.pos _
  have clean : prob ps (p^j) = 1 := by
    apply List.prod_eq_one
    intro v hv
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hv
    have ne : q ≠ p := fun e => miss (e ▸ hq)
    rw [pp.factorization_pow,Finsupp.single_eq_of_ne ne,pow_zero]
  let J := Ioc (s / p^j) ((s+N) / p^j)
  have bij : multiples s N (p^j) = J.image (fun i => p^j*i) := by
    ext y
    simp only [multiples,J,mem_filter,mem_Ioc,mem_image]
    constructor
    · rintro ⟨⟨lo,up⟩,i,rfl⟩
      rw [mul_comm] at lo up
      exact ⟨i,⟨(Nat.div_lt_iff_lt_mul pos).mpr lo, (Nat.le_div_iff_mul_le pos).mpr up⟩,rfl⟩
    · rintro ⟨i,⟨lo,up⟩,rfl⟩
      refine ⟨?_,dvd_mul_right _ _⟩
      rw [mul_comm]
      exact ⟨(Nat.div_lt_iff_lt_mul pos).mp lo,(Nat.le_div_iff_mul_le pos).mp up⟩
  have inj : Set.InjOn (fun i => p^j*i) ↑J :=
    fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left pos h
  rw [tally,bij,sum_image inj,W,
    Nat.add_sub_of_le (Nat.div_le_div_right (Nat.le_add_right s N))]
  apply sum_congr rfl
  intro i hi
  have lo := (mem_Ioc.mp hi).1
  rw [prob_mul _ _ _ pos (Nat.zero_le _ |>.trans_lt lo),clean,one_mul]

#print axioms weight_extension
#print axioms weight_quotient
end Erdos708.IntegralBound.CapShift

/-! ## Cap Shift Smooth -/

/-! Extend the smooth sum by one prime, stripping one copy of it from
the multiples before iterating the resulting recurrence. -/
namespace Erdos708.IntegralBound.CapShift
open Finset
open scoped Classical

theorem prob_new_prime (p : Nat) (ps : List Nat) (pp : Nat.Prime p) (miss : p ∉ ps) :
    prob (p::ps) p = 1/2 := by
  have h : prob ps p = 1 := by
    induction ps with
    | nil => simp [prob]
    | cons q qs ih =>
      have neq : p ≠ q := fun h => miss (by simp [h])
      have tail := ih (fun h => miss (List.mem_cons_of_mem q h))
      change (1/2 : ℚ) ^ p.factorization q * prob qs p = 1
      simp [pp.factorization, neq, tail]
  change (1/2 : ℚ) ^ p.factorization p * prob ps p = 1/2
  rw [pp.factorization_self, pow_one, h, mul_one]

theorem smooth_step (N p : Nat) (ps : List Nat) (pp : Nat.Prime p) (miss : p ∉ ps) :
    B (p::ps) N = B ps N + (1/2 : ℚ) * B (p::ps) (N/p) := by
  have split : B (p::ps) N = B ps N +
      tally 0 N p (mask (smooth (p::ps)) (prob (p::ps))) := by
    unfold B tally multiples
    rw [zero_add, sum_filter, ← sum_add_distrib]
    apply sum_congr rfl
    intro x _
    by_cases div : p ∣ x
    · have no : ¬smooth ps x := fun h => miss (h p pp div)
      simp only [if_pos div, mask, if_neg no, zero_add]
    · have eq : smooth (p::ps) x ↔ smooth ps x := by
        constructor
        · intro h q pq dq
          rcases List.mem_cons.mp (h q pq dq) with rfl | hq
          · exact (div dq).elim
          · exact hq
        · exact fun h q pq dq => List.mem_cons_of_mem p (h q pq dq)
      have pr : prob (p::ps) x = prob ps x := by
        change (1/2 : ℚ) ^ x.factorization p * prob ps x = prob ps x
        rw [Nat.factorization_eq_zero_of_not_dvd div, pow_zero, one_mul]
      simp only [if_neg div, mask, eq, pr, add_zero]
  rw [split, quotient_source _ _ pp.pos]
  congr 1
  rw [B, mul_sum]
  apply sum_congr rfl
  intro x hx
  have eq : smooth (p::ps) (p*x) ↔ smooth (p::ps) x := by
    constructor
    · exact fun h q pq dq => h q pq (dq.trans (dvd_mul_left _ _))
    · intro h q pq dq
      rcases pq.dvd_mul.mp dq with div | div
      · exact List.mem_cons.mpr (.inl ((Nat.prime_dvd_prime_iff_eq pq pp).mp div))
      · exact h q pq div
  simp only [mask, eq, prob_mul _ p x pp.pos (mem_Ioc.mp hx).1, prob_new_prime p ps pp miss,
    mul_ite, mul_zero]

theorem smooth_extension (N p L : Nat) (ps : List Nat)
    (pp : Nat.Prime p) (miss : p ∉ ps) (hi : N ≤ L) :
    B (p::ps) N = B ps N + ∑ j ∈ range L, (1/2 : ℚ)^(j+1) * B ps (N/(p^(j+1))) := by
  induction L generalizing N with
  | zero =>
    have eq : N = 0 := by omega
    simp [eq, B]
  | succ L ih =>
    have le : N/p ≤ L := by
      by_cases h : N = 0
      · simp [h]
      · have := Nat.div_lt_self (show 0 < N by omega) pp.one_lt
        omega
    rw [smooth_step N p ps pp miss, ih _ le, sum_range_succ', mul_add, mul_sum]
    simp only [Nat.div_div_eq_div_mul, pow_one, zero_add]
    congr 1
    rw [add_comm]
    congr 1
    apply sum_congr rfl
    intro j _
    rw [pow_succ' p (j+1), pow_succ' (1/2 : ℚ) (j+1), mul_assoc]

#print axioms smooth_extension
end Erdos708.IntegralBound.CapShift

/-! ## Cap Shift Recurrence -/

/-! Two simultaneous scalar recurrences, with all layers retained through L.
The zero-length G terms in F_step account for the tail at large powers. -/
namespace Erdos708.IntegralBound.CapShift
open Finset

theorem weight_mono (ps : List Nat) (s : Nat) {n m : Nat} (h : n ≤ m) :
    W ps s n ≤ W ps s m :=
  sum_le_sum_of_subset_of_nonneg (Ioc_subset_Ioc le_rfl (Nat.add_le_add_left h s))
    (fun i _ _ => prob_nn ps i)

theorem F_step (s N p L : Nat) (ps : List Nat) (pp : Nat.Prime p)
    (miss : p ∉ ps) (pr : ∀ q ∈ ps, Nat.Prime q) (hi : s+N+1 ≤ L) :
    F ps s N + (∑ j ∈ Finset.range L, (1/2:ℚ)^(j+1) * G ps (s/p^(j+1)) (N/p^(j+1))) ≤
      F (p::ps) s N := by
  unfold F
  rw [smooth_extension N p L ps pp miss (by omega),
      weight_extension 0 N p L ps pp miss pr (by omega),
      weight_extension s N p L ps pp miss pr (by omega)]
  have rearrange (a b c x y z : ℚ) :
      a + x - (b-y) + (c-z) = (a-b+c) + (x+y-z) := by ring
  rw [rearrange, ← sum_add_distrib, ← sum_sub_distrib]
  apply add_le_add_right
  apply sum_le_sum
  intro j _
  rw [weight_quotient 0 N p (j+1) ps pp miss pr,
      weight_quotient s N p (j+1) ps pp miss pr, Nat.zero_div, zero_add,
      Nat.sub_zero, ← mul_add, ← mul_sub, G]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply sub_le_sub_left
  apply weight_mono
  rw [Nat.add_div (pow_pos pp.pos (j+1))]
  rw [add_assoc, Nat.add_sub_cancel_left]
  apply Nat.add_le_add_left
  split <;> decide

theorem G_step (s N p L : Nat) (ps : List Nat) (pp : Nat.Prime p)
    (miss : p ∉ ps) (pr : ∀ q ∈ ps, Nat.Prime q) (hi : s+N+1 ≤ L) :
    G ps s N + (∑ j ∈ Finset.range L, (1/2:ℚ)^(j+1) * F ps (s/p^(j+1)) (N/p^(j+1))) ≤
      G (p::ps) s N := by
  unfold G
  rw [smooth_extension N p L ps pp miss (by omega),
      weight_extension 0 N p L ps pp miss pr (by omega),
      weight_extension s (N+1) p L ps pp miss pr (by omega)]
  have rearrange (a b c x y z : ℚ) :
      a + x + (b-y) - (c-z) = (a+b-c) + (x-y+z) := by ring
  rw [rearrange, ← sum_sub_distrib, ← sum_add_distrib]
  apply add_le_add_right
  apply sum_le_sum
  intro j _
  rw [weight_quotient 0 N p (j+1) ps pp miss pr,
      weight_quotient s (N+1) p (j+1) ps pp miss pr, Nat.zero_div, zero_add,
      Nat.sub_zero, ← mul_sub, ← mul_add, F]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply add_le_add_right
  apply weight_mono
  have h := Nat.add_div_le_add_div s (N+1) (p^(j+1))
  have up := Nat.div_le_div_right (c := p^(j+1)) (Nat.le_succ N)
  exact Nat.le_sub_of_add_le (by rw [add_comm]; exact (Nat.add_le_add_left up _).trans h)

#print axioms F_step
#print axioms G_step
end Erdos708.IntegralBound.CapShift

/-! ## Cap Shift Below -/

namespace Erdos708.IntegralBound.CapShift
open Finset
open scoped Classical

def below : Nat → List Nat
  | 0 => []
  | r+1 => if Nat.Prime r then r :: below r else below r

theorem mem_below (p r : Nat) : p ∈ below r ↔ Nat.Prime p ∧ p < r := by
  induction r with
  | zero => simp [below]
  | succ r ih =>
    rw [below]
    by_cases h : Nat.Prime r
    · rw [if_pos h, List.mem_cons, ih]
      constructor
      · rintro (rfl | ⟨pr,lt⟩)
        · exact ⟨h,by omega⟩
        · exact ⟨pr,by omega⟩
      · rintro ⟨pr,lt⟩
        by_cases he : p = r
        · exact .inl he
        · exact .inr ⟨pr,by omega⟩
    · rw [if_neg h, ih]
      exact ⟨fun ⟨pr,le⟩ => ⟨pr,by omega⟩, fun ⟨pr,le⟩ =>
        ⟨pr, by have : p ≠ r := fun eq => h (eq ▸ pr); omega⟩⟩

theorem below_nd (r : Nat) : (below r).Nodup := by
  induction r with
  | zero => simp [below]
  | succ r ih =>
    rw [below]
    split
    · simp [mem_below,ih]
    · exact ih

theorem source_eq (ps : List Nat) (r N : Nat)
    (full : ∀ p, p ∈ ps ↔ Nat.Prime p ∧ p < r) :
    (∑ i ∈ Ioc 0 N, mask (large r) (prob ps) i) = W ps 0 N - B ps N := by
  unfold W B
  rw [zero_add, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  have iff : smooth ps i ↔ ¬ large r i := by
    constructor
    · rintro sm ⟨p,pp,le,div⟩
      have := ((full p).mp (sm p pp div)).2
      omega
    · intro h p pp div
      exact (full p).mpr ⟨pp,lt_of_not_ge fun ge => h ⟨p,pp,ge,div⟩⟩
  by_cases h : large r i <;> simp [mask, iff, h]

theorem prob_le_one (ps : List Nat) (i : Nat) : prob ps i ≤ 1 := by
  induction ps with
  | nil => exact le_rfl
  | cons p ps ih =>
    change (1/2 : ℚ) ^ (i.factorization p) * prob ps i ≤ 1
    exact mul_le_one₀ (pow_le_one₀ (by norm_num) (by norm_num)) (prob_nn _ _) ih

theorem G_zero (ps : List Nat) (s : Nat) : -1 ≤ G ps s 0 := by
  have eq : Ioc s (s+1) = ({s+1} : Finset Nat) := by
    ext i
    simp only [mem_Ioc,mem_singleton]
    omega
  simp [G, B, W, eq, prob_le_one]

theorem W_empty (s N : Nat) : W [] s N = N := by
  simp [W, prob, Nat.card_Ioc]

theorem B_empty (N : Nat) (hN : 0 < N) : B [] N = 1 := by
  have eq : (Ioc 0 N).filter (smooth []) = ({1} : Finset Nat) := by
    ext i
    rw [mem_filter, mem_Ioc, mem_singleton]
    constructor
    · rintro ⟨_,s⟩
      by_contra ne
      obtain ⟨p,pp,div⟩ := Nat.exists_prime_and_dvd ne
      simpa using s p pp div
    · rintro rfl
      exact ⟨⟨by decide,hN⟩,fun _ hp div => (hp.not_dvd_one div).elim⟩
  unfold B mask
  rw [← sum_filter, eq, sum_singleton]
  rfl

theorem F_empty (s N : Nat) (hN : 0 < N) : F [] s N = 1 := by
  rw [F, B_empty N hN, W_empty, W_empty]
  ring

theorem G_empty (s N : Nat) (hN : 0 < N) : G [] s N = 0 := by
  rw [G, B_empty N hN, W_empty, W_empty]
  push_cast
  ring

end Erdos708.IntegralBound.CapShift

/-! ## Scalar Short -/

/-! Direct lower bounds for G on short intervals in Appendix A.
Every pair of consecutive sites has one even member. For five sites,
the first, third and fifth include a multiple of three. -/
namespace Erdos708.IntegralBound.CapShift
open Finset
open scoped Classical

private theorem short_prob_one (ps : List Nat) : prob ps 1 = 1 := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp [prob] at ih ⊢

private theorem short_prob_le (ps : List Nat) (x : Nat) : prob ps x ≤ 1 := by
  induction ps with
  | nil => exact le_rfl
  | cons p ps ih =>
    change (1/2 : ℚ)^(x.factorization p) * prob ps x ≤ 1
    exact (mul_le_of_le_one_left (prob_nn _ _) (pow_le_one₀ (by norm_num) (by norm_num))).trans ih

private theorem short_prob_prime (ps : List Nat) (q : Nat)
    (nd : ps.Nodup) (hq : Nat.Prime q) (mem : q ∈ ps) : prob ps q = 1/2 := by
  have h : prob ps q = (∏ p ∈ ps.toFinset, (1/2 : ℚ) ^ (q.factorization p)) :=
    (List.prod_toFinset _ nd).symm
  rw [h,prod_eq_single_of_mem q (List.mem_toFinset.mpr mem)]
  · rw [hq.factorization_self, pow_one]
  · intro p _ ne
    simp [hq.factorization, Ne.symm ne]

private theorem short_prob_dvd (ps : List Nat) (q x : Nat)
    (nd : ps.Nodup) (hq : Nat.Prime q) (mem : q ∈ ps) (hx : 0 < x) (dv : q ∣ x) :
    prob ps x ≤ 1/2 := by
  obtain ⟨a,rfl⟩ := dv
  have ha : 0 < a := Nat.pos_of_mul_pos_left hx
  rw [prob_mul ps q a hq.pos ha, short_prob_prime ps q nd hq mem]
  exact mul_le_of_le_one_right (by norm_num) (short_prob_le ps _)

private theorem short_pair (s : Nat) (ps : List Nat) (nd : ps.Nodup) (h2 : 2 ∈ ps) :
    prob ps (s+1) + prob ps (s+2) ≤ 3/2 := by
  have h : 2 ∣ s+1 ∨ 2 ∣ s+2 := by omega
  rcases h with h|h
  · linarith [short_prob_dvd _ _ _ nd Nat.prime_two h2 (by omega) h, short_prob_le ps (s+2)]
  · linarith [short_prob_dvd _ _ _ nd Nat.prime_two h2 (by omega) h, short_prob_le ps (s+1)]

private theorem short_five (s : Nat) (ps : List Nat) (nd : ps.Nodup) (h2 : 2 ∈ ps)
    (h3 : 3 ∈ ps) :
    prob ps (s+1) + prob ps (s+2) + prob ps (s+3) + prob ps (s+4) + prob ps (s+5) ≤ 7/2 := by
  have even (i : Nat) (hi : 0 < i) (he : 2 ∣ i) :=
    short_prob_dvd ps 2 i nd Nat.prime_two h2 hi he
  have triple (i : Nat) (hi : 0 < i) (he : 3 ∣ i) :=
    short_prob_dvd ps 3 i nd Nat.prime_three h3 hi he
  by_cases h : 2 ∣ s + 1
  · linarith [even (s+1) (by omega) h, even (s+3) (by omega) (by omega),
      even (s+5) (by omega) (by omega), short_prob_le ps (s+2), short_prob_le ps (s+4)]
  · have e2 := even (s+2) (by omega) (by omega)
    have e4 := even (s+4) (by omega) (by omega)
    have htri : 3 ∣ s+1 ∨ 3 ∣ s+3 ∨ 3 ∣ s+5 := by
      have := Nat.mod_lt s (show 0 < 3 by decide)
      interval_cases hmod : s % 3 <;> omega
    rcases htri with ht | ht | ht
    · linarith [triple (s+1) (by omega) ht, short_prob_le ps (s+3), short_prob_le ps (s+5)]
    · linarith [triple (s+3) (by omega) ht, short_prob_le ps (s+1), short_prob_le ps (s+5)]
    · linarith [triple (s+5) (by omega) ht, short_prob_le ps (s+1), short_prob_le ps (s+3)]

private theorem short_W_succ (ps : List Nat) (s n : Nat) :
    W ps s (n+1) = W ps s n + prob ps (s+(n+1)) := by
  unfold W
  rw [← Nat.add_assoc, sum_Ioc_succ_top (by omega)]

private theorem short_W_zero (ps : List Nat) (s : Nat) : W ps s 0 = 0 := by simp [W]

/-- The short shifts needed in the proof of the lower scalar recurrence. -/
theorem short_G (s N p : Nat) (ps : List Nat) (nd : ps.Nodup)
    (full : ∀ q, q ∈ ps ↔ Nat.Prime q ∧ q < p) (hp : 5 ≤ p) (hN : N < p)
    (hs : N = 1 ∨ N = 3 ∨ N = 4 ∨ N = 5) :
    (if N = 1 then 1/2 else 1 : ℚ) ≤ G ps s N := by
  have sm : B ps N = W ps 0 N := by
    unfold B W
    rw [zero_add]
    apply sum_congr rfl
    intro i hi
    obtain ⟨ip,le⟩ := mem_Ioc.mp hi
    have h : smooth ps i := fun q pq dv =>
      (full q).mpr ⟨pq, lt_of_le_of_lt ((Nat.le_of_dvd ip dv).trans le) hN⟩
    exact if_pos h
  have h2 := (full 2).mpr ⟨Nat.prime_two, by omega⟩
  have h3 := (full 3).mpr ⟨Nat.prime_three, by omega⟩
  have v1 := short_prob_one ps
  have v2 := short_prob_prime ps 2 nd Nat.prime_two h2
  have v3 := short_prob_prime ps 3 nd Nat.prime_three h3
  have v4 : prob ps 4 = 1/4 := by
    rw [show 4 = 2*2 by decide, prob_mul _ _ _ (by decide) (by decide), v2]
    norm_num
  have w1 : W ps 0 1 = 1 := by rw [short_W_succ ps 0 0, short_W_zero, zero_add, v1]
  have w3 : W ps 0 3 = 2 := by
    rw [short_W_succ ps 0 2, short_W_succ ps 0 1, w1]
    norm_num [v2, v3]
  have w4 : W ps 0 4 = 9/4 := by
    rw [short_W_succ ps 0 3, w3]
    norm_num [v4]
  have t2 := short_pair s ps nd h2
  have t4 : prob ps (s+3) + prob ps (s+4) ≤ 3/2 := short_pair (s+2) ps nd h2
  rw [G,sm]
  rcases hs with rfl|rfl|rfl|rfl
  · rw [w1, short_W_succ ps s 1, short_W_succ ps s 0, short_W_zero,
        if_pos rfl]
    linarith
  · rw [w3, short_W_succ ps s 3, short_W_succ ps s 2,
        short_W_succ ps s 1, short_W_succ ps s 0, short_W_zero,
        if_neg (by decide : (3 : Nat) ≠ 1)]
    linarith
  · rw [w4, short_W_succ ps s 4, short_W_succ ps s 3, short_W_succ ps s 2,
        short_W_succ ps s 1, short_W_succ ps s 0, short_W_zero,
        if_neg (by decide : (4 : Nat) ≠ 1)]
    linarith [short_five s ps nd h2 h3]
  · have v5 := short_prob_prime ps 5 nd (by decide) ((full 5).mpr ⟨by decide, hN⟩)
    have w5 : W ps 0 5 = 11/4 := by
      rw [short_W_succ ps 0 4, w4]
      norm_num [v5]
    have t6 : prob ps (s+5) + prob ps (s+6) ≤ 3/2 := short_pair (s+4) ps nd h2
    rw [w5, short_W_succ ps s 5, short_W_succ ps s 4, short_W_succ ps s 3, short_W_succ ps s 2,
        short_W_succ ps s 1, short_W_succ ps s 0, short_W_zero,
        if_neg (by decide : (5 : Nat) ≠ 1)]
    linarith

#print axioms short_G
end Erdos708.IntegralBound.CapShift

/-! ## Cap Shift Tail -/

namespace Erdos708.IntegralBound.CapShift
open Finset

/-- Keep only the first two prime powers. All residual coefficients have
total mass at most one quarter. -/
theorem two_powers (L : Nat) (f : Nat → ℚ) (c : ℚ) (hc : 0 ≤ c)
    (hf : ∀ j, -c ≤ f j) :
    (1/2 : ℚ) * f 0 + (1/4 : ℚ) * f 1 - c/4 ≤
      ∑ j ∈ range (L+2), (1/2 : ℚ)^(j+1) * f j := by
  have bound : ∑ j ∈ range L, (1/2 : ℚ)^(j+2+1) ≤ 1/4 := by
    have id : ∑ j ∈ range L, (1/2 : ℚ)^(j+2+1) = 1/4 - (1/2 : ℚ)^(L+2) := by
      induction L with
      | zero => norm_num
      | succ L ih =>
        rw [sum_range_succ, ih, show L+1+2 = L+2+1 by omega, pow_succ]
        ring
    rw [id]
    exact sub_le_self _ (by positivity)
  have low : -(c/4) ≤ ∑ j ∈ range L, (1/2 : ℚ)^(j+2+1) * f (j+2) := by
    apply le_trans _ (sum_le_sum (s := range L) (fun j _ => mul_le_mul_of_nonneg_left
      (hf (j+2)) (show 0 ≤ (1/2:ℚ)^(j+2+1) by positivity)))
    rw [← sum_mul]
    linarith [mul_le_mul_of_nonneg_right bound hc]
  rw [sum_range_succ', sum_range_succ']
  linarith

def gain (r N : Nat) : ℚ :=
  (if 2 < r ∧ 2 ≤ N then 1/2 else 0) + (if 2 < r ∧ 4 ≤ N then 1/4 else 0) +
    (if 3 < r ∧ 6 ≤ N then 1/4 else 0)

theorem gain_nonneg (r N : Nat) : 0 ≤ gain r N := by
  unfold gain
  split_ifs <;> norm_num

theorem gain_values {r N : Nat} (hr : 5 ≤ r) :
    (2 ≤ N → 1/2 ≤ gain r N) ∧ (6 ≤ N → 1 ≤ gain r N) := by
  constructor <;> intro h <;> unfold gain <;> split_ifs <;> first | omega | norm_num

theorem paid_large_prime (p N s : Nat) (hp : 5 ≤ p) (fit : p ≤ N)
    (g : ∀ s n, 0 < n → gain p n ≤ G (below p) s n) :
    (N < 9 → 1/2 ≤ G (below p) s (N/p)) ∧
    (p ≤ N/3 → N < p*p → 1 ≤ G (below p) s (N/p)) ∧
    (p ≤ N/3 → 1/2 ≤ G (below p) s (N/p)) := by
  have pp : 0 < p := by omega
  have div : 1 ≤ N/p := (Nat.le_div_iff_mul_le pp).mpr (by simpa using fit)
  have div3 (h : p ≤ N/3) : 3 ≤ N/p := (Nat.le_div_iff_mul_le pp).mpr (by omega)
  have sm := short_G s (N/p) p (below p) (below_nd p) (fun q => mem_below q p) hp
  have h := g s _ div
  refine ⟨?_,?_,?_⟩
  · intro low
    have lt : N/p < 2 := (Nat.div_lt_iff_lt_mul pp).mpr (by omega)
    have eq : N/p = 1 := by omega
    simpa only [if_pos eq] using sm (by omega) (.inl eq)
  · intro h3 h2
    have := div3 h3
    by_cases ht : 6 ≤ N/p
    · exact ((gain_values hp).2 ht).trans h
    · have lt := (Nat.div_lt_iff_lt_mul pp).mpr h2
      simpa only [if_neg (show N/p ≠ 1 by omega)] using sm lt (by omega)
  · intro h3
    exact ((gain_values hp).1 (by have := div3 h3; omega)).trans h

end Erdos708.IntegralBound.CapShift

/-! ## Cap Shift Induction -/

/-! A simultaneous lower and upper estimate by induction on the prime cutoff.
The G term at quotient length zero is bounded below by minus one.
This lets the same finite telescoping identity handle the entire tail. -/
namespace Erdos708.IntegralBound.CapShift
open Finset

def bill (N r : Nat) := ((below r).map (priceTail N)).sum

def Paid (r : Nat) := ∀ s N, 0 < N → r ≤ N+1 → 1 - bill N r ≤ F (below r) s N
def Gained (r : Nat) := ∀ s N, 0 < N → gain r N ≤ G (below r) s N

theorem nonnegative_F (h : LargeCutoff) (s N r : Nat) (paid : Paid r) :
    0 ≤ F (below r) s N := by
  have full := fun p => mem_below p r
  have eq := source_eq (below r) r N full
  by_cases ex : ∃ q, Nat.Prime q ∧ r ≤ q ∧ q ≤ N
  · obtain ⟨q,pq,rq,qn⟩ := ex
    have pay := paid s N (pq.pos.trans_le qn) (by omega)
    by_cases easy : N < 9 ∨ (below r).length < ((range (N/3+1)).filter Nat.Prime).card + 2
    · have b : bill N r ≤ 1 := cheap_bill N r _ (below_nd r) full ⟨q,pq,rq,qn⟩ easy
      linarith
    · have m := h s N r _ (below_nd _) full (by omega) (by omega) ⟨q,pq,rq,qn⟩
      rw [eq] at m
      change _ ≤ W (below r) s N at m
      unfold F
      linarith
  · have z : (∑ i ∈ Ioc 0 N, mask (large r) (prob (below r)) i) = 0 := by
      apply sum_eq_zero
      intro i hi
      have ni : ¬ large r i := by
        rintro ⟨q,pq,rq,dq⟩
        have b := mem_Ioc.mp hi
        exact ex ⟨q,pq,rq,(Nat.le_of_dvd b.1 dq).trans b.2⟩
      simp [mask,ni]
    rw [eq] at z
    have nn : 0 ≤ W (below r) s N := sum_nonneg fun _ _ => prob_nn _ _
    unfold F
    linarith

theorem gains_zero_or_pos (p : Nat) (g : Gained p) (s t : Nat) :
    -1 ≤ G (below p) s t ∧ (0 < t → 0 ≤ G (below p) s t) := by
  by_cases ht : t = 0
  · subst t
    exact ⟨G_zero _ _, by omega⟩
  have lo := (gain_nonneg p t).trans (g s t (by omega))
  exact ⟨le_trans (by norm_num) lo, fun _ => lo⟩

theorem price_paid (p N s : Nat) (pp : Nat.Prime p) (fit : p ≤ N) (g : Gained p) :
    -priceTail N p ≤
      1/2 * G (below p) (s/p) (N/p) + 1/4 * G (below p) (s/(p^2)) (N/(p^2)) - 1/4 := by
  have one := (gains_zero_or_pos p g (s/p) (N/p)).2
    (Nat.div_pos fit pp.pos)
  obtain ⟨nn,two⟩ := gains_zero_or_pos p g (s/(p^2)) (N/(p^2))
  have large (h : p*p ≤ N) := two (Nat.div_pos (by rwa [pow_two]) (pow_pos pp.pos _))
  unfold priceTail
  split
  · split
    · next h => linarith [large h]
    · linarith
  · next h =>
    have hp : 5 ≤ p := by
      by_contra! lt
      have e : p = 4 := by omega
      subst p
      exact (by decide : ¬Nat.Prime 4) pp
    obtain ⟨sm,mid,hi⟩ := paid_large_prime p N (s/p) hp fit g
    split
    · next h => linarith [sm h]
    · split
      · next h =>
        by_cases sq : p*p ≤ N
        · linarith [large sq, hi h]
        · linarith [mid h (by omega)]
      · linarith

theorem f_induction (p : Nat) (pp : Nat.Prime p) (f : Paid p) (g : Gained p) :
    Paid (p+1) := by
  intro s N hn fit
  have recu := F_step s N p (s+N+2) (below p) pp
    (by simp [mem_below]) (fun q hq => ((mem_below q p).mp hq).1) (by omega)
  have tail := two_powers (s+N)
    (fun j => G (below p) (s/p^(j+1)) (N/p^(j+1))) 1 (by norm_num)
    (fun _ => (gains_zero_or_pos p g _ _).1)
  have payment := price_paid p N s pp (by omega) g
  have old := f s N hn (by omega)
  simp only [bill,below,if_pos pp,List.map_cons,List.sum_cons]
  simp only [Nat.zero_add, pow_one] at tail
  unfold bill at old
  linarith

theorem g_induction (p : Nat) (pp : Nat.Prime p)
    (f : Paid p) (g : Gained p) (nn : ∀ a n, 0 ≤ F (below p) a n) : Gained (p+1) := by
  intro s N hn
  have recu := G_step s N p (s+N+2) (below p) pp
    (by simp [mem_below]) (fun q hq => ((mem_below q p).mp hq).1) (by omega)
  have tail := two_powers (s+N)
    (fun j => F (below p) (s/p^(j+1)) (N/p^(j+1))) 0 le_rfl
    (fun _ => by rw [neg_zero]; exact nn _ _)
  have old := g s N hn
  simp only [Nat.zero_add, pow_one] at tail
  have lo : gain p N + 1/2 * F (below p) (s/p) (N/p) +
      1/4 * F (below p) (s/(p^2)) (N/(p^2)) ≤ G (p::below p) s N := by linarith
  rw [below, if_pos pp]
  apply le_trans _ lo
  have a := nn (s/p) (N/p)
  have b := nn (s/(p^2)) (N/(p^2))
  by_cases h2 : p = 2
  · subst p
    have c : below 2 = [] := by decide
    rw [c] at a b ⊢
    have e (h : 2 ≤ N) := F_empty (s/2) (N/2) (by omega : 0 < N/2)
    have e' (h : 4 ≤ N) := F_empty (s/(2^2)) (N/(2^2)) (by norm_num; omega : 0 < N/(2^2))
    by_cases hi : 4 ≤ N
    · have := e (by omega)
      have := e' hi
      unfold gain
      split_ifs <;> first | omega | linarith
    · by_cases mid : 2 ≤ N
      · have := e mid
        unfold gain
        split_ifs <;> first | omega | linarith
      · unfold gain
        split_ifs <;> first | omega | linarith
  by_cases h3 : p = 3
  · subst p
    by_cases high : 6 ≤ N
    · have m := f (s/3) (N/3) (by omega) (by omega)
      have bnd : bill (N/3) 3 ≤ 1/2 := by
        rw [bill, show below 3 = [2] by decide]
        simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil, add_zero,priceTail]
        split_ifs <;> first | omega | norm_num
      unfold gain
      split_ifs <;> first | omega | linarith
    · unfold gain
      split_ifs <;> first | omega | linarith
  have hp := pp.two_le
  have eq : gain (p+1) N = gain p N := by
    unfold gain
    simp only [show 2 < p+1 by omega, show 3 < p+1 by omega, show 2 < p by omega,
      show 3 < p by omega]
  rw [eq]
  linarith

/-- Induct on the cutoff, keeping estimates at all interval lengths. -/
theorem fg_induction (h : LargeCutoff) (r : Nat) : Paid r ∧ Gained r := by
  induction r with
  | zero =>
    constructor
    · intro s N hn _
      simp [bill, below, F_empty s N hn]
    · intro s N hn
      simp [below, gain, G_empty s N hn]
  | succ p ih =>
    by_cases pp : Nat.Prime p
    · exact ⟨f_induction p pp ih.1 ih.2, g_induction p pp ih.1 ih.2
        (fun s N => nonnegative_F h s N p ih.1)⟩
    have eq : below (p+1) = below p := by simp [below, pp]
    have h2 : p ≠ 2 := fun e => pp (e.symm ▸ Nat.prime_two)
    have h3 : p ≠ 3 := fun e => pp (e.symm ▸ Nat.prime_three)
    constructor
    · intro s N hn fit
      simp only [bill,eq]
      exact ih.1 s N hn (by omega)
    · intro s N hn
      have same : gain (p+1) N = gain p N := by
        simp only [gain, show 2 < p+1 ↔ 2 < p by omega, show 3 < p+1 ↔ 3 < p by omega]
      rw [same,eq]
      exact ih.2 s N hn

theorem cutoff_of_large (h : LargeCutoff) : Cutoff := by
  intro s N r ps nd full
  have perm := (List.perm_ext_iff_of_nodup nd (below_nd r)).mpr
    (fun p => by rw [mem_below, full])
  have eq : prob ps = prob (below r) := by
    funext i
    exact (perm.map (fun p => (1/2:ℚ)^(i.factorization p))).prod_eq
  rw [eq,source_eq _ r N (fun p => mem_below p r)]
  have pf := nonnegative_F h s N r (fg_induction h r).1
  unfold F at pf
  change _ ≤ W (below r) s N
  linarith

theorem capped_of_large (h : LargeCutoff) : CappedGap :=
  capped_of_cutoff (cutoff_of_large h)

#print axioms fg_induction
#print axioms capped_of_large
end Erdos708.IntegralBound.CapShift

/-! ## Scalar Large Trim -/

/-! Deleting at most one maximal multiple per prime controls all
remaining valuation layers by those of the initial interval. -/
namespace Erdos708.IntegralBound.CapShift
open Finset IntervalLevelCover

def scalarPrimes (N : Nat) := (range (N+1)).filter Nat.Prime

/-- Total number of prime factors of N!, counted with multiplicity. -/
def scalarOmega (N : Nat) :=
  ∑ p ∈ scalarPrimes N, ∑ i ∈ Ioc 0 N, i.factorization p

def smallExps (ps : List Nat) (i : Nat) := ∑ p ∈ ps.toFinset, i.factorization p

private theorem valuation_layers (I : Finset Nat) (L p : Nat) (pp : Nat.Prime p)
    (bound : ∀ i ∈ I, 0 < i ∧ i ≤ L) :
    (∑ i ∈ I, i.factorization p) =
    ∑ j ∈ range L, (I.filter (fun i => p^(j+1) ∣ i)).card := by
  have point (i : Nat) (hi : i ∈ I) :
      i.factorization p = ∑ j ∈ range L, if p^(j+1) ∣ i then 1 else 0 := by
    obtain ⟨lo,up⟩ := bound i hi
    have eq : (range L).filter (fun j => p^(j+1) ∣ i) = range (i.factorization p) := by
      ext j
      rw [mem_filter,mem_range,mem_range,pp.pow_dvd_iff_le_factorization lo.ne']
      have := Nat.factorization_lt p lo.ne'
      omega
    rw [sum_boole,eq,card_range,Nat.cast_id]
  rw [sum_congr rfl point,sum_comm]
  simp only [sum_boole,Nat.cast_id]

private theorem div_upper (s N d : Nat) (pos : 0 < d) :
    (s+N)/d - s/d ≤ N/d + 1 := by
  rw [Nat.sub_le_iff_le_add]
  suffices h : (s+N)/d < s/d + N/d + 2 by omega
  rw [Nat.div_lt_iff_lt_mul pos]
  have hs := Nat.div_add_mod s d
  have hN := Nat.div_add_mod N d
  have us := Nat.mod_lt s pos
  have uN := Nat.mod_lt N pos
  nlinarith

private theorem trimmed_layers (s N p x : Nat) (U : Finset Nat) (pp : Nat.Prime p)
    (inc : U ⊆ Ioc s (s+N)) (mem : x ∈ Ioc s (s+N)) (removed : x ∉ U)
    (maximal : ∀ y ∈ Ioc s (s+N), y.factorization p ≤ x.factorization p) :
    (∑ i ∈ U, i.factorization p) ≤ ∑ i ∈ Ioc 0 N, i.factorization p := by
  have u (i : Nat) (hi : i ∈ U) : 0 < i ∧ i ≤ s+N := by
    obtain ⟨lo,up⟩ := mem_Ioc.mp (inc hi)
    omega
  have v (i : Nat) (hi : i ∈ Ioc 0 N) : 0 < i ∧ i ≤ s+N := by
    obtain ⟨lo,up⟩ := mem_Ioc.mp hi
    omega
  rw [valuation_layers U (s+N) p pp u, valuation_layers (Ioc 0 N) (s+N) p pp v]
  refine sum_le_sum (fun j _ => ?_)
  let d := p^(j+1)
  have dp : 0 < d := pow_pos pp.pos _
  let R := U.filter (fun i => d ∣ i)
  by_cases ne : R.Nonempty
  · obtain ⟨y,hy⟩ := ne
    obtain ⟨yu,yd⟩ := mem_filter.mp hy
    have posx := (mem_Ioc.mp mem).1
    have xd : d ∣ x := (pp.pow_dvd_iff_le_factorization (by omega : x ≠ 0)).mpr
      (((pp.pow_dvd_iff_le_factorization (u y yu).1.ne').mp yd).trans (maximal y (inc yu)))
    have cnt : R.card + 1 ≤ ((Ioc s (s+N)).filter (fun i => d ∣ i)).card := by
      rw [← card_insert_of_notMem (s := R) (a := x) (fun h => removed (mem_filter.mp h).1)]
      exact card_le_card (insert_subset (mem_filter.mpr ⟨mem,xd⟩) (filter_subset_filter _ inc))
    rw [countMultiples s N d dp] at cnt
    have cap := div_upper s N d dp
    have eq := countMultiples 0 N d dp
    simp only [zero_add, Nat.zero_div,Nat.sub_zero] at eq
    rw [eq]
    change R.card ≤ _
    omega
  · change R.card ≤ _
    rw [not_nonempty_iff_eq_empty.mp ne, card_empty]
    exact Nat.zero_le _

theorem trim (s N : Nat) (ps : List Nat) (pos : 0 < N)
    (pr : ∀ p ∈ ps, Nat.Prime p) :
    ∃ U ⊆ Ioc s (s+N), N ≤ U.card + ps.length ∧
      (∑ i ∈ U, smallExps ps i) ≤ ∑ p ∈ ps.toFinset, ∑ i ∈ Ioc 0 N, i.factorization p := by
  let J := Ioc s (s+N)
  have ne : J.Nonempty := ⟨s+1,mem_Ioc.mpr ⟨by omega,by omega⟩⟩
  choose x mem maximal using fun p : Nat => exists_max_image J (fun i => i.factorization p) ne
  let R := ps.toFinset.image x
  let U := J \ R
  have inc : U ⊆ J := sdiff_subset
  refine ⟨U,inc,?_,?_⟩
  · have len : J.card = N := by simp [J]
    have h := card_le_card_sdiff_add_card (s := J) (t := R)
    have r : R.card ≤ ps.length := card_image_le.trans (List.toFinset_card_le ps)
    rw [len] at h
    exact h.trans (Nat.add_le_add_left r _)
  · unfold smallExps
    rw [sum_comm]
    refine sum_le_sum (fun p hp => ?_)
    exact trimmed_layers s N p (x p) U (pr p (List.mem_toFinset.mp hp)) inc
      (mem p) (fun h => (mem_sdiff.mp h).2 (mem_image_of_mem x hp)) (maximal p)

theorem prob_exponent (ps : List Nat) (i : Nat) (nd : ps.Nodup) :
    prob ps i = (1/2 : ℚ) ^ smallExps ps i := by
  rw [prob, smallExps, ← List.prod_toFinset _ nd, prod_pow_eq_pow_sum]

/-- The line through the two adjacent integer points k and k+1
lies below the discrete exponential at every natural input. -/
theorem integer_tangent (k d : Nat) :
    (k : ℚ) + 2 ≤ d + 2^(k+1) * (1/2 : ℚ)^d := by
  by_cases h : d ≤ k+1
  · have e : (2 : ℚ)^(k+1) * (1/2 : ℚ)^d = 2^(k+1-d) := by
      rw [one_div,inv_pow,← pow_sub₀ _ (by norm_num : (2 : ℚ) ≠ 0) h]
    have l : k+2 ≤ d + 2^(k+1-d) := by
      have := Nat.lt_two_pow_self (n := k+1-d)
      omega
    rw [e]
    exact_mod_cast l
  have t : (k : ℚ)+2 ≤ d := by exact_mod_cast (show k+2 ≤ d by omega)
  exact t.trans (le_add_of_nonneg_right (by positivity))

theorem weight_lower (s N k : Nat) (ps : List Nat) (pos : 0 < N)
    (nd : ps.Nodup) (pr : ∀ p ∈ ps, Nat.Prime p) :
    ((k : ℚ) + 2) * ((N : ℚ) - ps.length) ≤
      (↑(∑ p ∈ ps.toFinset, ∑ i ∈ Ioc 0 N, i.factorization p) : ℚ) +
      2^(k+1) * ∑ i ∈ Ioc s (s+N), prob ps i := by
  obtain ⟨U,inc,len,exps⟩ := trim s N ps pos pr
  have sz : (N : ℚ) - ps.length ≤ U.card := sub_le_iff_le_add.mpr (by exact_mod_cast len)
  have pay (i : Nat) :
      (k : ℚ) + 2 ≤ (smallExps ps i : ℚ) + 2^(k+1) * prob ps i := by
    rw [prob_exponent ps i nd]
    exact integer_tangent _ _
  have step := sum_le_sum (s := U) (fun i _ => pay i)
  rw [sum_const,nsmul_eq_mul,mul_comm (U.card : ℚ),sum_add_distrib,
      ← Nat.cast_sum, ← mul_sum] at step
  exact (mul_le_mul_of_nonneg_left sz (by positivity : 0 ≤ (k : ℚ) + 2)).trans
    (step.trans (add_le_add (by exact_mod_cast exps)
      (mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg inc
        (fun i _ _ => prob_nn ps i)) (by positivity))))

#print axioms weight_lower
end Erdos708.IntegralBound.CapShift

/-! ## Scalar Large Source -/

/-! Above the cutoff N/3, every nonsmooth integer in the initial
interval is a prime or its double. Each such term also saves at
least one exponent from the allowance for the shifted interval. -/
namespace Erdos708.IntegralBound.CapShift
open Finset
open scoped Classical

theorem scalarPrimes_mem {N p : Nat} :
    p ∈ scalarPrimes N ↔ p.Prime ∧ p ≤ N := by
  simp only [scalarPrimes,mem_filter,mem_range,Nat.lt_succ_iff,and_comm]

def above (N : Nat) (ps : List Nat) := scalarPrimes N \ ps.toFinset

variable {ps : List Nat} {r : Nat}

theorem above_mem (seg : ∀ p, p ∈ ps ↔ Nat.Prime p ∧ p < r) {N p : Nat} :
    p ∈ above N ps ↔ p.Prime ∧ r ≤ p ∧ p ≤ N := by
  rw [above,mem_sdiff,scalarPrimes_mem,List.mem_toFinset,seg]
  exact ⟨fun h => ⟨h.1.1,le_of_not_gt (fun lt => h.2 ⟨h.1.1,lt⟩),h.1.2⟩,
    fun h => ⟨⟨h.1,h.2.2⟩, fun m => h.2.1.not_gt m.2⟩⟩

theorem above_card (N : Nat) (nd : ps.Nodup)
    (seg : ∀ p, p ∈ ps ↔ Nat.Prime p ∧ p < r) :
    (above N ps).card = (scalarPrimes N).card - ps.length := by
  rw [above, ← List.toFinset_card_of_nodup nd]
  by_cases hr : r ≤ N
  · apply card_sdiff_of_subset
    intro p hp
    obtain ⟨pp,lt⟩ := (seg p).mp (List.mem_toFinset.mp hp)
    exact scalarPrimes_mem.mpr ⟨pp,by omega⟩
  · have inc : scalarPrimes N ⊆ ps.toFinset := by
      intro p hp
      obtain ⟨pp,le⟩ := scalarPrimes_mem.mp hp
      exact List.mem_toFinset.mpr ((seg p).mpr ⟨pp,by omega⟩)
    rw [sdiff_eq_empty_iff_subset.mpr inc,card_empty,Nat.sub_eq_zero_of_le (card_le_card inc)]

private theorem prob_even {i : Nat} (nd : ps.Nodup) (two : 2 ∈ ps)
    (pos : 0 < i) (he : 2 ∣ i) : prob ps i ≤ 1/2 := by
  have one : 1 ≤ i.factorization 2 :=
    (Nat.prime_two.pow_dvd_iff_le_factorization pos.ne').mp (by simpa using he)
  have le : 1 ≤ smallExps ps i := one.trans
    (single_le_sum (f := fun p => i.factorization p) (fun _ _ => Nat.zero_le _)
      (List.mem_toFinset.mpr two))
  rw [prob_exponent ps i nd]
  simpa only [pow_one] using pow_le_pow_of_le_one
    (by norm_num : 0 ≤ (1/2 : ℚ)) (by norm_num) le

private theorem sum_indicator (N : Nat) (S : Finset Nat) :
    (∑ i ∈ Ioc 0 N, if i ∈ S then (1 : ℚ) else 0) ≤ (S.card : ℚ) := by
  rw [sum_boole]
  exact_mod_cast (card_le_card (show {x ∈ Ioc 0 N | x ∈ S} ⊆ S from
    fun _ h => (mem_filter.mp h).2))

theorem large_source (N : Nat) (nd : ps.Nodup)
    (seg : ∀ p, p ∈ ps ↔ Nat.Prime p ∧ p < r)
    (big : 9 ≤ N) (high : N/3 < r) :
    (∑ i ∈ Ioc 0 N, mask (large r) (prob ps) i) ≤
      ((above N ps).card : ℚ) + (↑(above (N/2) ps).card : ℚ) / 2 := by
  let S := (above (N/2) ps).image (fun i => 2*i)
  have bound (i : Nat) (hi : i ∈ Ioc 0 N) :
      mask (large r) (prob ps) i ≤
        (if i ∈ above N ps then (1 : ℚ) else 0) + (if i ∈ S then (1 : ℚ) else 0)/2 := by
    rw [mask]
    split
    · next h =>
      obtain ⟨p,pp,pr,d⟩ := h
      obtain ⟨lo,up⟩ := mem_Ioc.mp hi
      obtain ⟨a,eq⟩ := d
      have small : a < 3 := by
        by_contra! ge
        have := Nat.mul_le_mul_left p ge
        omega
      have pos : 0 < a := Nat.pos_of_mul_pos_left (eq ▸ lo : 0 < p*a)
      interval_cases a
      · simp only [mul_one] at eq
        have mem : i ∈ above N ps := (above_mem seg).mpr (by rw [eq]; exact ⟨pp,pr,by omega⟩)
        rw [if_pos mem,prob_exponent ps i nd]
        exact (pow_le_one₀ (by norm_num) (by norm_num)).trans (le_add_of_nonneg_right
          (by split <;> norm_num))
      · have mem : i ∈ S := mem_image.mpr ⟨p,(above_mem seg).mpr ⟨pp,pr,by omega⟩,by omega⟩
        rw [if_pos mem]
        have two := (seg 2).mpr ⟨Nat.prime_two,by omega⟩
        exact (prob_even nd two lo ⟨p,by omega⟩).trans (le_add_of_nonneg_left
          (by split <;> norm_num))
    · split_ifs <;> norm_num
  have h := sum_le_sum bound
  rw [sum_add_distrib,← sum_div] at h
  have le : (S.card : ℚ) ≤ (↑(above (N/2) ps).card : ℚ) := by
    exact_mod_cast (card_image_le : S.card ≤ (above (N/2) ps).card)
  exact h.trans (add_le_add (sum_indicator _ _) (div_le_div_of_nonneg_right
    ((sum_indicator N S).trans le) (by norm_num)))

private theorem prime_saving {p N : Nat} (pp : p.Prime) (le : p ≤ N) :
    1 + (if p ≤ N/2 then 1 else 0) ≤ ∑ i ∈ Ioc 0 N, i.factorization p := by
  have single : 1 ≤ p.factorization p :=
    (pp.pow_dvd_iff_le_factorization pp.ne_zero).mp (by simp)
  have mem : p ∈ Ioc 0 N := mem_Ioc.mpr ⟨pp.pos, le⟩
  split
  · next h =>
    have pos := pp.pos
    have twice : 1 ≤ (2*p).factorization p :=
      (pp.pow_dvd_iff_le_factorization (by omega : 2*p ≠ 0)).mp (by simp)
    have inc : ({p,2*p} : Finset Nat) ⊆ Ioc 0 N := by
      exact insert_subset mem (singleton_subset_iff.mpr (mem_Ioc.mpr ⟨by omega,by omega⟩))
    apply le_trans _ (sum_le_sum_of_subset inc)
    rw [sum_pair (by omega : p ≠ 2*p)]
    exact Nat.add_le_add single twice
  · rw [add_zero]
    exact single.trans (single_le_sum (f := fun i : Nat => i.factorization p)
      (fun _ _ => Nat.zero_le _) mem)

theorem exponent_allowance (N : Nat)
    (seg : ∀ p, p ∈ ps ↔ Nat.Prime p ∧ p < r) (cut : r ≤ N) :
    (∑ p ∈ ps.toFinset, ∑ i ∈ Ioc 0 N, i.factorization p) +
      (above N ps).card + (above (N/2) ps).card ≤ scalarOmega N := by
  have inc : ps.toFinset ⊆ scalarPrimes N := by
    intro p hp
    obtain ⟨pp,lt⟩ := (seg p).mp (List.mem_toFinset.mp hp)
    exact scalarPrimes_mem.mpr ⟨pp,by omega⟩
  have saving : ∀ p ∈ above N ps,
      1 + (if p ≤ N/2 then 1 else 0) ≤ ∑ i ∈ Ioc 0 N, i.factorization p := by
    intro p hp
    obtain ⟨pp,_,le⟩ := (above_mem seg).mp hp
    exact prime_saving pp le
  have sm := sum_le_sum saving
  have eq : (above N ps).filter (fun p => p ≤ N/2) = above (N/2) ps := by
    ext p
    rw [mem_filter,above_mem seg,above_mem seg]
    exact ⟨fun h => ⟨h.1.1,h.1.2.1,h.2⟩, fun ⟨hp,hr,le⟩ => ⟨⟨hp,hr,by omega⟩,le⟩⟩
  rw [sum_add_distrib,sum_boole,eq,sum_const,smul_eq_mul,mul_one,Nat.cast_id] at sm
  rw [scalarOmega, ← sum_sdiff inc, add_assoc, add_comm]
  exact Nat.add_le_add_right sm _

#print axioms large_source
#print axioms exponent_allowance
end Erdos708.IntegralBound.CapShift

/-! ## Scalar Large Arithmetic -/

/-! Arithmetic input for the larger cutoffs in Appendix A.
Its arguments involve only prime counts and the total exponents of N!.
No sum on an arbitrary shift occurs in this remaining inequality. -/
namespace Erdos708.IntegralBound.CapShift
open Finset

/-- After paying for the omitted prime and double-prime contributions
to Ω(N!), the two tail coefficients each decrease by one. -/
def scalarLine (N b k : Nat) : Prop :=
  scalarOmega N + ((k+2)*b + (2^(k+1)-1)*((scalarPrimes N).card-b)) +
    (2^k-1)*((scalarPrimes (N/2)).card-b) ≤ (k+2)*N

/-- One purely arithmetic test per length, at the least admissible
number of included primes. Only its finite restriction is needed in StrictResult. -/
def ScalarArithmetic : Prop :=
  ∀ N : Nat, 9 ≤ N →
    let b := (scalarPrimes (N/3)).card + 2
    b ≤ (scalarPrimes N).card → ∃ k : Nat, 1 ≤ k ∧ scalarLine N b k

private theorem pow_slope (k : Nat) (hk : 1 ≤ k) : k+2 ≤ 2^(k+1)-1 := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k _ ih =>
    rw [pow_succ 2 (k+1)]
    omega

/-- The same line suffices at every larger cutoff. -/
theorem scalarLine_mono {N a b k : Nat} (hk : 1 ≤ k) (ab : a ≤ b)
    (up : b ≤ (scalarPrimes N).card) (ok : scalarLine N a k) :
    scalarLine N b k := by
  have slope := pow_slope k hk
  have h : (k+2)*b + (2^(k+1)-1)*((scalarPrimes N).card-b) ≤
      (k+2)*a + (2^(k+1)-1)*((scalarPrimes N).card-a) := by
    have move := Nat.mul_le_mul_right (b-a) slope
    have eq : (scalarPrimes N).card-a = ((scalarPrimes N).card-b) + (b-a) := by omega
    rw [eq, Nat.mul_add (2^(k+1)-1)]
    have split : (k+2)*b = (k+2)*a + (k+2)*(b-a) := by
      rw [← Nat.mul_add, Nat.add_sub_of_le ab]
    rw [split]
    omega
  exact le_trans (Nat.add_le_add (Nat.add_le_add_left h _)
    (Nat.mul_le_mul_left _ (Nat.sub_le_sub_left ab _))) ok

theorem line_shift (s N r : Nat) (ps : List Nat) (k : Nat)
    (nd : ps.Nodup) (seg : ∀ p, p ∈ ps ↔ Nat.Prime p ∧ p < r)
    (big : 9 ≤ N) (cut : r ≤ N) (hi : N/3 < r)
    (ok : scalarLine N ps.length k) :
    (∑ i ∈ Ioc 0 N, mask (large r) (prob ps) i) ≤
      ∑ i ∈ Ioc s (s+N), prob ps i := by
  have w := weight_lower s N k ps (by omega) nd (fun p hp => ((seg p).mp hp).1)
  have exp := exponent_allowance N seg cut
  have src := large_source N nd seg big hi
  unfold scalarLine at ok
  rw [← above_card N nd seg, ← above_card (N/2) nd seg] at ok
  have eq : (↑(scalarOmega N) : ℚ) +
      (((k : ℚ)+2)*ps.length + ((2 : ℚ)^(k+1)-1)*(above N ps).card) +
      ((2 : ℚ)^k-1)*(above (N/2) ps).card ≤ ((k : ℚ)+2)*N := by
    have h1 : 1 ≤ (2 : Nat)^(k+1) := Nat.one_le_pow _ _ (by decide)
    have h2 : 1 ≤ (2 : Nat)^k := Nat.one_le_pow _ _ (by decide)
    have h := (Nat.cast_le (α := ℚ)).mpr ok
    simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_sub h1,Nat.cast_sub h2,
      Nat.cast_pow,Nat.cast_one,Nat.cast_ofNat] using h
  have rem : (↑(∑ p ∈ ps.toFinset, ∑ i ∈ Ioc 0 N, i.factorization p) : ℚ) +
      (above N ps).card + (above (N/2) ps).card ≤ (scalarOmega N : ℚ) := by
    exact_mod_cast exp
  apply src.trans
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (2 : ℚ)^(k+1))
  rw [pow_succ] at w eq ⊢
  linarith only [w,eq,rem]

theorem largeCutoff_of_arithmetic (h : ScalarArithmetic) : LargeCutoff := by
  intro s N r ps nd seg big count has
  obtain ⟨q,_,qr,qn⟩ := has
  have cut : r ≤ N := qr.trans qn
  have lt : N/3 < r := by
    by_contra! small
    have inc : ps.toFinset ⊆ scalarPrimes (N/3) := by
      intro p hp
      obtain ⟨pp,pr⟩ := (seg p).mp (List.mem_toFinset.mp hp)
      exact scalarPrimes_mem.mpr ⟨pp,by omega⟩
    have le := card_le_card inc
    rw [List.toFinset_card_of_nodup nd] at le
    change (scalarPrimes (N/3)).card + 2 ≤ ps.length at count
    omega
  have inc : ps.toFinset ⊆ scalarPrimes N := by
    intro p hp
    obtain ⟨pp,pr⟩ := (seg p).mp (List.mem_toFinset.mp hp)
    exact scalarPrimes_mem.mpr ⟨pp,by omega⟩
  have le := card_le_card inc
  rw [List.toFinset_card_of_nodup nd] at le
  obtain ⟨k,hk,ok⟩ := h N big (count.trans le)
  exact line_shift s N r ps k nd seg big cut lt (scalarLine_mono hk count le ok)

#print ScalarArithmetic
#print axioms scalarLine_mono
#print axioms largeCutoff_of_arithmetic
end Erdos708.IntegralBound.CapShift
