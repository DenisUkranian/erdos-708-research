import Mathlib.NumberTheory.SumPrimeReciprocals
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# An independent lower bound for Erdős Problem 708

This formalization uses the classical centered interval construction.
It imports only Mathlib. The source consists of cross-products of primes
from two disjoint blocks, so duplicate products need no multiplicity encoding.
-/

namespace Erdos708.LowerIndependent

open Finset Filter

private def load (P : Finset ℕ) (a : ℕ) : ℕ :=
  ∑ p ∈ P, a.factorization p

private def center (P : Finset ℕ) : ℕ :=
  ∏ p ∈ P, p ^ 2

private theorem load_mul (P : Finset ℕ) {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    load P (a * b) = load P a + load P b := by
  simp [load, Nat.factorization_mul ha hb, Finset.sum_add_distrib]

private theorem load_prod {α : Type*} (P : Finset ℕ) (S : Finset α) (f : α → ℕ)
    (h : ∀ a ∈ S, f a ≠ 0) :
    load P (∏ a ∈ S, f a) = ∑ a ∈ S, load P (f a) := by
  simp only [load, Nat.factorization_prod h, Finsupp.finsetSum_apply]
  rw [Finset.sum_comm]

private theorem load_prime (P : Finset ℕ) {p : ℕ} (hp : p.Prime) (h : p ∈ P) :
    load P p = 1 := by
  classical
  simp [load, hp.factorization, Finsupp.single_apply, h]

private theorem center_pos (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime) :
    0 < center P :=
  prod_pos (fun p hm => pow_pos (hp p hm).pos _)

private theorem load_center (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime) :
    load P (center P) = 2 * P.card := by
  unfold center
  rw [load_prod P P _ (fun p hm => pow_ne_zero _ (hp p hm).ne_zero)]
  have h (p : ℕ) (hm : p ∈ P) : load P (p ^ 2) = 2 := by
    rw [pow_two, load_mul P (hp p hm).ne_zero (hp p hm).ne_zero, load_prime P (hp p hm) hm]
  simp [sum_congr rfl h, Nat.mul_comm]

private theorem center_sq (P : Finset ℕ) {p : ℕ} (h : p ∈ P) :
    p ^ 2 ∣ center P :=
  Finset.dvd_prod_of_mem (fun q => q ^ 2) h

private theorem prime_pair_coprime {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (h : p ≠ q) :
    p.Coprime q := by
  rw [hp.coprime_iff_not_dvd]
  exact fun d => h ((hq.dvd_iff_eq hp.ne_one).mp d).symm

private theorem center_pair (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime)
    {p q : ℕ} (hpP : p ∈ P) (hqP : q ∈ P) : p*q ∣ center P := by
  by_cases h : p = q
  · subst q
    simpa [pow_two] using center_sq P hpP
  · have dp : p ∣ center P := (dvd_mul_right p p).trans (by simpa [pow_two] using center_sq P hpP)
    have dq : q ∣ center P := (dvd_mul_right q q).trans (by simpa [pow_two] using center_sq P hqP)
    exact (prime_pair_coprime (hp p hpP) (hp q hqP) h).mul_dvd_of_dvd_of_dvd dp dq

private theorem load_le_one_near_center (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime)
    {b : ℕ} (hb : b ≠ 0) (hbc : b ≠ center P)
    (radius : ∀ p ∈ P, ∀ q ∈ P, b - center P < p*q ∧ center P - b < p*q) :
    load P b ≤ 1 := by
  classical
  have no_pair {p q : ℕ} (hpP : p ∈ P) (hqP : q ∈ P) : ¬ p*q ∣ b := by
    intro d
    have dc := center_pair P hp hpP hqP
    rcases lt_or_gt_of_ne hbc with h | h
    · have h₁ := Nat.le_of_dvd (Nat.sub_pos_of_lt h) (Nat.dvd_sub dc d)
      exact (not_lt_of_ge h₁) (radius p hpP q hqP).2
    · have h₁ := Nat.le_of_dvd (Nat.sub_pos_of_lt h) (Nat.dvd_sub d dc)
      exact (not_lt_of_ge h₁) (radius p hpP q hqP).1
  have count_bounded {p : ℕ} (hpP : p ∈ P) : b.factorization p ≤ 1 := by
    by_contra! hx
    have h' : p ^ 2 ∣ b := (hp p hpP).pow_dvd_iff_le_factorization hb |>.2 (by omega)
    exact no_pair hpP hpP (by simpa [pow_two] using h')
  unfold load
  by_cases h : ∃ p ∈ P, 0 < b.factorization p
  · obtain ⟨p, hpP, hbp⟩ := h
    rw [Finset.sum_eq_single p]
    · exact count_bounded hpP
    · intro q hqP hqp
      by_contra! hq0
      have dp : p ∣ b := by
        simpa using (hp p hpP).pow_dvd_iff_le_factorization hb |>.2 (show 1 ≤ b.factorization p by omega)
      have dq : q ∣ b := by
        simpa using (hp q hqP).pow_dvd_iff_le_factorization hb |>.2 (show 1 ≤ b.factorization q by omega)
      exact no_pair hpP hqP ((prime_pair_coprime (hp p hpP) (hp q hqP) hqp.symm).mul_dvd_of_dvd_of_dvd dp dq)
    · simp [hpP]
  · have hz : ∀ p ∈ P, b.factorization p = 0 := fun p hm =>
      Nat.eq_zero_of_not_pos (fun hf => h ⟨p, hm, hf⟩)
    simp [Finset.sum_congr rfl hz]

/-- Finite centered construction for an arbitrary collection of two-prime source integers.
The geometric hypothesis requires every marked-prime pair product to exceed half the interval length. -/
theorem lower_from_centered_source (P A : Finset ℕ) (n : ℕ) (hn : 0 < n)
    (hc : A.card = n) (hp : ∀ p ∈ P, p.Prime)
    (source : ∀ a ∈ A, ∃ p ∈ P, ∃ q ∈ P, a = p*q)
    (diameter : ∀ p ∈ P, ∀ q ∈ P, A.sup id < 2 * (p*q)) :
    ∃ s : ℕ, 1 ≤ s ∧ (∀ a ∈ A, 2 ≤ a) ∧
      ∀ B : Finset ℕ, B ⊆ Ico s (s+A.sup id) →
        (∏ a ∈ A, a) ∣ (∏ b ∈ B, b) →
        2*n+1 ≤ B.card+2*P.card := by
  classical
  let M := A.sup id
  let N := center P
  have hN : 0 < N := center_pos P hp
  have hM : M ≤ N := Finset.sup_le (by
    intro a ha
    obtain ⟨p, hpP, q, hqP, e⟩ := source a ha
    exact Nat.le_of_dvd hN (e ▸ center_pair P hp hpP hqP))
  let s := N - M/2
  have hs : 1 ≤ s := by dsimp [s]; omega
  have ha_pos (a : ℕ) (ha : a ∈ A) : 2 ≤ a := by
    obtain ⟨p,hpP,q,hqP,rfl⟩ := source a ha
    exact (hp p hpP).two_le.trans (Nat.le_mul_of_pos_right _ (hp q hqP).pos)
  refine ⟨s, hs, ha_pos, ?_⟩
  intro B hB dvd
  have hb_pos (b : ℕ) (hb : b ∈ B) : 0 < b := by
    have hi := mem_Ico.mp (hB hb)
    omega
  have hr (b : ℕ) (hb : b ∈ B) (hbN : b ≠ N) : load P b ≤ 1 := by
    apply load_le_one_near_center P hp (Nat.ne_of_gt (hb_pos b hb)) hbN
    intro p hpP q hqP
    have hi := mem_Ico.mp (hB hb)
    change s ≤ b ∧ b < s+M at hi
    have hdiam : M < 2*(p*q) := diameter p hpP q hqP
    dsimp [s] at hi
    omega
  have hload (a : ℕ) (ha : a ∈ A) : load P a = 2 := by
    obtain ⟨p,hpP,q,hqP,rfl⟩ := source a ha
    rw [load_mul P (hp p hpP).ne_zero (hp q hqP).ne_zero,
      load_prime P (hp p hpP) hpP, load_prime P (hp q hqP) hqP]
  have hde : load P (∏ a ∈ A, a) = 2*n := by
    rw [load_prod P A _ (fun a ha => by have := ha_pos a ha; omega),
      Finset.sum_congr rfl hload, Finset.sum_const, nsmul_eq_mul, hc, Nat.mul_comm]
    simp
  have hAprod : (∏ a ∈ A, a) ≠ 0 :=
    prod_ne_zero_iff.mpr (fun a ha => by have := ha_pos a ha; omega)
  have hBprod : (∏ b ∈ B, b) ≠ 0 :=
    prod_ne_zero_iff.mpr (fun b hb => Nat.ne_of_gt (hb_pos b hb))
  have hfactor := (Nat.factorization_le_iff_dvd hAprod hBprod).2 dvd
  have hsum : 2*n ≤ ∑ b ∈ B, load P b := by
    rw [← hde, ← load_prod P B _ (fun b hb => Nat.ne_of_gt (hb_pos b hb))]
    exact sum_le_sum (fun p _ => hfactor p)
  have hp_ne : P.Nonempty := by
    obtain ⟨a,ha⟩ := Finset.card_pos.mp (hc ▸ hn)
    obtain ⟨p, hpP, _⟩ := source a ha
    exact ⟨p,hpP⟩
  by_cases hmem : N ∈ B
  · have htail : ∑ b ∈ B.erase N, load P b ≤ (B.erase N).card := calc
      _ ≤ ∑ _b ∈ B.erase N, 1 :=
        sum_le_sum (fun b hb => hr b (mem_of_mem_erase hb) (mem_erase.mp hb).1)
      _ = _ := by simp
    have he := Finset.sum_erase_add B (load P) hmem
    have hcard := Finset.card_erase_add_one hmem
    have hcenter : load P N = 2*P.card := load_center P hp
    omega
  · have hh : ∑ b ∈ B, load P b ≤ B.card := calc
      _ ≤ ∑ _b ∈ B, 1 :=
        sum_le_sum (fun b hb => hr b hb (fun eq => hmem (eq ▸ hb)))
      _ = _ := by simp
    have hp_pos := Finset.card_pos.mpr hp_ne
    omega


/-- Every sufficiently populated dyadic interval has a populated quarter with prime ratio at most (5/4). The divergence of the sum of prime reciprocals makes the dyadic populations unbounded. -/
theorem narrow_prime_family (K : ℕ) :
    ∃ P : Finset ℕ, P.card = K ∧ (∀ p ∈ P, p.Prime) ∧
      ∀ p ∈ P, ∀ q ∈ P, 4*p ≤ 5*q := by
  classical
  by_contra noBand
  have noLarge (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime)
      (hrel : ∀ p ∈ P, ∀ q ∈ P, 4*p ≤ 5*q) : P.card ≤ K := by
    by_contra! h
    obtain ⟨Q, hQP, hc⟩ := exists_subset_card_eq (show K ≤ P.card by omega)
    exact noBand ⟨Q, hc, fun p hq => hp p (hQP hq), fun p hq q hq' =>
      hrel p (hQP hq) q (hQP hq')⟩
  apply not_summable_one_div_on_primes
  refine summable_of_sum_le (c := (4*K : ℝ)*2)
    (Set.indicator_nonneg (fun p _ => by positivity)) ?_
  intro s
  let S := s.filter Nat.Prime
  let dyadic := fun p : ℕ => Nat.log 2 p
  have hS : ∑ p ∈ s, Set.indicator {p | p.Prime} (fun n : ℕ => (1:ℝ)/n) p =
      ∑ p ∈ S, (1:ℝ)/p := by
    simp [S, Finset.sum_filter, Set.indicator_apply]
  rw [hS]
  have shell (j : ℕ) :
      (S.filter (fun p => dyadic p = j)).card ≤ 4*K := by
    let T : ℕ := 2^j
    let U := S.filter (fun p => dyadic p = j)
    let col := fun p : ℕ => (4*p)/T
    have hT : 0 < T := by dsimp [T]; positivity
    have primeU {p : ℕ} (h : p ∈ U) : p.Prime :=
      (mem_filter.mp (mem_filter.mp h).1).2
    have bounds {p : ℕ} (h : p ∈ U) : T ≤ p ∧ p < 2*T := by
      have hlog : Nat.log 2 p = j := (mem_filter.mp h).2
      have lo := Nat.pow_log_le_self 2 (primeU h).ne_zero
      have hi := Nat.lt_pow_succ_log_self (by decide : 1 < 2) p
      rw [hlog] at lo hi
      simpa [T, pow_succ, Nat.mul_comm] using And.intro lo hi
    have maps : Set.MapsTo col (↑U : Set ℕ) (↑(Ico 4 8 : Finset ℕ) : Set ℕ) := by
      intro p hp
      have hp' : p ∈ U := hp
      have h := bounds hp'
      apply mem_Ico.mpr
      exact ⟨(Nat.le_div_iff_mul_le hT).2 (by omega), (Nat.div_lt_iff_lt_mul hT).2 (by omega)⟩
    change U.card ≤ 4*K
    rw [Finset.card_eq_sum_card_fiberwise maps]
    have localBound (i : ℕ) (hi : i ∈ Ico 4 8) :
        (U.filter (fun p => col p = i)).card ≤ K := by
      apply noLarge _ (fun p hp => primeU (mem_filter.mp hp).1)
      intro p hp q hq
      have hpCol : (4*p)/T = i := (mem_filter.mp hp).2
      have hqCol : (4*q)/T = i := (mem_filter.mp hq).2
      have lp := Nat.lt_mul_div_succ (4*p) hT
      have rq := Nat.div_mul_le_self (4*q) T
      rw [hpCol] at lp
      rw [hqCol] at rq
      have hi4 : 4 ≤ i := (mem_Ico.mp hi).1
      have hmul := Nat.mul_le_mul_right T (show 4*(i+1) ≤ 5*i by omega)
      have lp4 := Nat.mul_lt_mul_of_pos_left lp (by decide : 0 < 4)
      have rq5 := Nat.mul_le_mul_left 5 rq
      nlinarith
    calc
      _ ≤ ∑ _i ∈ Ico 4 8, K := sum_le_sum localBound
      _ = _ := by norm_num
  have boundj (j : ℕ) :
      ∑ p ∈ S with dyadic p = j, (1:ℝ)/p ≤ (4*K : ℝ)*(1/2)^j := by
    have ha (p : ℕ) (hp : p ∈ S.filter (fun p => dyadic p = j)) :
        (1:ℝ)/p ≤ (1/2)^j := by
      have h : Nat.log 2 p = j := (mem_filter.mp hp).2
      have ppos := ((mem_filter.mp (mem_filter.mp hp).1).2).pos
      have lo := Nat.pow_log_le_self 2 (Nat.ne_of_gt ppos)
      rw [h] at lo
      rw [div_pow, one_pow]
      exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast lo)
    calc
      _ ≤ ∑ _p ∈ S.filter (fun p => dyadic p = j), (1/2 : ℝ)^j := sum_le_sum ha
      _ = ((S.filter (fun p => dyadic p = j)).card : ℝ)*(1/2)^j := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast shell j) (by positivity)
  calc
    ∑ p ∈ S, (1:ℝ)/p =
        ∑ j ∈ S.image dyadic, ∑ p ∈ S with dyadic p = j, (1:ℝ)/p :=
      (sum_fiberwise_of_maps_to (fun p hp => mem_image_of_mem dyadic hp) _).symm
    _ ≤ ∑ j ∈ S.image dyadic, (4*K : ℝ)*(1/2)^j := sum_le_sum (fun j _ => boundj j)
    _ ≤ ∑' j : ℕ, (4*K : ℝ)*(1/2)^j :=
      (summable_geometric_two.mul_left (4*K:ℝ)).sum_le_tsum _ (fun j _ => by positivity)
    _ = (4*K : ℝ)*2 := by rw [tsum_mul_left, tsum_geometric_two]

/-- An explicit lower bound for every (nle k^2), using two disjoint blocks of (k) primes. -/
theorem finite_lower (n k : ℕ) (hn : 0 < n) (hsize : n ≤ k*k) :
    ∃ A : Finset ℕ, A.card = n ∧ (∀ a ∈ A, 2 ≤ a) ∧
      ∃ s : ℕ, 1 ≤ s ∧ ∀ B : Finset ℕ, B ⊆ Ico s (s+A.sup id) →
        (∏ a ∈ A, a) ∣ (∏ b ∈ B, b) → 2*n+1 ≤ B.card+4*k := by
  classical
  obtain ⟨P,hPk,hPrime, hNarrow⟩ := narrow_prime_family (2*k)
  obtain ⟨L,hLP,hLk⟩ := exists_subset_card_eq (show k ≤ P.card by omega)
  let R := P \ L
  have hRk : R.card = k := by rw [Finset.card_sdiff_of_subset hLP, hPk, hLk]; omega
  have hLR : Disjoint L R := Finset.disjoint_sdiff
  let products := (L ×ˢ R).image (fun p => p.1*p.2)
  have hinj : Set.InjOn (fun p : ℕ × ℕ => p.1*p.2) (↑(L ×ˢ R) : Set (ℕ × ℕ)) := by
    intro ⟨p,q⟩ h1 ⟨r,s⟩ h2 e
    have h1' := mem_product.mp h1
    have h2' := mem_product.mp h2
    have pp := hPrime p (hLP h1'.1)
    have pr := hPrime r (hLP h2'.1)
    have ps := hPrime s (mem_sdiff.mp h2'.2).1
    change p*q = r*s at e
    have d : p ∣ r*s := e ▸ dvd_mul_right p q
    have hpr : p = r := by
      rcases pp.dvd_mul.mp d with d | d
      · exact ((pr.dvd_iff_eq pp.ne_one).1 d).symm
      · have eq : p=s := ((ps.dvd_iff_eq pp.ne_one).1 d).symm
        exact False.elim (Finset.disjoint_left.mp hLR h1'.1 (eq ▸ h2'.2))
    subst r
    have hqs := Nat.eq_of_mul_eq_mul_left pp.pos e
    simp [hqs]
  have hproducts : products.card = k*k := by
    dsimp [products]
    rw [Finset.card_image_of_injOn hinj, Finset.card_product, hLk, hRk]
  obtain ⟨A,hA,hAc⟩ := exists_subset_card_eq (show n ≤ products.card by omega)
  have source (a : ℕ) (ha : a ∈ A) : ∃ p ∈ P, ∃ q ∈ P, a=p*q := by
    obtain ⟨⟨p,q⟩, hpq, rfl⟩ := mem_image.mp (hA ha)
    exact ⟨p,hLP (mem_product.mp hpq).1,q,(mem_sdiff.mp (mem_product.mp hpq).2).1,rfl⟩
  have diam (p : ℕ) (hp : p ∈ P) (q : ℕ) (hq : q ∈ P) : A.sup id < 2*(p*q) := by
    have hpos : 0 < p*q := Nat.mul_pos (hPrime p hp).pos (hPrime q hq).pos
    have supBound : A.sup id ≤ 2*(p*q)-1 := by
      apply Finset.sup_le
      intro a ha
      obtain ⟨u,hu,v,hv,rfl⟩ := source a ha
      have hm : (4*u)*(4*v) ≤ (5*p)*(5*q) :=
        Nat.mul_le_mul (hNarrow u hu p hp) (hNarrow v hv q hq)
      have hlt : u*v < 2*(p*q) := by nlinarith
      exact Nat.le_sub_one_of_lt hlt
    omega
  obtain ⟨s, hs, lo, lower⟩ := lower_from_centered_source P A n hn hAc hPrime source diam
  refine ⟨A,hAc,lo,s,hs,fun B hB hd => ?_⟩
  have h := lower B hB hd
  omega

/-- The classical unrestricted lower asymptotic, stated using the witnesses rather than a supremum. -/
theorem lower_asymptotic :
    ∀ ε > (0:ℝ), ∀ᶠ n : ℕ in atTop,
      ∃ A : Finset ℕ, A.card = n ∧ (∀ a ∈ A, 2 ≤ a) ∧
        ∃ s : ℕ, 1 ≤ s ∧ ∀ B : Finset ℕ, B ⊆ Ico s (s+A.sup id) →
          (∏ a ∈ A, a) ∣ (∏ b ∈ B, b) → (2-ε)*(n:ℝ) ≤ (B.card:ℝ) := by
  intro ε hε
  obtain ⟨T,hT⟩ := exists_nat_gt (8/ε)
  have hTpos : 0 < (T:ℝ) := lt_trans (by positivity) hT
  have hTe : 8 < (T:ℝ)*ε := by nlinarith [(div_lt_iff₀ hε).1 hT]
  filter_upwards [eventually_ge_atTop (max 1 (T*T))] with n hn
  have hn1 : 0 < n := by omega
  have hnT : T*T ≤ n := le_trans (le_max_right _ _) hn
  let k := n.sqrt+1
  have hk : n ≤ k*k := (Nat.lt_succ_sqrt n).le
  have hsT : T ≤ n.sqrt := Nat.le_sqrt.mpr hnT
  have hsq : (n.sqrt:ℝ)*(n.sqrt:ℝ) ≤ (n:ℝ) := by exact_mod_cast Nat.sqrt_le n
  have hrs : (T:ℝ) ≤ n.sqrt := by exact_mod_cast hsT
  have hsr : (1:ℝ) ≤ n.sqrt := by
    exact_mod_cast (Nat.le_sqrt.mpr (show 1*1 ≤ n by omega))
  have hmul : 8*(n.sqrt:ℝ) ≤ ε*(n:ℝ) := by
    have hTe' : 8 ≤ ε*(n.sqrt:ℝ) := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hTe' (show (0:ℝ) ≤ n.sqrt by positivity),
      mul_le_mul_of_nonneg_left hsq hε.le]
  obtain ⟨A,hA,lo,s,hs,hcov⟩ := finite_lower n k hn1 hk
  refine ⟨A,hA,lo,s,hs,fun B hB hd => ?_⟩
  have hNat := hcov B hB hd
  have hReal : (2:ℝ)*n+1 ≤ (B.card:ℝ)+4*(k:ℝ) := by exact_mod_cast hNat
  dsimp [k] at hReal
  push_cast at hReal
  nlinarith

#print axioms lower_from_centered_source
#print axioms narrow_prime_family
#print axioms finite_lower
#print axioms lower_asymptotic

end Erdos708.LowerIndependent
