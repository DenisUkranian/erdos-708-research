import HotDifferences
import Mathlib.Data.Real.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! A quadratic bound on the number of high-weight source rows with at least
three prime factors. It applies to the capped prime contributions in the
shifted-interval comparison, even when factors are repeated. -/

namespace Erdos708.IntegralBound
open Finset

/-- A weight sum on the shifted interval pays for the square root of the
number of rows having a proper divisor whose multiples all have weight ≥ 1.1. -/
theorem hot_weight_bound (A : Finset ℕ) (M s : ℕ) (V : ℕ → ℝ) (T : ℝ)
    (ha : A ⊆ Ioc 0 M)
    (budget : (∑ x ∈ Ioc s (s+M), min 1 (max (V x - 1) 0)) ≤ T)
    (hot : ∀ a ∈ A, ∃ d : ℕ, 0 < d ∧ d < a ∧ d ∣ a ∧
      ∀ x ∈ Ioc s (s+M), d ∣ x → 11/10 ≤ V x) :
    2 * (A.card : ℝ) ≤ (10 * T)^2 := by
  classical
  let H := (Ioc s (s+M)).filter fun x => 11/10 ≤ V x
  have marked : ∀ a ∈ A, ∃ d : ℕ, 0 < d ∧ d < a ∧ d ∣ a ∧
      ∀ x ∈ Ioc s (s+M), d ∣ x → x ∈ H := by
    intro a h
    obtain ⟨d,hd,lt,dv,w⟩ := hot a h
    exact ⟨d,hd,lt,dv,fun x hx dx => mem_filter.mpr ⟨hx,w x hx dx⟩⟩
  have cost : (H.card : ℝ) * (1/10) ≤ T := by
    calc
      _ = ∑ _ ∈ H, (1/10 : ℝ) := by simp
      _ ≤ ∑ x ∈ H, min 1 (max (V x - 1) 0) := by
        apply sum_le_sum
        intro x h
        have hx : 11/10 ≤ V x := (mem_filter.mp h).2
        exact le_min (by norm_num) (le_max_of_le_left (by linarith))
      _ ≤ _ := (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        (fun x _ _ => le_min zero_le_one (le_max_right _ _))).trans budget
  have count := (hot_differences A H M s ha marked).trans (Nat.sub_le _ _)
  have hs : (H.card : ℝ) ≤ 10 * T := by linarith
  calc
    _ ≤ (H.card : ℝ) * H.card := by exact_mod_cast count
    _ ≤ _ := by rw [← pow_two]; exact pow_le_pow_left₀ (by positivity) hs 2

private theorem triple_split (a : ℕ) (pos : 0 < a) (h : 3 ≤ a.primeFactorsList.length) :
    ∃ x y z : ℕ, 2 ≤ x ∧ 2 ≤ y ∧ 2 ≤ z ∧ a = x*y*z := by
  obtain ⟨x,y,w,L,e⟩ : ∃ x y w L, a.primeFactorsList = x :: y :: w :: L := by
    cases e : a.primeFactorsList with
    | nil => simp [e] at h
    | cons x l =>
      cases l with
      | nil => simp [e] at h
      | cons y l =>
        cases l with
        | nil => simp [e] at h
        | cons w L => exact ⟨x,y,w,L,rfl⟩
  have eq := Nat.prod_primeFactorsList pos.ne'
  rw [e,List.prod_cons,List.prod_cons,List.prod_cons,← mul_assoc x y] at eq
  have hx := Nat.prime_of_mem_primeFactorsList (n := a) (p := x) (by simp [e])
  have hy := Nat.prime_of_mem_primeFactorsList (n := a) (p := y) (by simp [e])
  have hw := Nat.prime_of_mem_primeFactorsList (n := a) (p := w) (by simp [e])
  have hz : 0 < w * L.prod := by
    by_contra! hn
    rw [Nat.eq_zero_of_le_zero hn, mul_zero] at eq
    omega
  exact ⟨x,y,w * L.prod,hx.two_le,hy.two_le,hw.two_le.trans
    (Nat.le_of_dvd hz (Nat.dvd_mul_right _ _)),eq.symm⟩

/-- The three pair products cover each factor twice. The inequality on V
expresses this property after capping the weights. -/
theorem hot_triples (A : Finset ℕ) (M s : ℕ) (V : ℕ → ℝ) (T : ℝ)
    (ha : A ⊆ Ioc 0 M)
    (budget : (∑ x ∈ Ioc s (s+M), min 1 (max (V x - 1) 0)) ≤ T)
    (mono : ∀ d x : ℕ, 0 < d → 0 < x → d ∣ x → V d ≤ V x)
    (pair : ∀ x y z : ℕ, 2 ≤ x → 2 ≤ y → 2 ≤ z →
      2 * V (x*y*z) ≤ V (x*y) + V (y*z) + V (z*x))
    (rows : ∀ a ∈ A, 3 ≤ a.primeFactorsList.length ∧ 19/10 ≤ V a) :
    2 * (A.card : ℝ) ≤ (10 * T)^2 := by
  apply hot_weight_bound A M s V T ha budget
  intro a h
  obtain ⟨rank,high⟩ := rows a h
  obtain ⟨x,y,z,hx,hy,hz,eq⟩ := triple_split a (mem_Ioc.mp (ha h)).1 rank
  have claim (d k : ℕ) (hd : 0 < d) (hk : 2 ≤ k) (prod : a = d*k) (big : 11/10 ≤ V d) :
      ∃ d : ℕ, 0 < d ∧ d < a ∧ d ∣ a ∧ ∀ t ∈ Ioc s (s+M), d ∣ t → 11/10 ≤ V t := by
    refine ⟨d,hd,?_,⟨k,prod⟩,fun t ht dt =>
      big.trans (mono d t hd (lt_of_le_of_lt (Nat.zero_le _) (mem_Ioc.mp ht).1) dt)⟩
    rw [prod]
    simpa using Nat.mul_lt_mul_of_pos_left (show 1 < k by omega) hd
  rw [eq] at high
  by_cases hxy : 11/10 ≤ V (x*y)
  · exact claim _ _ (by positivity) hz eq hxy
  by_cases hyz : 11/10 ≤ V (y*z)
  · exact claim (y*z) x (by positivity) hx (by rw [eq]; ac_rfl) hyz
  exact claim (z*x) y (by positivity) hy (by rw [eq]; ac_rfl)
    (by linarith [pair x y z hx hy hz])

/-- The capped weight of a positive integer at a finite set of prime bases. -/
noncomputable def hotCapped (P : Finset ℕ) (z : ℕ → ℝ) (a : ℕ) :=
  ∑ p ∈ P, min 1 (z p * (a.factorization p : ℝ))

private theorem cap_pairs (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    2 * min 1 (a+b+c) ≤ min 1 (a+b) + min 1 (b+c) + min 1 (c+a) := by
  have m := min_le_left (1 : ℝ) (a+b+c)
  have n := min_le_right (1 : ℝ) (a+b+c)
  rcases min_choice 1 (a+b) with u|u <;>
    rcases min_choice 1 (b+c) with v|v <;>
    rcases min_choice 1 (c+a) with w|w <;> rw [u,v,w] <;> linarith

theorem hotCapped_mono (P : Finset ℕ) (z : ℕ → ℝ) (hz : ∀ p ∈ P, 0 ≤ z p)
    (d x : ℕ) (hd : 0 < d) (hx : 0 < x) (dv : d ∣ x) :
    hotCapped P z d ≤ hotCapped P z x := by
  apply sum_le_sum
  intro p h
  have le : d.factorization p ≤ x.factorization p :=
    (Nat.factorization_le_iff_dvd hd.ne' hx.ne').mpr dv p
  exact min_le_min le_rfl (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr le) (hz p h))

theorem hotCapped_pairs (P : Finset ℕ) (z : ℕ → ℝ) (hz : ∀ p ∈ P, 0 ≤ z p)
    (x y w : ℕ) (hx : 2 ≤ x) (hy : 2 ≤ y) (hw : 2 ≤ w) :
    2 * hotCapped P z (x*y*w) ≤
      hotCapped P z (x*y) + hotCapped P z (y*w) + hotCapped P z (w*x) := by
  have nx : x ≠ 0 := by omega
  have ny : y ≠ 0 := by omega
  have nw : w ≠ 0 := by omega
  unfold hotCapped
  rw [mul_sum,← sum_add_distrib,← sum_add_distrib]
  apply sum_le_sum
  intro p h
  have hp := hz p h
  simp only [Nat.factorization_mul (mul_ne_zero nx ny) nw,
    Nat.factorization_mul nx ny, Nat.factorization_mul ny nw, Nat.factorization_mul nw nx,
    Finsupp.add_apply, Nat.cast_add, mul_add]
  exact cap_pairs _ _ _ (by positivity) (by positivity) (by positivity)

/-- For the actual capped weight, a row of weight at least 1.9 with at least
three prime factors always has a proper divisor of weight at least 1.1. -/
theorem hot_capped_triples (A : Finset ℕ) (M s : ℕ) (P : Finset ℕ) (z : ℕ → ℝ)
    (T : ℝ) (ha : A ⊆ Ioc 0 M) (hz : ∀ p ∈ P, 0 ≤ z p)
    (budget : (∑ x ∈ Ioc s (s+M), min 1 (max (hotCapped P z x - 1) 0)) ≤ T)
    (rows : ∀ a ∈ A, 3 ≤ a.primeFactorsList.length ∧ 19/10 ≤ hotCapped P z a) :
    2 * (A.card : ℝ) ≤ (10 * T)^2 :=
  hot_triples A M s _ T ha budget (hotCapped_mono P z hz) (hotCapped_pairs P z hz) rows

#print axioms hot_weight_bound
#print axioms hot_triples
#print axioms hot_capped_triples
end Erdos708.IntegralBound
