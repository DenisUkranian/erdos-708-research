import HotWeight
import Mathlib.Tactic.Ring

/-! Classifying rows of weight at least 39/20, including saturated prime powers. -/
namespace Erdos708.IntegralBound.Root
open Finset
noncomputable section

def mass (P : Finset ℕ) (z : ℕ → ℝ) (a : ℕ) :=
  ∑ p ∈ P, z p * (a.factorization p : ℝ)

def marked (P : Finset ℕ) (z : ℕ → ℝ) (a : ℕ) : Prop :=
  ∃ d : ℕ, 0 < d ∧ d < a ∧ d ∣ a ∧ 11/10 ≤ hotCapped P z d

theorem cap_floor (P : Finset ℕ) (z : ℕ → ℝ)
    (hz : ∀ p ∈ P, 0 ≤ z p) (a : ℕ) :
    min 1 (mass P z a) ≤ hotCapped P z a := by
  by_cases h : ∀ p ∈ P, z p * (a.factorization p : ℝ) ≤ 1
  · apply (min_le_right _ _).trans
    apply sum_le_sum
    intro p hp
    exact le_min (h p hp) le_rfl
  push Not at h
  obtain ⟨p,hp,h⟩ := h
  apply (min_le_left _ _).trans
  unfold hotCapped
  rw [← sum_erase_add _ _ hp,min_eq_left h.le]
  exact le_add_of_nonneg_left (sum_nonneg fun q hq =>
    le_min zero_le_one (mul_nonneg (hz _ (mem_erase.mp hq).2) (by positivity)))

theorem saturation (P : Finset ℕ) (z : ℕ → ℝ)
    (hz : ∀ p ∈ P, 0 ≤ z p ∧ z p ≤ 1) (a p : ℕ) (ha : 0 < a)
    (hp : p ∈ P) (pr : p.Prime) (high : 39/20 ≤ mass P z a)
    (sat : 1 < z p * (a.factorization p : ℝ))
    (small : z p * (a.factorization p : ℝ) ≤ 33/20) :
    marked P z a := by
  have zp := hz p hp
  have e : 2 ≤ a.factorization p := by
    by_contra! l
    have l' : (a.factorization p : ℝ) ≤ 1 := by exact_mod_cast (show a.factorization p ≤ 1 by omega)
    nlinarith
  have dv : p ∣ a := by
    simpa using (pow_dvd_pow p (show 1 ≤ a.factorization p by omega)).trans (Nat.ordProj_dvd a p)
  obtain ⟨d,eq⟩ := dv
  have hd : 0 < d := Nat.pos_of_ne_zero (by intro h; simp [h] at eq; omega)
  have lt : d < a := by rw [eq]; exact lt_mul_of_one_lt_left hd pr.one_lt
  refine ⟨d,hd,lt,eq ▸ dvd_mul_left _ _,?_⟩
  have factor : a.factorization = Finsupp.single p 1 + d.factorization := by
    rw [eq,Nat.factorization_mul pr.ne_zero hd.ne',pr.factorization]
  have away : mass (P.erase p) z d + z p * (a.factorization p : ℝ) = mass P z a := by
    unfold mass
    rw [← sum_erase_add _ _ hp]
    congr 1
    apply sum_congr rfl
    intro q hq
    simp [factor,(mem_erase.mp hq).1]
  have dp : a.factorization p = 1 + d.factorization p := by simp [factor]
  have half : z p * (a.factorization p : ℝ) ≤ 2 * (z p * (d.factorization p : ℝ)) := by
    have ed : (a.factorization p : ℝ) ≤ 2 * (d.factorization p : ℝ) := by
      exact_mod_cast (show a.factorization p ≤ 2 * d.factorization p by omega)
    nlinarith
  have h := cap_floor (P.erase p) z (fun q hq => (hz _ (mem_erase.mp hq).2).1) d
  unfold hotCapped at *
  rw [← sum_erase_add _ _ hp]
  rcases min_choice (1:ℝ) (mass (P.erase p) z d) with l|l <;>
    rw [l] at h <;> rcases min_choice (1:ℝ) (z p * (d.factorization p : ℝ)) with k|k <;>
    rw [k] <;> linarith


theorem prime_mass (P : Finset ℕ) (z : ℕ → ℝ) {p : ℕ} (pr : p.Prime) :
    mass P z p = if p ∈ P then z p else 0 := by
  by_cases h : p ∈ P <;> simp [mass, pr.factorization, Finsupp.single_apply, apply_ite, h]

theorem mass_mul (P : Finset ℕ) (z : ℕ → ℝ) {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    mass P z (a*b) = mass P z a + mass P z b := by
  simp [mass, Nat.factorization_mul ha hb, mul_add, sum_add_distrib]

def strong (P : Finset ℕ) (z : ℕ → ℝ) (a : ℕ) : Prop :=
  ∃ p ∈ P, 33/20 < z p * (a.factorization p : ℝ)

theorem classify (P : Finset ℕ) (z : ℕ → ℝ)
    (pr : ∀ p ∈ P, Nat.Prime p) (hz : ∀ p ∈ P, 0 ≤ z p ∧ z p ≤ 1)
    (a : ℕ) (ha : 0 < a) (high : 39/20 ≤ mass P z a) :
    strong P z a ∨ marked P z a ∨
    (3 ≤ a.primeFactorsList.length ∧ 19/10 ≤ hotCapped P z a) ∨
    ∃ p ∈ P, ∃ q ∈ P, a = p*q ∧ 19/20 ≤ z p ∧ 19/20 ≤ z q := by
  by_cases h : strong P z a
  · exact .inl h
  right
  by_cases sat : ∃ p ∈ P, 1 < z p * (a.factorization p : ℝ)
  · obtain ⟨p,hp,b⟩ := sat
    exact .inl (saturation P z hz a p ha hp (pr p hp) high b
      (le_of_not_gt fun c => h ⟨p,hp,c⟩))
  push Not at sat
  right
  by_cases big : 3 ≤ a.primeFactorsList.length
  · left
    have cap : hotCapped P z a = mass P z a :=
      sum_congr rfl fun p hp => min_eq_right (sat p hp)
    exact ⟨big,by linarith⟩
  right
  have prod := Nat.prod_primeFactorsList ha.ne'
  have up (p : ℕ) (hp : p.Prime) : mass P z p ≤ 1 := by
    rw [prime_mass P z hp]
    split
    · exact (hz _ ‹_›).2
    · norm_num
  cases e : a.primeFactorsList with
  | nil =>
    rw [e,List.prod_nil] at prod
    rw [← prod] at high
    norm_num [mass] at high
  | cons p l =>
    have pp := Nat.prime_of_mem_primeFactorsList (n := a) (p := p) (by simp [e])
    cases l with
    | nil =>
      simp [e] at prod
      rw [← prod] at high
      linarith [up p pp]
    | cons q l =>
      have pq := Nat.prime_of_mem_primeFactorsList (n := a) (p := q) (by simp [e])
      have em : l = [] := by
        rw [e,List.length_cons,List.length_cons] at big
        exact List.length_eq_zero_iff.mp (by omega)
      simp [e,em] at prod
      rw [← prod,mass_mul P z pp.ne_zero pq.ne_zero] at high
      have lo (r : ℕ) (hr : r.Prime) (u : 19/20 ≤ mass P z r) :
          r ∈ P ∧ 19/20 ≤ z r := by
        rw [prime_mass P z hr] at u
        split at u
        · exact ⟨by assumption,u⟩
        · norm_num at u
      obtain ⟨u,w⟩ := lo p pp (by linarith [up q pq])
      obtain ⟨v,y⟩ := lo q pq (by linarith [up p pp])
      exact ⟨p,u,q,v,prod.symm,w,y⟩
end
end Erdos708.IntegralBound.Root
