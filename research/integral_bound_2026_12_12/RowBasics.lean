import PowerGrowth
import ProductMass
import SmallMass

/-! Inputs to Lemma 9. Each occurrence is a single factor. We measure
prices and the cost per occurrence in units of a common denominator D.
The conditions top, two and three come from the pure-power tests in (9). -/
namespace Erdos708.IntegralBound

private theorem row_product_positive (A : List Nat) (pos : ∀ a ∈ A, 0 < a) :
    0 < product A := by
  induction A with
  | nil => exact Nat.zero_lt_one
  | cons a as ih =>
    exact Nat.mul_pos (pos a (by simp)) (ih (fun b hb => pos b (by simp [hb])))

/-- The four lower bounds used in Lemmas 3 and 9. -/
theorem small_constants (M p E : Nat) (big : 2401 ≤ M)
    (h : M^19 < E^40 * p^38) :
    (p = 2 → 21 ≤ E) ∧ (p = 3 → 15 ≤ E) ∧
    (p = 5 → 9 ≤ E) ∧ (p = 7 → 7 ≤ E) := by
  have step (b : Nat) (test : b^40*p^38 ≤ 2401^19) : b < E := by
    apply Nat.lt_of_not_le
    intro low
    exact (Nat.not_le_of_lt h) (Nat.le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left low 40))
      (Nat.le_trans test (Nat.pow_le_pow_left big 19)))
  refine ⟨?_,?_,?_,?_⟩
  · rintro rfl; exact step 20 (by decide)
  · rintro rfl; exact step 14 (by decide)
  · rintro rfl; exact step 8 (by decide)
  · rintro rfl; exact step 6 (by decide)

structure FactorOK (M D : Nat) (z c E : Nat → Nat) (p : Nat) : Prop where
  parity : 2 ≤ p ∧ (p = 2 ∨ p % 2 = 1)
  exponent : M^19 < E p ^ 40 * p ^ 38
  fee : E p * c p + z p ≤ D
  top : p^2 ≤ M → 0 < c p → E p * c p + 3*z p ≤ 2*D
  two : p = 2 → 0 < c p → E p * c p + 12*z p ≤ 2*D
  three : p = 3 → 0 < c p → E p * c p + 8*z p ≤ 2*D

variable {M D p : Nat} {z c E : Nat → Nat}

theorem FactorOK.pos (h : FactorOK M D z c E p) : 0 < p := by
  have := h.parity.1
  omega

theorem FactorOK.epos (h : FactorOK M D z c E p) : 0 < E p := by
  have hh := h.exponent
  by_cases he : E p = 0
  · simp [he] at hh
  · omega

theorem FactorOK.at_least_two (h : FactorOK M D z c E p) (hs : p^2 ≤ M) :
    2 ≤ E p := by
  have he := h.epos
  by_cases one : E p = 1
  · have hh := h.exponent
    have hl := Nat.pow_le_pow_left hs 19
    rw [← Nat.pow_mul] at hl
    rw [one, Nat.one_pow, Nat.one_mul] at hh
    exact False.elim ((Nat.not_le_of_lt hh) hl)
  omega

theorem FactorOK.cheap_small (h : FactorOK M D z c E p) (hm : 2401 ≤ M) :
    (if p = 2 then 21 else if p = 3 then 15 else 7) ≤ E p ∨ 7 < p := by
  have hs := small_constants M p (E p) hm h.exponent
  by_cases big : 7 < p
  · exact Or.inr big
  left
  have h7 : 7 ≤ E p := by
    apply Nat.le_of_not_gt
    intro low
    have hh := Nat.mul_le_mul (Nat.pow_le_pow_left (show E p ≤ 6 by omega) 40)
      (Nat.pow_le_pow_left (show p ≤ 7 by omega) 38)
    exact (Nat.not_le_of_lt h.exponent) (Nat.le_trans hh (Nat.le_trans
      (show 6^40*7^38 ≤ 2401^19 by decide) (Nat.pow_le_pow_left hm 19)))
  split
  · exact hs.1 (by assumption)
  · split <;> omega

theorem FactorOK.price_bound (h : FactorOK M D z c E p)
    (hs : p^2 ≤ M) (hc : 0 < c p) : 3*z p ≤ 2*D := by
  have := h.top hs hc
  omega

theorem price2 (h : FactorOK M D z c E 2) (hm : 2401 ≤ M) (hc : 0 < c 2) :
    6*(c 2 + z 2) ≤ D := by
  have hu := h.two rfl hc
  have hl := (small_constants M 2 (E 2) hm h.exponent).1 rfl
  have := Nat.mul_le_mul_right (c 2) hl
  omega

theorem price3 (h : FactorOK M D z c E 3) (hm : 2401 ≤ M) (hc : 0 < c 3) :
    4*(c 3 + z 3) ≤ D := by
  have hu := h.three rfl hc
  have hl := (small_constants M 3 (E 3) hm h.exponent).2.1 rfl
  have := Nat.mul_le_mul_right (c 3) hl
  omega

theorem sum_perm_nat {α : Type} {xs ys : List α} (f : α → Nat)
    (perm : xs.Perm ys) : (xs.map f).sum = (ys.map f).sum := by
  induction perm with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap => simp only [List.map_cons, List.sum_cons]; omega
  | trans _ _ ih hj => exact ih.trans hj

theorem base_in_product (xs : List Nat) (pos : ∀ p ∈ xs, 0 < p)
    (p : Nat) (hp : p ∈ xs) : p ≤ product xs := by
  apply Nat.le_of_dvd (row_product_positive xs pos)
  rw [product_perm (List.perm_cons_erase hp), product]
  exact Nat.dvd_mul_right _ _

theorem short_cost (xs : List Nat) (B : Nat) (hm : 2401 ≤ M)
    (h : ∀ p ∈ xs, FactorOK M D z c E p)
    (cap : ∀ p ∈ xs, E p * c p ≤ B) (size : product xs ≤ 7) :
    6 * (xs.map c).sum ≤ B := by
  apply small_mass _ _ _ (fun p hp => (h p hp).parity.1) _ size
  intro p hp
  have hl := base_in_product xs (fun q hq => (h q hq).pos) p hp
  have he := ((h p hp).cheap_small hm).resolve_right (by omega)
  exact Nat.le_trans (Nat.mul_le_mul_right _ he) (cap p hp)

end Erdos708.IntegralBound
