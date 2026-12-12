import CoverLedger

/-!
# Products, cofactors and prime charges
-/

/-! ## Power Growth -/

/-! Integer power comparisons for repeated prime factors in Lemma 9. -/
namespace Erdos708.IntegralBound

/-- Match the integer output of MinimalPrimePowerBound to the exponent
hypothesis in FactorOK. Here k is one less than the source size. -/
theorem exponent_scaled_of_minimal_power (M p E k : Nat) (hk : 10 ≤ k)
    (h : M^k < (p*p)^k * E^(2*k+1)) : M^19 < E^40 * p^38 := by
  have he : 0 < E := by
    by_cases hx : E = 0
    · simp [hx] at h
    omega
  have h19 := Nat.pow_lt_pow_left h (show 19 ≠ 0 by decide)
  rw [Nat.mul_comm ((p*p)^k), Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm k 19,
    Nat.pow_mul, ← Nat.pow_mul E, ← Nat.pow_two, ← Nat.pow_mul (p^2),
    Nat.mul_comm k 19, Nat.pow_mul (p^2), ← Nat.pow_mul p] at h19
  have exp := Nat.pow_le_pow_right he (show (2*k+1)*19 ≤ 40*k by omega)
  have hb := Nat.lt_of_lt_of_le h19 (Nat.mul_le_mul_right _ exp)
  rw [Nat.pow_mul E, ← Nat.mul_pow] at hb
  exact Nat.lt_of_not_le (fun hbad => (Nat.not_le_of_lt hb)
    (Nat.pow_le_pow_left hbad _))

private theorem root19 {a b : Nat} (h : a^19 < b^19) : a < b :=
  Nat.lt_of_not_ge fun g => Nat.not_le_of_lt h (Nat.pow_le_pow_left g 19)

private theorem lower_base {E p t s : Nat}
    (h : 2401^19 < E^40*p^38) (he : E ≤ t)
    (test : t^40*s^38 ≤ 2401^19) : s+1 ≤ p := by
  have nn : ¬ p ≤ s := fun l => (Nat.not_le_of_lt h) (Nat.le_trans
    (Nat.mul_le_mul (Nat.pow_le_pow_left he 40) (Nat.pow_le_pow_left l 38)) test)
  omega

private theorem power_step {k b E p : Nat} (hp : 2 ≤ p) (hb : b ≤ p)
    (hk : 4 ≤ k) (he : k ≤ E) (test : 5^19 * k^40 ≤ b^((k-2)*19)) :
    5^19 * E^40 ≤ p^((E-2)*19) := by
  induction he with
  | refl => exact Nat.le_trans test (Nat.pow_le_pow_left hb _)
  | @step E h ih =>
    have hel : k ≤ E := h
    have inc : (E+1)^40 ≤ E^40 * p^19 := by
      have hh := Nat.pow_le_pow_left (show 4*(E+1) ≤ 5*E by omega) 40
      rw [Nat.mul_pow, Nat.mul_pow 5] at hh
      have gt : 5^40 ≤ 4^40 * p^19 := Nat.le_trans (by decide : 5^40 ≤ 4^40 * 2^19)
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hp 19))
      apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 4^40)
      rw [Nat.mul_comm (E^40), ← Nat.mul_assoc]
      exact Nat.le_trans hh (Nat.mul_le_mul_right _ gt)
    rw [show (E+1-2)*19 = (E-2)*19+19 by omega, Nat.pow_add]
    apply Nat.le_trans (Nat.mul_le_mul_left (5^19) inc)
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ ih

theorem exponent_growth (p E M : Nat) (hp : 2 ≤ p) (hM : 2401 ≤ M)
    (h : M^19 < E^40 * p^38) :
    (E = 2 → M < 5*p^2) ∧ (E = 3 → M < 11*p^2) ∧
    (3 ≤ E → M < p^E) ∧ (4 ≤ E → 5*M < p^E) := by
  have h0 := Nat.lt_of_le_of_lt (Nat.pow_le_pow_left hM 19) h
  have short (a : Nat) (ha : E^40 ≤ a^19) : M < a*p^2 := by
    apply root19
    rw [Nat.mul_pow, ← Nat.pow_mul]
    exact Nat.lt_of_lt_of_le h (Nat.mul_le_mul_right _ ha)
  have h3 : E = 3 → M < 11*p^2 := fun he => short 11 (by rw [he]; decide)
  have h4 : 4 ≤ E → 5*M < p^E := by
    intro he
    have growth : 5^19 * E^40 ≤ p^((E-2)*19) := by
      by_cases a : E ≤ 5
      · have hb : 10 ≤ p := lower_base (s := 9) h0 a (by decide)
        exact power_step hp hb (by decide) he (by decide)
      by_cases b : E ≤ 11
      · have hb : 4 ≤ p := lower_base (s := 3) h0 b (by decide)
        exact power_step (k := 6) hp hb (by decide) (by omega) (by decide)
      exact power_step (k := 12) hp hp (by decide) (by omega) (by decide)
    apply root19
    rw [Nat.mul_pow, ← Nat.pow_mul]
    calc
      _ < 5^19 * (E^40 * p^38) := Nat.mul_lt_mul_of_pos_left h (by decide)
      _ ≤ p^((E-2)*19) * p^38 := by
        rw [← Nat.mul_assoc]
        exact Nat.mul_le_mul_right _ growth
      _ = _ := by rw [← Nat.pow_add, show (E-2)*19+38 = E*19 by omega]
  refine ⟨fun he => short 5 (by rw [he]; decide), h3, ?_, h4⟩
  intro he
  by_cases a : E = 3
  · have hb : 11 ≤ p := lower_base (s := 10) (t := 3) h0 (by omega) (by decide)
    apply Nat.lt_of_lt_of_le (h3 a)
    rw [a, show p^3 = p * p^2 from Nat.pow_succ']
    exact Nat.mul_le_mul_right _ hb
  exact Nat.lt_of_le_of_lt (show M ≤ 5*M by omega) (h4 (by omega))

end Erdos708.IntegralBound

/-! ## Product Mass -/

/-! A product comparison for a list of prime occurrences. The cost of
each occurrence is measured in integer units. Repeated bases are allowed. -/
namespace Erdos708.IntegralBound

private theorem product_mass_power (xs : List Nat) (cost E : Nat → Nat) (M B : Nat)
    (hp : ∀ p ∈ xs, 0 < p) (growth : ∀ p ∈ xs, M ≤ p^(E p))
    (cap : ∀ p ∈ xs, E p * cost p ≤ B) :
    M^(xs.map cost).sum ≤ (product xs)^B := by
  induction xs with
  | nil => simp [product]
  | cons p ps ih =>
    rw [List.map_cons, List.sum_cons, Nat.pow_add, product, Nat.mul_pow]
    apply Nat.mul_le_mul
    · have h := Nat.pow_le_pow_left (growth p (by simp)) (cost p)
      rw [← Nat.pow_mul] at h
      exact Nat.le_trans h (Nat.pow_le_pow_right (hp p (by simp)) (cap p (by simp)))
    · exact ih (fun q hq => hp q (by simp [hq]))
        (fun q hq => growth q (by simp [hq])) (fun q hq => cap q (by simp [hq]))

theorem product_mass (xs : List Nat) (cost E : Nat → Nat) (M B : Nat) (hM : 1 < M)
    (hp : ∀ p ∈ xs, 0 < p) (growth : ∀ p ∈ xs, M ≤ p^(E p))
    (cap : ∀ p ∈ xs, E p * cost p ≤ B) (size : product xs ≤ M) :
    (xs.map cost).sum ≤ B := by
  apply (Nat.pow_le_pow_iff_right hM).mp
  exact Nat.le_trans (product_mass_power xs cost E M B hp growth cap)
    (Nat.pow_le_pow_left size B)

theorem product_half_mass (xs : List Nat) (cost E : Nat → Nat) (M B : Nat) (hM : 1 < M)
    (hp : ∀ p ∈ xs, 0 < p) (growth : ∀ p ∈ xs, M ≤ p^(E p))
    (cap : ∀ p ∈ xs, E p * cost p ≤ B) (size : (product xs)^2 ≤ M) :
    2 * (xs.map cost).sum ≤ B := by
  apply (Nat.pow_le_pow_iff_right hM).mp
  have h := Nat.pow_le_pow_left (product_mass_power xs cost E M B hp growth cap) 2
  rw [← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm _ 2, Nat.mul_comm B 2,
    Nat.pow_mul (product xs)] at h
  exact Nat.le_trans h (Nat.pow_le_pow_left size B)

end Erdos708.IntegralBound

/-! ## Small Mass -/

/-! The short residual products in the proof of Lemma 9. -/
namespace Erdos708.IntegralBound

private theorem small_shape (xs : List Nat) (hp : ∀ p ∈ xs, 2 ≤ p)
    (size : product xs ≤ 7) :
    xs = [] ∨ (∃ x, xs = [x]) ∨ ∃ x y, xs = [x,y] ∧ x ≤ 3 ∧ y ≤ 3 := by
  match xs with
  | [] => exact .inl rfl
  | [x] => exact .inr (.inl ⟨x, rfl⟩)
  | [x,y] =>
    simp only [List.forall_mem_cons] at hp
    simp only [product, Nat.mul_one] at size
    have := Nat.mul_le_mul_left x hp.2.1
    have := Nat.mul_le_mul_right y hp.1
    exact .inr (.inr ⟨x,y,rfl,by omega,by omega⟩)
  | x :: y :: z :: zs =>
    simp only [List.forall_mem_cons] at hp
    have hz : 1 ≤ product zs := by
      have h := hp.2.2.2
      clear hp size
      induction zs with
      | nil => exact Nat.le_refl _
      | cons w ws ih =>
        rw [product]
        exact Nat.mul_pos (by have := h w (by simp); omega)
          (ih (fun p hm => h p (by simp [hm])))
    have h8 := Nat.mul_le_mul hp.1 (Nat.mul_le_mul hp.2.1 (Nat.mul_le_mul hp.2.2.1 hz))
    simp only [product] at size
    omega

theorem small_mass (xs : List Nat) (cost : Nat → Nat) (B : Nat)
    (hp : ∀ p ∈ xs, 2 ≤ p)
    (cap : ∀ p ∈ xs, (if p = 2 then 21 else if p = 3 then 15 else 7) * cost p ≤ B)
    (size : product xs ≤ 7) : 6 * (xs.map cost).sum ≤ B := by
  rcases small_shape xs hp size with rfl | ⟨x,rfl⟩ | ⟨x,y,rfl,hx,hy⟩
  · simp
  · have h := cap x (by simp)
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    split at h
    · omega
    split at h <;> omega
  · have mid : ∀ a ∈ [x,y], a ≤ 3 → 15 * cost a ≤ B := by
      intro a ha h3
      have := hp a ha
      have h := cap a ha
      split at h
      · omega
      split at h <;> omega
    have := mid x (by simp) hx
    have := mid y (by simp) hy
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    omega

theorem tiny_shape (xs : List Nat) (hp : ∀ p ∈ xs, 2 ≤ p ∧ (p = 2 ∨ p%2 = 1))
    (size : product xs ≤ 4) : xs = [] ∨ xs = [2] ∨ xs = [3] ∨ xs = [2,2] := by
  rcases small_shape xs (fun p h => (hp p h).1) (by omega) with
    rfl | ⟨x,rfl⟩ | ⟨x,y,rfl,_,_⟩
  · exact .inl rfl
  · have := hp x (by simp)
    simp only [product, Nat.mul_one] at size
    rcases (show x = 2 ∨ x = 3 by omega) with rfl|rfl <;> simp
  · have hx := (hp x (by simp)).1
    have hy := (hp y (by simp)).1
    simp only [product, Nat.mul_one] at size
    have := Nat.mul_le_mul_left x hy
    have := Nat.mul_le_mul_right y hx
    rw [show x = 2 by omega, show y = 2 by omega]
    simp

end Erdos708.IntegralBound

/-! ## Row Basics -/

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

/-! ## Cofactor Sizes -/

namespace Erdos708.IntegralBound

theorem remove_factor (M p d C : Nat) (hm : 0 < M) (h : p*d ≤ M)
    (hp : M < C*p^2) : d^2 < C*M := by
  have h₁ := Nat.pow_le_pow_left h 2
  have h₂ := Nat.mul_lt_mul_of_pos_right hp hm
  rw [Nat.mul_pow, Nat.pow_two M] at h₁
  rw [Nat.mul_comm C, Nat.mul_assoc] at h₂
  exact Nat.lt_of_mul_lt_mul_left (Nat.lt_of_le_of_lt h₁ h₂)

theorem remove_again (M q s A C : Nat) (hm : 0 < M) (h : (q*s)^2 ≤ A*M)
    (hq : M < C*q^2) : s^2 ≤ A*C-1 := by
  rw [Nat.mul_pow] at h
  by_cases ha : A = 0
  · have hq' : 0 < q^2 := by
      apply Nat.pos_of_ne_zero
      intro hz
      rw [hz, Nat.mul_zero] at hq
      omega
    apply Nat.le_of_mul_le_mul_left _ hq'
    simpa [ha] using h
  have h₂ := Nat.mul_lt_mul_of_pos_left hq (Nat.pos_of_ne_zero ha)
  rw [← Nat.mul_assoc, Nat.mul_comm (A*C)] at h₂
  have := Nat.lt_of_mul_lt_mul_left (Nat.lt_of_le_of_lt h h₂)
  omega

theorem square_complement (M q d : Nat) (h : q*d ≤ M) (hq : M < q^2) :
    d^2 ≤ M := by
  have h₁ := Nat.pow_le_pow_left h 2
  rw [Nat.mul_pow, Nat.pow_two M] at h₁
  exact Nat.le_of_mul_le_mul_left (Nat.le_trans h₁ (Nat.mul_le_mul_right M (Nat.le_of_lt hq)))
    (Nat.lt_of_le_of_lt (Nat.zero_le M) hq)

end Erdos708.IntegralBound

/-! ## Two Exceptions -/

namespace Erdos708.IntegralBound

/-- Two exponent-two occurrences may leave a cofactor of size at most four.
The two prices and the small-base estimates pay for this remainder. -/
theorem pair_cost (M D : Nat) (z c E : Nat → Nat) (p q : Nat) (s : List Nat)
    (hm : 2401 ≤ M) (h : ∀ r ∈ p::q::s, FactorOK M D z c E r)
    (hp : p^2 ≤ M) (hq : q^2 ≤ M) (ep : E p = 2) (eq : E q = 2)
    (sz : product s ≤ 4)
    (cap : ∀ r ∈ p::q::s, E r * c r ≤ 2*D - ((p::q::s).map z).sum) :
    ((p::q::s).map c).sum ≤ 2*D - ((p::q::s).map z).sum := by
  simp only [List.forall_mem_cons, List.map_cons, List.sum_cons] at h cap ⊢
  have pp := h.1
  have pq := h.2.1
  have hs := h.2.2
  have ht := short_cost s _ hm hs cap.2.2 (by omega)
  obtain ⟨cp,cq,_⟩ := cap
  rw [ep] at cp
  rw [eq] at cq
  by_cases a : c p = 0
  · omega
  by_cases b : c q = 0
  · omega
  by_cases zc : (s.map c).sum = 0
  · omega
  have zp := pp.price_bound hp (by omega)
  have zq := pq.price_bound hq (by omega)
  have fp := pp.fee
  have fq := pq.fee
  rw [ep] at fp
  rw [eq] at fq
  rcases tiny_shape s (fun r hr => (hs r hr).parity) sz with rfl|rfl|rfl|rfl
  · simp at zc
  · simp at zc ⊢
    have := price2 (hs 2 (by simp)) hm (by omega)
    omega
  · simp at zc ⊢
    have := price3 (hs 3 (by simp)) hm (by omega)
    omega
  · simp at zc ⊢
    have := price2 (hs 2 (by simp)) hm (by omega)
    omega

end Erdos708.IntegralBound

/-! ## Large Cofactor -/

namespace Erdos708.IntegralBound

/-- Estimate for the complementary factor of the unique large prime in
a row. The square test permits twice the residual price budget. -/
theorem cofactor_cost (M D : Nat) (z c E : Nat → Nat) (xs : List Nat)
    (hm : 2401 ≤ M) (h : ∀ p ∈ xs, FactorOK M D z c E p)
    (size : (product xs)^2 ≤ M)
    (cap : ∀ p ∈ xs, E p * c p ≤ 2 * (D - (xs.map z).sum)) :
    (xs.map c).sum ≤ D - (xs.map z).sum := by
  have sq : ∀ p ∈ xs, p^2 ≤ M := by
    intro p hp
    have hl := base_in_product xs (fun r hr => (h r hr).pos) p hp
    exact Nat.le_trans (Nat.pow_le_pow_left hl 2) size
  by_cases ex : ∃ p ∈ xs, E p = 2
  case neg =>
    have hg : ∀ p ∈ xs, M ≤ p^(E p) := by
      intro p hp
      have h₂ := (h p hp).at_least_two (sq p hp)
      have hne : E p ≠ 2 := fun he => ex ⟨p,hp,he⟩
      exact Nat.le_of_lt ((exponent_growth p (E p) M (h p hp).parity.1 hm
        (h p hp).exponent).2.2.1 (by omega))
    have hh := product_half_mass xs c E M _ (by omega)
      (fun p hp => (h p hp).pos) hg cap size
    omega
  obtain ⟨p,hp,ep⟩ := ex
  have pp := h p hp
  have hg := (exponent_growth p (E p) M pp.parity.1 hm pp.exponent).1 ep
  let s := xs.erase p
  have perm : xs.Perm (p::s) := List.perm_cons_erase hp
  have sub : s ⊆ xs := List.erase_sublist.subset
  have hs : ∀ r ∈ s, FactorOK M D z c E r := fun r hr => h r (sub hr)
  rw [product_perm perm, product] at size
  have hsmall := remove_again M p (product s) 1 5 (by omega) (by simpa using size) hg
  have sz : product s ≤ 2 := by
    by_cases h3 : 3 ≤ product s
    · have := Nat.pow_le_pow_left h3 2
      omega
    omega
  have cp := cap p hp
  rw [ep] at cp
  rw [sum_perm_nat c perm, sum_perm_nat z perm]
  rw [sum_perm_nat z perm] at cp cap
  rcases tiny_shape s (fun r hr => (hs r hr).parity) (by omega) with hs0|hs2|hs3|hs4
  · simp [hs0] at cp ⊢
    omega
  · have h₂ := hs 2 (by simp [hs2])
    have c₂ := cap 2 (sub (by simp [hs2]))
    have e₂ := h₂.at_least_two (by omega)
    have hc := Nat.mul_le_mul_right (c 2) e₂
    simp [hs2] at c₂ cp ⊢
    by_cases cz : c 2 = 0
    · omega
    by_cases pz : c p = 0
    · omega
    have zp := pp.price_bound (sq p hp) (by omega)
    have fp := pp.fee
    rw [ep] at fp
    have := price2 h₂ hm (by omega)
    omega
  · simp [hs3,product] at sz
  · simp [hs4,product] at sz

#print axioms cofactor_cost
end Erdos708.IntegralBound

/-! ## Row Bound -/

/-!
Lemma 9 over finite lists of prime occurrences, with integer prices.
The premise `Tests` is equation (8) for the cofactors supported on this row.
Natural subtraction implements the nonnegative part. Repetitions are allowed.
-/
namespace Erdos708.IntegralBound

private theorem product_append_row (xs ys : List Nat) :
    product (xs ++ ys) = product xs * product ys := by
  induction xs with
  | nil => simp [product]
  | cons x xs ih => simp only [List.cons_append, product, ih, Nat.mul_assoc]

private theorem sum_append_nat (xs ys : List Nat) : (xs ++ ys).sum = xs.sum + ys.sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih, Nat.add_assoc]

/-- For primes up to the square root of M, separate occurrences with E = 2
before applying the multiplicative bound. -/
theorem small_row_cost (M D : Nat) (z c E : Nat → Nat) (xs : List Nat)
    (hm : 2401 ≤ M) (h : ∀ p ∈ xs, FactorOK M D z c E p)
    (size : product xs ≤ M) (sm : ∀ p ∈ xs, p^2 ≤ M)
    (cap : ∀ p ∈ xs, E p * c p ≤ 2*D - (xs.map z).sum) :
    (xs.map c).sum ≤ 2*D - (xs.map z).sum := by
  let B := 2*D - (xs.map z).sum
  have low : ∀ p ∈ xs, 2 ≤ E p := fun p hp => (h p hp).at_least_two (sm p hp)
  have bounds := fun p hp => exponent_growth p (E p) M (h p hp).parity.1 hm (h p hp).exponent
  by_cases ex : ∃ p ∈ xs, E p = 2
  case neg =>
    apply product_mass xs c E M B (by omega) (fun p hp => (h p hp).pos) _ cap size
    intro p hp
    have := low p hp
    have ne : E p ≠ 2 := fun eq => ex ⟨p,hp,eq⟩
    exact Nat.le_of_lt ((bounds p hp).2.2.1 (by omega))
  obtain ⟨p,hp,ep⟩ := ex
  let ys := xs.erase p
  have pr : xs.Perm (p::ys) := List.perm_cons_erase hp
  have sub : ys ⊆ xs := List.erase_sublist.subset
  have small : (product ys)^2 < 5*M := remove_factor M p (product ys) 5
    (by omega) (by rwa [product_perm pr, product] at size) ((bounds p hp).1 ep)
  have cp : 2*c p ≤ B := by rw [← ep]; exact cap p hp
  by_cases exq : ∃ q ∈ ys, E q ≤ 3
  case neg =>
    have hy := product_half_mass ys c E (5*M) B (by omega)
      (fun r hr => (h r (sub hr)).pos) (by
        intro r hr
        have ne : ¬E r ≤ 3 := fun he => exq ⟨r,hr,he⟩
        exact Nat.le_of_lt ((bounds r (sub hr)).2.2.2 (by omega)))
      (fun r hr => cap r (sub hr)) (Nat.le_of_lt small)
    change (xs.map c).sum ≤ B
    rw [sum_perm_nat c pr, List.map_cons, List.sum_cons]
    omega
  obtain ⟨q,hq,eq⟩ := exq
  let s := ys.erase q
  have qr : ys.Perm (q::s) := List.perm_cons_erase hq
  have pq := pr.trans (qr.cons p)
  have hq' := sub hq
  have h2 := low q hq'
  rw [product_perm qr, product] at small
  by_cases is2 : E q = 2
  · have st := remove_again M q (product s) 5 5 (by omega) (Nat.le_of_lt small)
      ((bounds q hq').1 is2)
    have sz : product s ≤ 4 := by
      by_cases g : 5 ≤ product s
      · have := Nat.pow_le_pow_left g 2
        omega
      omega
    rw [sum_perm_nat c pq, sum_perm_nat z pq]
    apply pair_cost M D z c E p q s hm (fun r hr => h r (pq.symm.subset hr))
      (sm _ hp) (sm _ hq') ep is2 sz
    rw [← sum_perm_nat z pq]
    exact fun r hr => cap r (pq.symm.subset hr)
  · have is3 : E q = 3 := by omega
    have st := remove_again M q (product s) 5 11 (by omega) (Nat.le_of_lt small)
      ((bounds q hq').2.1 is3)
    have sz : product s ≤ 7 := by
      by_cases g : 8 ≤ product s
      · have := Nat.pow_le_pow_left g 2
        omega
      omega
    have inc : s ⊆ xs := fun _ hr => sub (List.mem_of_mem_erase hr)
    have cs := short_cost s B hm (fun r hr => h r (inc hr)) (fun r hr => cap r (inc hr)) sz
    have cq : 3*c q ≤ B := by rw [← is3]; exact cap _ hq'
    change (xs.map c).sum ≤ B
    rw [sum_perm_nat c pq]
    simp only [List.map_cons, List.sum_cons]
    omega

/-- The multiplicity of a prime in a test cofactor may exceed its
multiplicity in the row. Only the support and product are constrained. -/
def Tests (M D : Nat) (z c E : Nat → Nat) (xs : List Nat) : Prop :=
  ∀ p ∈ xs, ∀ ys : List Nat, ys ⊆ xs → p * product ys ≤ M →
    E p * c p ≤ 2*D - (z p + (ys.map z).sum)

/-- Full row inequality. If q exceeds the square root of M, the remaining
product d admits the additional test d²/p for each of its factors p. -/
theorem row_cost (M D : Nat) (z c E : Nat → Nat) (xs : List Nat)
    (hm : 2401 ≤ M) (h : ∀ p ∈ xs, FactorOK M D z c E p)
    (size : product xs ≤ M) (test : Tests M D z c E xs) :
    (xs.map c).sum ≤ 2*D - (xs.map z).sum := by
  have cap : ∀ p ∈ xs, E p * c p ≤ 2*D - (xs.map z).sum := by
    intro p hp
    have perm := List.perm_cons_erase hp
    rw [sum_perm_nat z perm, List.map_cons, List.sum_cons]
    exact test p hp _ List.erase_sublist.subset (by rwa [product_perm perm, product] at size)
  by_cases big : ∃ q ∈ xs, M < q^2
  case neg =>
    exact small_row_cost M D z c E xs hm h size
      (fun p hp => Nat.le_of_not_gt (fun hh => big ⟨p,hp,hh⟩)) cap
  obtain ⟨q,hq,hbig⟩ := big
  let ds := xs.erase q
  have perm : xs.Perm (q::ds) := List.perm_cons_erase hq
  have sub : ds ⊆ xs := List.erase_sublist.subset
  have sq := square_complement M q (product ds)
    (by rwa [product_perm perm, product] at size) hbig
  have cd := cofactor_cost M D z c E ds hm (fun p hp => h p (sub hp)) sq (by
    intro p hp
    let ys := ds.erase p ++ ds
    have inc : ys ⊆ xs := by
      intro r hr
      rcases List.mem_append.mp hr with hh|hh
      · exact sub (List.mem_of_mem_erase hh)
      · exact sub hh
    have pr := List.perm_cons_erase hp
    have eq : p * product (ds.erase p) = product ds := (product_perm pr).symm
    have row := test p (sub hp) ys inc (by
      unfold ys
      rw [product_append_row, ← Nat.mul_assoc, eq, ← Nat.pow_two]
      exact sq)
    have pr2 := sum_perm_nat z pr
    simp only [List.map_cons, List.sum_cons] at pr2
    have total : (ys.map z).sum = ((ds.erase p).map z).sum + (ds.map z).sum := by
      unfold ys
      rw [List.map_append, sum_append_nat]
    omega)
  have half := (h q hq).fee
  have cc := cap q hq
  rw [sum_perm_nat z perm, List.map_cons, List.sum_cons] at cc ⊢
  rw [sum_perm_nat c perm, List.map_cons, List.sum_cons]
  have ec := Nat.le_mul_of_pos_left (c q) (h q hq).epos
  omega

#print axioms row_cost
end Erdos708.IntegralBound

/-! ## Prime Row Tests -/

/-! Connect the prime ledger to Lemma 9. Here c p is the scaled share
per occurrence. Cofactor tests allow repeated factors. -/
namespace Erdos708.IntegralBound

structure LedgerBounds (M : Nat) (D : Int) (ps : List Entry)
    (z c E : Nat → Nat) : Prop where
  prices : ∀ e ∈ ps, e.z = (z e.p : Int)
  share : ∀ e ∈ ps, (↑(E e.p * c e.p) : Int) = residual D e
  pure : ∀ e ∈ ps, ∀ j : Nat, 2 ≤ j → e.p ^ j ≤ M →
    capped D (↑j * e.z) ≤ e.stock
  cofactor : ∀ e ∈ ps, ∀ ys : List Nat, ys ⊆ ps.map Entry.p → e.p * product ys ≤ M →
    ∃ V : Int, (e.stock ≥ (↑(ys.map z).sum : Int) - V ∨ e.stock ≥ fee D e) ∧
      e.delta ≥ capped D V

private theorem pos_residual_cap (D j : Int) (e : Entry)
    (he : good D e) (hr : 0 < residual D e) (hs : capped D (j * e.z) ≤ e.stock) :
    residual D e + j * e.z + e.z ≤ 2 * D := by
  unfold good at he
  unfold residual fee at hr ⊢
  unfold capped hinge at hs
  omega

theorem ledger_factor {M : Nat} {D : Int} {ps : List Entry} {z c E : Nat → Nat}
    (big : 2401 ≤ M) (h : LedgerBounds M D ps z c E)
    (e : Entry) (he : e ∈ ps) (hg : good D e)
    (parity : 2 ≤ e.p ∧ (e.p = 2 ∨ e.p % 2 = 1))
    (expo : M^19 < E e.p ^ 40 * e.p ^ 38) : FactorOK M D.toNat z c E e.p := by
  have hz := h.prices e he
  have hc := h.share e he
  have ep : 0 < E e.p := by
    by_cases h0 : E e.p = 0
    · simp [h0] at expo
    · omega
  have cap (j : Nat) (hj : 2 ≤ j) (hm : e.p ^ j ≤ M) (pos : 0 < c e.p) :
      residual D e + (j : Int) * e.z + e.z ≤ 2 * D := by
    have hp := Nat.mul_pos ep pos
    exact pos_residual_cap D j e hg (by omega) (h.pure e he j hj hm)
  refine ⟨parity, expo, ?_, ?_, ?_, ?_⟩
  · unfold good at hg
    unfold residual fee at hc
    omega
  · intro hm pos
    have hb := cap 2 (by decide) hm pos
    omega
  · intro eq pos
    have hb := cap 11 (by decide) (by rw [eq]; exact Nat.le_trans (by decide) big) pos
    omega
  · intro eq pos
    have hb := cap 7 (by decide) (by rw [eq]; exact Nat.le_trans (by decide) big) pos
    omega

theorem priced_admissible {M : Nat} {D : Int} {ps : List Entry} {z c E : Nat → Nat}
    (big : 2401 ≤ M) (pos : 0 < D) (h : LedgerBounds M D ps z c E)
    (hg : ∀ e ∈ ps, good D e)
    (parity : ∀ e ∈ ps, 2 ≤ e.p ∧ (e.p = 2 ∨ e.p % 2 = 1))
    (expo : ∀ e ∈ ps, M^19 < E e.p ^ 40 * e.p ^ 38)
    (xs : List Nat) (sub : xs ⊆ ps.map Entry.p) (size : product xs ≤ M) :
    admissible D (pricedRow z c xs) := by
  have ok : ∀ p ∈ xs, FactorOK M D.toNat z c E p := by
    intro p hp
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp (sub hp)
    exact ledger_factor big h e he (hg e he) (parity e he) (expo e he)
  have test : Tests M D.toNat z c E xs := by
    intro p hp ys hy hm
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp (sub hp)
    obtain ⟨V,hs,hd⟩ := h.cofactor e he ys (fun _ hq => sub (hy hq)) hm
    have ht := residual_test D _ V e (hg e he) hs hd
    have hc := h.share e he
    have hz := h.prices e he
    omega
  have hb := row_cost M D.toNat z c E xs big ok size test
  simp only [admissible, pricedRow]
  omega

#print axioms ledger_factor
#print axioms priced_admissible
end Erdos708.IntegralBound
