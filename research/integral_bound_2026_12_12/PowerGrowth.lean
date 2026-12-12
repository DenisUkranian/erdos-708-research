import Lean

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
