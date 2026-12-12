import PrimeLedger

namespace Erdos708.IntegralBound

/-- The exponent-two case of the price bound uses a spare factor of M to
absorb the loss from the estimate M < 5 p². -/
private theorem price_cube (M p : Nat) (big : 2401 ≤ M) (h : M < 5*p^2) :
    M^3 ≤ p^8 := by
  have h4 := Nat.pow_le_pow_left h.le 4
  rw [Nat.mul_pow, ← Nat.pow_mul] at h4
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 5^4)
  calc
    _ ≤ M * M^3 := Nat.mul_le_mul_right _ (le_trans (by decide : 5^4 ≤ 2401) big)
    _ = M^4 := (Nat.pow_succ' (m := M) (n := 3)).symm
    _ ≤ _ := h4

/-- Power form of the price bound when the assigned exponent is cheap.
The truncated subtraction accounts for the part already paid by the stock. -/
theorem cheap_price (M p E z D : Nat) (big : 2401 ≤ M) (hp : 2 ≤ p) (pm : p ≤ M)
    (hz : z ≤ D) (expo : M^19 < E^40*p^38) (cheap : M^z ≤ p^(2*D)) :
    M^(E*z + (D-z)) ≤ (p^E)^(2*D) * M^((Nat.log p M)*z - D) := by
  let k := Nat.log p M
  have pp : 0 < p := by omega
  have mp : 0 < M := pp.trans_le pm
  by_cases high : k+1 ≤ E
  · obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le high
    have grow : M ≤ p^(k+1) := (Nat.lt_pow_succ_log_self hp M).le
    have budget : (k+1+u)*z + (D-z) ≤ 2*D + z*u + (k*z-D) := by
      rw [Nat.add_mul, Nat.add_mul, Nat.one_mul, Nat.mul_comm u z]
      omega
    calc
      _ ≤ M^(2*D + z*u + (k*z-D)) := Nat.pow_le_pow_right mp budget
      _ = (M^(2*D) * (M^z)^u) * M^(k*z-D) := by
        rw [Nat.pow_add, Nat.pow_add M (2*D), Nat.pow_mul M z]
      _ ≤ ((p^(k+1))^(2*D) * (p^(2*D))^u) * M^(k*z-D) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul
          (Nat.pow_le_pow_left grow _) (Nat.pow_le_pow_left cheap _))
      _ = _ := by
        rw [Nat.pow_add p (k+1), Nat.mul_pow, ← Nat.pow_mul p (2*D),
          Nat.mul_comm (2*D) u, Nat.pow_mul p u]
  have under : p^E ≤ M :=
    (Nat.pow_le_pow_right pp (show E ≤ k by omega)).trans (Nat.pow_log_le_self p mp.ne')
  have growth := exponent_growth p E M hp big expo
  have small : E < 3 := Nat.lt_of_not_ge fun he => under.not_gt (growth.2.2.1 he)
  have en : E ≠ 0 := by
    intro h
    simp [h] at expo
  by_cases one : E = 1
  · subst E
    have low : M ≤ p^2 := by
      apply (Nat.pow_le_pow_iff_left (by decide : 19 ≠ 0)).mp
      rw [← Nat.pow_mul]
      simp only [Nat.one_pow, Nat.one_mul] at expo
      exact expo.le
    rw [Nat.one_mul, Nat.add_sub_of_le hz, Nat.pow_one, Nat.pow_mul p 2]
    exact (Nat.pow_le_pow_left low D).trans
      (Nat.le_mul_of_pos_right _ (Nat.pow_pos mp))
  have two : E = 2 := by omega
  subst E
  have h3 := price_cube M p big (growth.1 rfl)
  have twice := Nat.mul_le_mul_right z (show 2 ≤ k by omega)
  have budget : (2*z+(D-z))*2 ≤ 3*D+(k*z-D)*2 := by omega
  apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
  calc
    _ = M^((2*z+(D-z))*2) := (Nat.pow_mul _ _ _).symm
    _ ≤ M^(3*D+(k*z-D)*2) := Nat.pow_le_pow_right mp budget
    _ = (M^3)^D * (M^(k*z-D))^2 := by rw [Nat.pow_add, Nat.pow_mul, Nat.pow_mul]
    _ ≤ (p^8)^D * (M^(k*z-D))^2 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h3 _)
    _ = _ := by
      rw [Nat.mul_pow, ← Nat.pow_mul p 8, ← Nat.pow_mul (p^2), ← Nat.pow_mul p 2,
        show 8 * D = 2 * (2 * D * 2) by omega]

end Erdos708.IntegralBound
