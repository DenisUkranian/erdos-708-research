import Mathlib.Data.Nat.Basic

namespace Erdos708.ExactFiniteCutoff

/-- Above the square cutoff, two disjoint pairs of terminal groups would
force a product larger than the original row. -/
theorem four_groups_impossible {M q a b c d : ℕ} (hq : 0 < q)
    (large : q * q ≤ M) (pair₁ : M / q < a * b) (pair₂ : M / q < c * d)
    (subproduct : (a * b) * (c * d) ≤ M) : False := by
  have hq' : q ≤ M / q := (Nat.le_div_iff_mul_le hq).2 large
  exact (not_lt_of_ge subproduct) <| calc
    M < (M / q + 1) * q := (Nat.div_lt_iff_lt_mul hq).1 (Nat.lt_succ_self _)
    _ ≤ (M / q + 1) * (M / q + 1) := Nat.mul_le_mul_left _ (by omega)
    _ ≤ (a * b) * (c * d) := Nat.mul_le_mul (by omega) (by omega)

/-- A group fitting the final-slot threshold fits each of the three slots. -/
theorem fits_all_slots {B M d u : ℕ} (hu : u ≤ 2) (hd : d ≤ M / (B + 3)) :
    d ≤ M / (B + u + 1) :=
  Nat.le_trans hd (Nat.div_le_div_left (by omega) (by omega))

#print axioms four_groups_impossible
#print axioms fits_all_slots

end Erdos708.ExactFiniteCutoff
