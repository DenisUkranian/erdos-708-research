import PrimeLedger

namespace Erdos708.IntegralBound

/-- Compare exponents by raising to integer powers. The small cofactor
condition loses at most a/100 in the exponent of M. -/
private theorem small_cofactor_power {M p z D k : Nat}
    (big : 2401 ≤ M) (hp : 2 ≤ p) (pos : 0 < D) (hk : 2 ≤ k)
    (high : p^(2*D) < M^z) (c a b : Nat) (sum : a+b = 100)
    (coef : c^100 < 2401^a) (small : M / p^k < c) :
    b * (2*D) < 100 * (k*z) := by
  have pk : 0 < p^k := Nat.pow_pos (by omega)
  have fit := (Nat.div_lt_iff_lt_mul pk).mp small
  have loss : M^b < (p^k)^100 := by
    apply Nat.lt_of_mul_lt_mul_left (a := M^a)
    calc
      M^a * M^b = M^100 := by rw [← Nat.pow_add, sum]
      _ < (c * p^k)^100 := Nat.pow_lt_pow_left fit (by decide)
      _ = c^100 * (p^k)^100 := Nat.mul_pow _ _ _
      _ ≤ M^a * (p^k)^100 := Nat.mul_le_mul_right _
        (coef.le.trans (Nat.pow_le_pow_left big a))
  apply (Nat.pow_lt_pow_iff_right (show 1 < M by omega)).mp
  calc
    M^(b * (2*D)) = (M^b)^(2*D) := Nat.pow_mul _ _ _
    _ < ((p^k)^100)^(2*D) := Nat.pow_lt_pow_left loss (by omega)
    _ = (p^(2*D))^(100*k) := by
      rw [← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul]
      rw [Nat.mul_comm (2*D), Nat.mul_comm 100 k, Nat.mul_assoc k]
    _ < (M^z)^(100*k) := Nat.pow_lt_pow_left high (by omega)
    _ = M^(100 * (k*z)) := by
      rw [← Nat.pow_mul, Nat.mul_comm z, Nat.mul_assoc]

/-- For a high price, the maximal pure power yields a large capped
contribution. Very small cofactor ranges give sharper bounds. -/
theorem high_power (M p z D : Nat) (big : 2401 ≤ M) (hp : 2 ≤ p) (pos : 0 < D)
    (hz : z ≤ D) (high : p^(2*D) < M^z) :
    let k := Nat.log p M
    let K := min (k*z) (2*D)
    let X := M / p^k
    2 ≤ k ∧ 1 ≤ X ∧ 2*D < K+z ∧ 4*D < 3*K ∧
      (X < 2 → 91*D < 50*K) ∧ (2 ≤ X → X < 4 → 82*D < 50*K) := by
  intro k K X
  have upper : M < p^(k+1) := Nat.lt_pow_succ_log_self hp M
  have exp : 2*D < k*z + z := by
    have h := high.trans_le (Nat.pow_le_pow_left upper.le z)
    rw [← Nat.pow_mul, Nat.succ_mul k z] at h
    exact (Nat.pow_lt_pow_iff_right hp).mp h
  have hk : 2 ≤ k := by
    by_contra! h
    have := Nat.mul_le_mul_right z (show k ≤ 1 by omega)
    omega
  have lo := Nat.mul_le_mul_right z hk
  have nonempty : 1 ≤ X := by
    apply (Nat.le_div_iff_mul_le (Nat.pow_pos (show 0 < p by omega))).mpr
    rw [Nat.one_mul]
    exact Nat.pow_log_le_self p (by omega)
  have zp : 0 < z := by
    by_contra! h
    rw [show z = 0 by omega, Nat.mul_zero] at exp
    omega
  unfold K
  refine ⟨hk, nonempty, by omega, by omega, ?_, ?_⟩
  · intro h
    have := small_cofactor_power big hp pos hk high 2 9 91 (by decide) (by decide) h
    omega
  · intro _ h
    have := small_cofactor_power big hp pos hk high 4 18 82 (by decide) (by decide) h
    omega

#print axioms high_power
end Erdos708.IntegralBound
