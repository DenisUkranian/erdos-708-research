import Lean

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
