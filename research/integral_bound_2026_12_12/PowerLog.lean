import RootRange

/-! An explicit dyadic estimate for a fourth root times a logarithm. -/
namespace Erdos708.IntegralBound
open Finset Filter

private theorem dyadic_fourth_power (j : ℕ) (hj : 128 ≤ j) :
    4*(80*(j+1))^4 ≤ 2^j := by
  induction j, hj using Nat.le_induction with
  | base => decide
  | succ j hj ih =>
    have factor : (80*(j+1+1))^4 ≤ 2*(80*(j+1))^4 := by
      have h := Nat.pow_le_pow_left (show 8*(80*(j+1+1)) ≤ 9*(80*(j+1)) by omega) 4
      rw [mul_pow,mul_pow 9] at h
      omega
    rw [pow_succ 2 j]
    omega

theorem power_log_small (n M : ℕ) (hn : 2^128 ≤ n) (hM : M < (2*n)^5) :
    16 * (2*n).sqrt.sqrt * (Nat.log 2 M) ≤ n.sqrt := by
  let j := Nat.log 2 (2*n)
  have pos : 2*n ≠ 0 := by omega
  have hj : 128 ≤ j := (Nat.le_log_iff_pow_le (by decide : 1 < 2) pos).mpr (by omega)
  have hm : Nat.log 2 M ≤ 5*(j+1) := by
    by_cases z : M = 0
    · simp [z]
    apply le_of_lt
    rw [Nat.log_lt_iff_lt_pow (by decide : 1 < 2) z,Nat.mul_comm 5,pow_mul]
    exact hM.trans_le (Nat.pow_le_pow_left
      (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (2*n)).le 5)
  have small : 2*(16*Nat.log 2 M)^4 ≤ n := by
    have low := Nat.pow_le_pow_left (show 16*Nat.log 2 M ≤ 80*(j+1) by omega) 4
    have hi := (dyadic_fourth_power j hj).trans (Nat.pow_log_le_self 2 pos)
    omega
  have root : (2*n).sqrt.sqrt^4 ≤ 2*n := by
    rw [show (4 : ℕ) = 2*2 by decide,pow_mul]
    exact (Nat.pow_le_pow_left (show (2*n).sqrt.sqrt^2 ≤ (2*n).sqrt from
      by rw [pow_two]; exact Nat.sqrt_le _) 2).trans (by rw [pow_two]; exact Nat.sqrt_le _)
  rw [Nat.le_sqrt,← pow_two]
  apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
  calc
    _ = (16 * Nat.log 2 M)^4 * (2*n).sqrt.sqrt^4 := by ring
    _ ≤ (16 * Nat.log 2 M)^4 * (2*n) := Nat.mul_le_mul_left _ root
    _ = 2*(16 * Nat.log 2 M)^4 * n := by ring
    _ ≤ n^2 := by rw [pow_two]; exact Nat.mul_le_mul_right n small

#print axioms power_log_small
end Erdos708.IntegralBound
