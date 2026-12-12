import EntropyMain
import ScalarChebyshev
import CapShiftGain

/-! Truncating a factorial combination to its large prime terms.
The coefficient of every prime power lies between zero and one. -/
namespace Erdos708.IntegralBound.CapShift
open Finset Real
open ArithmeticFunction (vonMangoldt vonMangoldt_apply_prime vonMangoldt_nonneg)

noncomputable def chiPrimes (N j : ℕ) : ℝ :=
  ∑ p ∈ (Ioc (N/301) N).filter Nat.Prime, (chi (N/p/j) : ℝ) * Real.log p

private theorem chi_cast (t : ℕ) :
    (chi t : ℝ) = (t:ℝ) + ↑(t/30) - ↑(t/2) - ↑(t/3) - ↑(t/5) := by
  have h : t/2 + t/3 + t/5 ≤ t + t/30 := by omega
  rw [chi, Nat.cast_sub h]
  push_cast
  ring

private theorem chi_unit (t : ℕ) : (chi t : ℝ) ≤ 1 := by
  have h : chi t ≤ 1 := by unfold chi; omega
  exact_mod_cast h

private theorem chi_div_comm (N p j : ℕ) : N/p/j = N/j/p := by
  rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, Nat.mul_comm p j]

private theorem entropy_expansion (n : ℕ) :
    entropyH n = ∑ d ∈ Ioc 0 n, (chi (n/d) : ℝ) * vonMangoldt d := by
  rw [entropyH, LF_widen (Nat.div_le_self n 30), LF_widen (Nat.div_le_self n 2),
    LF_widen (Nat.div_le_self n 3), LF_widen (Nat.div_le_self n 5), LF,
    ← sum_add_distrib, ← sum_sub_distrib, ← sum_sub_distrib, ← sum_sub_distrib]
  apply sum_congr rfl
  intro d _
  rw [chi_div_comm n 30 d, chi_div_comm n 2 d, chi_div_comm n 3 d,
    chi_div_comm n 5 d, chi_cast]
  ring

private theorem entropy_split (N j : ℕ) (small : N/301 ≤ N/j) :
    entropyH (N/j) =
      ((∑ p ∈ (Ioc 0 (N/301)).filter Nat.Prime,
        (chi (N/j/p) : ℝ) * log p) + chiPrimes N j) +
      ∑ d ∈ (Ioc 0 (N/j)).filter (fun d => ¬Nat.Prime d),
        (chi (N/j/d) : ℝ) * vonMangoldt d := by
  have large : chiPrimes N j =
      ∑ p ∈ (Ioc (N/301) (N/j)).filter Nat.Prime, (chi (N/j/p) : ℝ) * log p := by
    unfold chiPrimes
    simp only [chi_div_comm N _ j]
    symm
    apply sum_subset (filter_subset_filter _ (Ioc_subset_Ioc_right (Nat.div_le_self N j)))
    intro p hp hn
    have z : N/j < p := by
      obtain ⟨hp,pr⟩ := mem_filter.mp hp
      by_contra! hle
      exact hn (mem_filter.mpr ⟨mem_Ioc.mpr ⟨(mem_Ioc.mp hp).1,hle⟩,pr⟩)
    simp [Nat.div_eq_of_lt z, chi]
  rw [entropy_expansion, ← sum_filter_add_sum_filter_not _ Nat.Prime, large]
  congr 1
  rw [sum_filter _ (fun p => (chi (N/j/p) : ℝ) * log p),
      sum_filter _ (fun p => (chi (N/j/p) : ℝ) * log p),
      sum_Ioc_consecutive _ (Nat.zero_le _) small]
  rw [← sum_filter]
  apply sum_congr rfl
  intro d hd
  rw [vonMangoldt_apply_prime (mem_filter.mp hd).2]

private theorem chiPrimes_bounds {N j : ℕ} (hN : 100000 ≤ N) (hj : 0 < j) (h : j ≤ 42) :
    chiPrimes N j ≤ entropyH (N/j) ∧
    entropyH (N/j) - (1.4 * N / 301 + 2.6 * Real.sqrt ((N:ℝ)/j)) ≤ chiPrimes N j := by
  have small : N/301 ≤ N/j := Nat.div_le_div_left (by omega) hj
  have big : 1000 ≤ N/j := (Nat.le_div_iff_mul_le hj).mpr (by omega)
  let a := ∑ p ∈ (Ioc 0 (N/301)).filter Nat.Prime, (chi (N/j/p) : ℝ) * log p
  let b := ∑ d ∈ (Ioc 0 (N/j)).filter (fun d => ¬Nat.Prime d),
      (chi (N/j/d) : ℝ) * vonMangoldt d
  have pa : 0 ≤ a := by
    apply sum_nonneg
    intro p hp
    have pos : 1 ≤ (p:ℝ) := by exact_mod_cast (mem_filter.mp hp).2.one_le
    exact mul_nonneg (by positivity) (Real.log_nonneg pos)
  have pb : 0 ≤ b := sum_nonneg fun _ _ => mul_nonneg (by positivity) vonMangoldt_nonneg
  have ua : a ≤ 1.4 * N / 301 := calc
    a ≤ Chebyshev.theta (N/301:ℕ) := by
      rw [Chebyshev.theta, Nat.floor_natCast]
      apply sum_le_sum
      intro p hp
      have pos : 1 ≤ (p:ℝ) := by exact_mod_cast (mem_filter.mp hp).2.one_le
      exact mul_le_of_le_one_left (Real.log_nonneg pos) (chi_unit _)
    _ ≤ 1.4 * (↑(N/301) : ℝ) := theta_bound _ (by positivity)
    _ ≤ 1.4 * N / 301 := by
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast
        (Nat.cast_div_le (m := N) (n := 301) (α := ℝ))) (by norm_num)
  have ub : b ≤ 2.6 * Real.sqrt ((N:ℝ)/j) := calc
    b ≤ Chebyshev.psi (N/j:ℕ) - Chebyshev.theta (N/j:ℕ) := by
      rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast]
      apply sum_le_sum
      intro d _
      exact mul_le_of_le_one_left vonMangoldt_nonneg (chi_unit _)
    _ ≤ 2.6 * Real.sqrt (↑(N/j):ℝ) := prime_power_tail _ (by exact_mod_cast big)
    _ ≤ 2.6 * Real.sqrt ((N:ℝ)/j) := mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt Nat.cast_div_le) (by norm_num)
  rw [entropy_split N j small]
  change chiPrimes N j ≤ (a + chiPrimes N j) + b ∧
    a + chiPrimes N j + b - _ ≤ chiPrimes N j
  constructor <;> linarith

theorem chiPrimes_le {N j : ℕ} (hN : 100000 ≤ N) (hj : 0 < j) (h : j ≤ 42) :
    chiPrimes N j ≤ entropyH (N/j) :=
  (chiPrimes_bounds hN hj h).1

theorem chiPrimes_ge {N j : ℕ} (hN : 100000 ≤ N) (hj : 0 < j) (h : j ≤ 42) :
    entropyH (N/j) - (1.4 * N / 301 + 2.6 * Real.sqrt ((N:ℝ)/j)) ≤ chiPrimes N j :=
  (chiPrimes_bounds hN hj h).2

#print axioms chiPrimes_le
#print axioms chiPrimes_ge
end Erdos708.IntegralBound.CapShift
