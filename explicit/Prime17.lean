import Finite17
import Mathlib.NumberTheory.PrimeCounting

/-! # The prime-count interpretation of the finite certificates

The prime bound used for the tail of the envelope follows by iterating the
totient estimate at modulus 210. No asymptotic result is used.
-/

namespace Finite17

theorem isPrime_iff_prime (n : ℕ) : isPrime n = true ↔ Nat.Prime n :=
  (isPrime_iff n).trans Nat.prime_def.symm

theorem primeCount_eq (n : ℕ) : primeCount n = Nat.primeCounting n := by
  induction n with
  | zero => simp [primeCount]
  | succ n ih =>
    rw [primeCount, ih]
    unfold Nat.primeCounting Nat.primeCounting'
    rw [Nat.count_succ Nat.Prime (n+1)]
    by_cases h : Nat.Prime (n+1)
    · rw [if_pos h, (isPrime_iff_prime _).mpr h]
      rfl
    · have hf : isPrime (n+1) = false := by
        simpa only [Bool.not_eq_true] using (mt (isPrime_iff_prime (n+1)).mp h)
      rw [if_neg h, hf]
      rfl

private theorem phi210 : Nat.totient 210 = 48 := by decide +kernel

theorem prime_quarter (j : ℕ) (h : 120 ≤ j) : 4 * Nat.primeCounting j ≤ j := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    by_cases hj : j < 1000
    · rw [← primeCount_eq]
      exact prime_quarter_finite j h hj
    let m := j - 209
    have hm : 210 ≤ m := by unfold m; omega
    have he : m + 209 = j := by unfold m; omega
    have h₁ := ih m (by omega) (by omega)
    have h₂ := Nat.primeCounting_add_le (a := 210) (k := m) (by decide) hm 209
    rw [he, phi210] at h₂
    omega

theorem envelope_le {i j : ℕ} (hi : i ≤ 120) (hij : i ≤ j) :
    envelope i + 2 * Nat.primeCounting j ≤ j + 1 := by
  rw [← primeCount_eq]
  apply envelope_lower _ hi hij
  intro k hk
  rw [primeCount_eq]
  exact prime_quarter k (by omega)

theorem envelope_eq (i : ℕ) (hi : i ≤ 120) :
    ∃ j, i ≤ j ∧ j ≤ 120 ∧ envelope i + 2 * Nat.primeCounting j = j + 1 := by
  obtain ⟨j,hj,hm,he⟩ := envelope_attained i hi
  rw [primeCount_eq] at he
  exact ⟨j,hj,hm,he⟩

theorem finite_cases_prime {δ : ℕ} (h1 : 1 ≤ δ) (h5 : δ ≤ 5) (b : Bool)
    {x y z a : ℕ} (hx : x < 120) (hy : y ≤ x) (hz : z ≤ y)
    (hc : cost400 (row δ b) x y z ≤ (row δ b).E)
    (ha : lastInequality (row δ b) x y z a)
    (hl : 289*δ*δ+1 - Nat.primeCounting (2*(289*δ*δ+1)) + (row δ b).excluded ≤ a) :
    False := by
  rw [← primeCount_eq] at hl
  exact finite_cases h1 h5 b hx hy hz hc ha hl


/-! The sharper bounds for the large-deficit endgame. -/

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prime_prefix :
    (List.range 4619).all (fun j =>
      (j.blt 87 || (4*primeCount j).ble (j+7)) &&
      (j.blt 117 || (2*primeCount j + 57).ble j) &&
      (j.blt 120 || (100*primeCount j).ble (21*j+481)) &&
      (j.blt 296 || (100*primeCount j).ble (21*j))) = true := by
  decide +kernel

private theorem prime_prefix_spec {j : ℕ} (hj : j < 4619) :
    (j < 87 ∨ 4*Nat.primeCounting j ≤ j+7) ∧
    (j < 117 ∨ 2*Nat.primeCounting j + 57 ≤ j) ∧
    (j < 120 ∨ 100*Nat.primeCounting j ≤ 21*j+481) ∧
    (j < 296 ∨ 100*Nat.primeCounting j ≤ 21*j) := by
  have h := List.all_eq_true.mp prime_prefix j (List.mem_range.mpr hj)
  simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.blt_eq, Nat.ble_eq, primeCount_eq] at h
  exact ⟨h.1.1.1,h.1.1.2,h.1.2,h.2⟩

theorem prime_87 {j : ℕ} (h : 87 ≤ j) : 4 * Nat.primeCounting j ≤ j + 7 := by
  by_cases hj : j < 120
  · exact (prime_prefix_spec (j := j) (by omega)).1.resolve_left (by omega)
  have := prime_quarter j (by omega)
  omega

theorem prime_117 {j : ℕ} (h : 117 ≤ j) : 2 * Nat.primeCounting j + 57 ≤ j := by
  by_cases hj : j < 120
  · exact (prime_prefix_spec (j := j) (by omega)).2.1.resolve_left (by omega)
  have := prime_quarter j (by omega)
  omega

private theorem phi2310 : Nat.totient 2310 = 480 := by
  change Nat.totient (210*11) = 480
  rw [Nat.totient_mul (by decide), phi210, Nat.totient_prime (by decide)]

/-- In any 2309 consecutive positions above 2310, at most φ(2310)=480 are prime. -/
theorem prime_21 {j : ℕ} (h : 296 ≤ j) : 100 * Nat.primeCounting j ≤ 21*j := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    by_cases hj : j < 4619
    · exact (prime_prefix_spec hj).2.2.2.resolve_left (by omega)
    let m := j - 2309
    have hm : 2310 ≤ m := by unfold m; omega
    have he : m + 2309 = j := by unfold m; omega
    have h₁ := ih m (by omega) (by omega)
    have h₂ := Nat.primeCounting_add_le (a := 2310) (k := m) (by decide) hm 2309
    rw [he, phi2310] at h₂
    omega

theorem prime_21_shift {j : ℕ} (h : 120 ≤ j) :
    100 * Nat.primeCounting j ≤ 21*j + 481 := by
  by_cases hj : j < 296
  · exact (prime_prefix_spec (j := j) (by omega)).2.2.1.resolve_left (by omega)
  have := prime_21 (j := j) (by omega)
  omega

/-- At most one of 2n+1 and 2n+2 is prime when n is positive. -/
theorem residual_mono {m n : ℕ} (hm : 1 ≤ m) (hn : m ≤ n) :
    m - Nat.primeCounting (2*m) ≤ n - Nat.primeCounting (2*n) := by
  induction n, hn using Nat.le_induction with
  | base => exact le_rfl
  | succ n hmn ih =>
    have hc := Nat.not_prime_mul (a := 2) (b := n+1) (by decide) (by omega)
    have he : 2*(n+1) = 2*n+1+1 := by omega
    rw [he] at hc ⊢
    unfold Nat.primeCounting Nat.primeCounting' at ih ⊢
    rw [Nat.count_succ Nat.Prime (2*n+1+1), if_neg hc, Nat.count_succ Nat.Prime (2*n+1)]
    split <;> omega

theorem finite_cases_of_size {δ n : ℕ} (h1 : 1 ≤ δ) (h5 : δ ≤ 5) (b : Bool)
    (hn : 289*δ*δ < n) {x y z a : ℕ} (hx : x < 120) (hy : y ≤ x) (hz : z ≤ y)
    (hc : cost400 (row δ b) x y z ≤ (row δ b).E)
    (ha : lastInequality (row δ b) x y z a)
    (hl : n - Nat.primeCounting (2*n) + (row δ b).excluded ≤ a) :
    False := by
  apply finite_cases_prime h1 h5 b hx hy hz hc ha
  have h := residual_mono (m := 289*δ*δ+1) (n := n) (by omega) hn
  omega
end Finite17
