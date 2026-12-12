import RootDensity
import RootResidual

namespace Erdos708.IntegralBound.Root
open Finset Filter
noncomputable section

/-- No density hypothesis remains. The constants apply to all shifts. -/
theorem uniform_width :
    ∃ H : ℕ, ∀ (P : Finset ℕ) (z : ℕ → ℝ) (M s p j : ℕ),
      (∀ q ∈ P, Nat.Prime q) → (∀ q ∈ P, 0 ≤ z q ∧ z q ≤ 1) →
      p ∈ P → 1001/1000 < z p * j →
      ((M/p^j:ℕ):ℝ) ≤ H + 30000 * cost P z M s + 7200000 * extraLoss P z M := by
  obtain ⟨t0,h⟩ := eventually_atTop.mp (smooth_size.and (eventually_ge_atTop 3))
  refine ⟨9*(t0*t0),?_⟩
  intro P z M s p j pr unit m high
  let N := M/p^j
  let t := (N/9).sqrt
  have c : 0 ≤ cost P z M s := sum_nonneg fun _ _ => le_min zero_le_one (le_max_right _ _)
  have e := extra_nonneg P z M
  have pos : (0:ℝ) ≤ ↑(9*(t0*t0):ℕ) := by positivity
  by_cases small : N ≤ 9*(t0*t0)
  · exact (Nat.cast_le.mpr small).trans (by linarith)
  have lt : t0 ≤ t := Nat.le_sqrt.mpr ((Nat.le_div_iff_mul_le (by decide : 0 < 9)).mpr
    (by rw [mul_comm];omega))
  obtain ⟨sz,ht⟩ := h t lt
  have fit : 9*(t*t) ≤ N := by
    rw [mul_comm]
    exact (Nat.le_div_iff_mul_le (by decide : 0 < 9)).mp (Nat.sqrt_le _)
  rcases le_total (1/10000) (freq ((P.erase p).filter (· ≤ t)) z) with b|b
  · have a := freq_cost P z M s p j t pr unit m high (by change _ ≤ N;omega) b
    linarith
  have q := quiet_scaled P z M p j m (pr p m) unit (1/1000) (by norm_num)
    (by norm_num) (by linarith)
  have l := freq_quiet P z M p j t pr unit ht fit sz b
  have bound : N ≤ 36*(t*t) := by
    have ub : N/9 < (t+1)*(t+1) := Nat.lt_succ_sqrt _
    have a := Nat.mul_self_le_mul_self (show t+1 ≤ 2*t by omega)
    have b : (2*t)*(2*t) = 4*(t*t) := by ring
    omega
  have realBound : (N:ℝ) ≤ 36*((t:ℝ)*t) := by exact_mod_cast bound
  change (N:ℝ) ≤ _
  linarith

def errorSize (n M T : ℕ) := (deficit n:ℝ) + 2 + 3 * ((fringe T M).card:ℝ)

variable {C n M s T : ℕ} {A : Finset ℕ} {b : ℕ → ℕ} {z : ℕ → ℝ} {D : ℤ} {u : ℕ → ℕ}

theorem Data.remainders (a : Data n A M s T b z D u) (r : Record C n A M s)
    (hc : 600 ≤ C) (hm : 2401 ≤ M) :
    cost T.primeFactors z M s ≤ 6 * errorSize n M T ∧
    gap T.primeFactors z M s ≤ 3 * errorSize n M T ∧
    remainder T.primeFactors z M ≤ errorSize n M T ∧
    extraLoss T.primeFactors z M ≤ errorSize n M T := by
  have v := a.residual_bound r hc hm
  have h := a.balance r hm
  have cp := comparison _ z M s hm (fun _ m => (Nat.mem_primeFactors.mp m).1)
    (a.demand.bound r.bound) (fun p m => (a.prices.unit p m).2) a.prices.scaled
  have c : 0 ≤ cost T.primeFactors z M s := sum_nonneg fun _ _ => le_min zero_le_one (le_max_right _ _)
  have rem0 : 0 ≤ remainder T.primeFactors z M := sum_nonneg fun _ _ => le_max_right _ _
  have e := extra_nonneg T.primeFactors z M
  unfold allowance at h
  unfold errorSize
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

end
end Erdos708.IntegralBound.Root
