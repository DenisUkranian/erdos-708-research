import LowerIndependent
import PrizeStatement
import Mathlib.Topology.MetricSpace.Pseudo.Defs

namespace Erdos708.Article

open Filter

/-- The least uniform budget. The set of sufficient budgets is nonempty for
all sufficiently large `n`, which is all that the limit uses. -/
noncomputable def g (n : ℕ) : ℕ := sInf {k : ℕ | PrizeStatement.SizeSuffices n k}

/-- Assemble the independent classical lower formalization with Begcdn's upper theorem. -/
theorem asymptotic_bounds : ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
    (2-ε)*(n:ℝ) ≤ (g n:ℝ) ∧ (g n:ℝ) ≤ (2+ε)*(n:ℝ) := by
  intro ε hε
  filter_upwards [PrizeStatement.main ε hε, LowerIndependent.lower_asymptotic ε hε]
    with n upper lower
  obtain ⟨k, hk, covers⟩ := upper
  have hg : PrizeStatement.SizeSuffices n (g n) :=
    Nat.sInf_mem (s := {j : ℕ | PrizeStatement.SizeSuffices n j}) ⟨k,covers⟩
  have gk : g n ≤ k := Nat.sInf_le (s := {j : ℕ | PrizeStatement.SizeSuffices n j}) covers
  obtain ⟨A,hA,lo,s,hs,forces⟩ := lower
  obtain ⟨B,hBi,hB,dvd⟩ := hg A hA lo s hs
  have gkReal : (g n:ℝ) ≤ k := by exact_mod_cast gk
  exact ⟨(forces B hBi dvd).trans (by exact_mod_cast hB), gkReal.trans hk⟩

theorem tendsto_ratio : Tendsto (fun n : ℕ => (g n:ℝ) / n) atTop (nhds 2) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [asymptotic_bounds (ε/2) (by positivity : 0 < ε/2),
    eventually_ge_atTop 1] with n bounds hn
  have np : (0:ℝ) < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have lo := (le_div_iff₀ np).mpr bounds.1
  have hi := (div_le_iff₀ np).mpr bounds.2
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

#print axioms asymptotic_bounds
#print axioms tendsto_ratio

end Erdos708.Article
