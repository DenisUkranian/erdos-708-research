import CoverBudget
import LowerIndependent
import Mathlib.Order.Lattice.Nat
import Mathlib.Topology.MetricSpace.Pseudo.Defs

namespace Erdos708.Article

open Filter CoverBudget

/-- The least uniform budget. The set of sufficient budgets is nonempty for
all sufficiently large `n` when the upper asymptotic holds. -/
noncomputable def g (n : ℕ) : ℕ := sInf {k : ℕ | PositiveSuffices n k}

/-- The upper bound needed for the limit, stated in the project's notation. -/
def UpperAsymptotic : Prop := ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
  ∃ k : ℕ, (k : ℝ) ≤ (2+ε)*(n:ℝ) ∧ PositiveSuffices n k

/-- Combine the classical lower construction with a uniform upper bound. -/
theorem asymptotic_bounds_of_upper (upper : UpperAsymptotic) :
    ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      (2-ε)*(n:ℝ) ≤ (g n:ℝ) ∧ (g n:ℝ) ≤ (2+ε)*(n:ℝ) := by
  intro ε hε
  filter_upwards [upper ε hε, LowerIndependent.lower_asymptotic ε hε] with n hn lower
  obtain ⟨k, hk, covers⟩ := hn
  have hg : PositiveSuffices n (g n) :=
    Nat.sInf_mem (s := {j : ℕ | PositiveSuffices n j}) ⟨k,covers⟩
  have gk : g n ≤ k := Nat.sInf_le (s := {j : ℕ | PositiveSuffices n j}) covers
  obtain ⟨A,hA,lo,s,hs,forces⟩ := lower
  obtain ⟨B,hBi,hB,dvd⟩ := hg A hA lo s hs
  have gkReal : (g n:ℝ) ≤ k := by exact_mod_cast gk
  exact ⟨(forces B hBi dvd).trans (by exact_mod_cast hB), gkReal.trans hk⟩

theorem tendsto_ratio_of_upper (upper : UpperAsymptotic) :
    Tendsto (fun n : ℕ => (g n:ℝ) / n) atTop (nhds 2) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [asymptotic_bounds_of_upper upper (ε/2) (by positivity : 0 < ε/2),
    eventually_ge_atTop 1] with n bounds hn
  have np : (0:ℝ) < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have lo := (le_div_iff₀ np).mpr bounds.1
  have hi := (div_le_iff₀ np).mpr bounds.2
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

#print axioms asymptotic_bounds_of_upper
#print axioms tendsto_ratio_of_upper

end Erdos708.Article
