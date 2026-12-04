import FullLimit
import PrizeStatement

namespace Erdos708.Article

open Filter

/-- Assemble the independent classical lower formalization with Begcdn's upper theorem. -/
theorem asymptotic_bounds : ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
    (2-ε)*(n:ℝ) ≤ (g n:ℝ) ∧ (g n:ℝ) ≤ (2+ε)*(n:ℝ) :=
  asymptotic_bounds_of_upper PrizeStatement.main

theorem tendsto_ratio : Tendsto (fun n : ℕ => (g n:ℝ) / n) atTop (nhds 2) :=
  tendsto_ratio_of_upper PrizeStatement.main

#print axioms asymptotic_bounds
#print axioms tendsto_ratio

end Erdos708.Article
