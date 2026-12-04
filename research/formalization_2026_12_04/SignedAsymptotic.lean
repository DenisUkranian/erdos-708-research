import PrizeStatement
import SignedAndFinite

open Filter

namespace Erdos708.SignedAndFinite

/-- Signed form of the established asymptotic upper bound. -/
theorem asymptotic_signed : ∀ ε > (0:ℝ), ∀ᶠ n : ℕ in atTop,
    ∃ k : ℕ, (k:ℝ) ≤ (2+ε)*n ∧ SignedSuffices n k := by
  intro ε he
  filter_upwards [PrizeStatement.main (ε/2) (by positivity), eventually_ge_atTop 1]
    with n hn hn'
  obtain ⟨k,hk,cover⟩ := hn
  refine ⟨max k 1, ?_, positive_to_signed (by omega) ?_⟩
  · have hn1 : 1 ≤ (n:ℝ) := by exact_mod_cast hn'
    have mul := mul_le_mul_of_nonneg_right (show 2+ε/2 ≤ 2+ε by linarith)
      (show (0:ℝ) ≤ n by positivity)
    push_cast
    exact max_le (hk.trans mul) (by nlinarith)
  · intro A hc hl m hm
    obtain ⟨B,hB,hsize,hd⟩ := cover A hc hl m hm
    exact ⟨B,hB,hsize.trans (le_max_left _ _),hd⟩

#print axioms asymptotic_signed

end Erdos708.SignedAndFinite
