import Lean

namespace Erdos708.PartialRankStrips

def pos (a : Rat) : Rat := max a 0

/-- The two hinge increments partition the adjoined price. -/
theorem sampled_minimum (load price : Rat) (hp : 0 ≤ price) :
    min price (pos (1-load)) =
      price - (pos (load+price-1)-pos (load-1)) := by
  unfold pos
  grind

theorem sampled_loss (k l mean value advance : Rat) :
    (k*mean-k*advance)-(1-l*mean+value) =
      (k+l)*mean-1-value-k*advance := by grind

/-- The Jensen and discretely convex bounds suffice with one additional rank. -/
theorem optimal_payment (k l mean value advance inv : Rat)
    (hk : 1 ≤ k) (hl : 0 < l+1) (hinv : 0 ≤ inv)
    (hunit : (l+1)*inv = 1) (hcap : k+l ≤ 2*(l+1))
    (hjensen : (l+1)*mean-1 ≤ value+advance)
    (hconvex : value+advance ≤ (l+1)*advance) :
    (k+l)*mean-2 ≤ value+k*advance := by
  have hadv : mean-inv ≤ advance := by
    by_cases h : mean-inv ≤ advance
    · exact h
    · have hdiff : 0 < mean-inv-advance := by grind
      have hprod := Rat.mul_pos hl hdiff
      grind
  have hbound := Rat.mul_nonneg (show 0 ≤ k-1 by grind)
    (show 0 ≤ advance-(mean-inv) by grind)
  have hcapInv := Rat.mul_nonneg (show 0 ≤ 2*(l+1)-(k+l) by grind) hinv
  grind

#print axioms sampled_minimum
#print axioms sampled_loss
#print axioms optimal_payment

end Erdos708.PartialRankStrips
