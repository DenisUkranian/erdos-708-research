import Std
import Lean

/-!
Finite estimates for the arbitrary-light-price perturbation of a
three-quarters price certificate. These statements involve no number
theory, limits, sieve error estimates or arithmetic assumptions.
-/
namespace Erdos708.MixedCredit

def positivePart (x : Rat) : Rat := max x 0

theorem source_extra (x y threshold : Rat) (hy : 0 ≤ y) :
    positivePart (x + y - threshold) ≤ positivePart (x-threshold) + y := by
  unfold positivePart
  grind

theorem target_extra (x y threshold : Rat) (hy : 0 ≤ y) :
    positivePart (x-threshold) ≤ positivePart (x+y-threshold) := by
  unfold positivePart
  grind

theorem local_positive_credit (V H extra credit : Rat)
    (hmargin : V-H ≤ -credit)
    (hbudget : extra ≤ credit) :
    V+extra-H ≤ 0 := by grind

theorem middle_core_budget (d m ε : Rat)
    (hd : (3:Rat)/8 ≤ d) (hε : 0 ≤ ε)
    (hm : m ≤ 3*ε^2/400) :
    m ≤ d*(ε^2/50) := by
  have hs : 0 ≤ ε*ε := Rat.mul_nonneg hε hε
  have hh := Rat.mul_nonneg (show 0 ≤ d-(3:Rat)/8 by grind) hs
  grind

theorem positive_core_moments (K n e : Rat)
    (hn : n = K) (hsecond : e ≤ K + K*K)
    (hK : 1 ≤ K) :
    (1+K)^2 ≤ 2*(2*(1+K)*n-e) := by
  subst n
  have hh := Rat.mul_nonneg (show 0 ≤ K-1 by grind) (show 0 ≤ 1+K by grind)
  grind

/-- Lower quadratic for the indicator of a nonempty set. -/
theorem indicator_lower (h n : Rat) :
    2*h*n-h*h*n*n ≤ (if n = 0 then 0 else 1) := by
  by_cases hz : n=0
  · simp [hz]; cbv
  · simp only [if_neg hz]
    by_cases hp : 0 ≤ 1-h*n
    · have hh := Rat.mul_nonneg hp hp
      grind
    · have hm : 0 ≤ h*n-1 := by grind
      have hh := Rat.mul_nonneg hm hm
      grind

theorem early_credit (ε : Rat) (h0 : 0 ≤ ε) (h1 : ε ≤ 27/100) :
    ε^2/50 ≤ (8/9-ε/4)*(ε^2)/32 := by
  have hC : (8:Rat)/9 - ε/4 ≥ (16:Rat)/25 := by grind
  have hs : 0 ≤ ε*ε := Rat.mul_nonneg h0 h0
  have hh := Rat.mul_nonneg (show 0 ≤ (8:Rat)/9-ε/4-16/25 by grind) hs
  grind

theorem sparse_triple_credit (ε α m : Rat)
    (he : 0 ≤ ε) (he1 : ε ≤ 27/100)
    (hα : α ≤ ε/4) (hm : 1+ε ≤ m) :
    2*α - (m-1) ≤ -(ε^2/50) := by
  have hh := Rat.mul_nonneg (show 0 ≤ (27:Rat)/100-ε by grind) he
  grind

/-- Reserve from any positive mass of heavy prices at cost at most one third. -/
theorem early_heavy_credit (η z : Rat) (hη : 0 ≤ η)
    (hz : (59:Rat)/100 * η ≤ z) (hzu : z ≤ (59:Rat)/100) :
    η^2/50 ≤ (8/9-z)*z^2/2 := by
  have hzn : 0 ≤ z := by grind
  have hs := Rat.mul_nonneg hzn hzn
  have hdiff : 0 ≤ z-(59:Rat)/100*η := by grind
  have hsum : 0 ≤ z+(59:Rat)/100*η := by grind
  have hquad := Rat.mul_nonneg hdiff hsum
  have hconst : 0 ≤ (8:Rat)/9-z-1/4 := by grind
  have hprod := Rat.mul_nonneg hconst hs
  have hηsq := Rat.mul_nonneg hη hη
  grind

theorem mixed_cubic_budget (d m η : Rat) (hη : 0 ≤ η)
    (hd : 3*η/8 ≤ d) (hm : m ≤ 3*η^3/400) :
    m ≤ d*(η^2/50) := by
  have hs := Rat.mul_nonneg hη hη
  have hh := Rat.mul_nonneg (show 0 ≤ d-3*η/8 by grind) hs
  grind

/-- Combining the two actual hinges on a target row consumes one payment. -/
theorem target_superadditive (h l d : Rat)
    (hh : 0 ≤ h) (hl : 0 ≤ l) (hd : 0 ≤ d) :
    positivePart (h-d) + positivePart (l-d) ≤ positivePart (h+l-d) := by
  unfold positivePart
  grind

/-- The price of compatible pairs pays the extra canonical hinge. -/
theorem source_cross_cost (h l t cost : Rat)
    (hh : 0 ≤ h) (hl : 0 ≤ l)
    (hc : min h l ≤ cost) :
    positivePart (h+l-t) ≤ positivePart (h-t) + positivePart (l-t) + cost := by
  unfold positivePart
  grind

/-- Every canonical light label is paired to at least one present heavy
label when the heavy count is nonzero. The rational argument is the price,
while the count has been cast to rationals. -/
theorem canonical_pair_upper (h l count : Rat)
    (hl : 0 ≤ l) (hcount : 0 ≤ count)
    (hactive : h=0 ∨ 1 ≤ count) :
    min h l ≤ count*l := by
  cases hactive with
  | inl hzero =>
    have hp := Rat.mul_nonneg hcount hl
    grind
  | inr hlarge =>
    have hp := Rat.mul_nonneg (show 0 ≤ count-1 by grind) hl
    grind

#print axioms target_superadditive
#print axioms source_cross_cost
#print axioms canonical_pair_upper
#print axioms early_heavy_credit
#print axioms mixed_cubic_budget
#print axioms source_extra
#print axioms target_extra
#print axioms local_positive_credit
#print axioms middle_core_budget
#print axioms positive_core_moments
#print axioms indicator_lower
#print axioms early_credit
#print axioms sparse_triple_credit
end Erdos708.MixedCredit
