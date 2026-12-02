import Std

namespace Erdos708.BelowHalfSix

theorem reciprocal_multiplier_upper (n : Nat) :
    (n : Int)*((n : Int)-1)*(5-(n : Int)) ≤ 12 := by
  by_cases h : n ≤ 5
  · have hn : n=0 ∨ n=1 ∨ n=2 ∨ n=3 ∨ n=4 ∨ n=5 := by omega
    rcases hn with h0|h1|h2|h3|h4|h5 <;> subst n <;> decide
  · have h1 : 0 ≤ (n : Int)*((n : Int)-1) := by
      apply Int.mul_nonneg <;> omega
    have h2 : 5-(n : Int) ≤ 0 := by omega
    exact Int.le_trans (Int.mul_nonpos_of_nonneg_of_nonpos h1 h2) (by decide)

theorem reciprocal_multiplier_lower (n : Nat) (hn : 2 ≤ n) (hn4 : n ≤ 4) :
    6 ≤ (n : Int)*((n : Int)-1)*(5-(n : Int)) := by
  have h : n=2 ∨ n=3 ∨ n=4 := by omega
  rcases h with h2|h3|h4 <;> subst n <;> decide

theorem triple_pays_feasible_rank_five (p q r s t : Rat)
    (hs : s ≤ 1/2) (ht : t ≤ 1/2) :
    p+q+r+s+t-2 ≤ max 0 (p+q+r-1) := by grind

theorem two_predecessors_are_cheap (a b c e f : Rat)
    (ha : 0 ≤ a) (hbc : b ≤ c) (hce : c ≤ e) (hef : e ≤ f)
    (hB : a+b+c+e+f ≤ 1) :
    3*b+c ≤ 1 ∧ 3*b+e ≤ 1 ∧ 3*b+f ≤ 1 := by grind

#print axioms reciprocal_multiplier_upper
#print axioms reciprocal_multiplier_lower
#print axioms triple_pays_feasible_rank_five
#print axioms two_predecessors_are_cheap
end Erdos708.BelowHalfSix
