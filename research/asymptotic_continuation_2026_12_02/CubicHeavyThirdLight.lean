import Lean

namespace Erdos708.CubicHeavyThirdLight

def pp (a : Rat) : Rat := max a 0

theorem pair_multiplier (n : Nat) :
    (n : Int) * ((n : Int) - 1) * (6 - (n : Int)) ≤ 24 := by
  by_cases h : n ≤ 6
  · have hn : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 := by omega
    rcases hn with h0|h1|h2|h3|h4|h5|h6 <;> subst n <;> decide
  · have h1 : 0 ≤ (n : Int) * ((n : Int) - 1) := by
      apply Int.mul_nonneg <;> omega
    have h2 : 6 - (n : Int) ≤ 0 := by omega
    exact Int.le_trans (Int.mul_nonpos_of_nonneg_of_nonpos h1 h2) (by decide)

theorem pair_source_multiplier (n : Nat) ( hlo : 3 ≤ n) (hhi : n ≤ 5) :
    18 ≤ (n : Int) * ((n : Int) - 1) * (6 - (n : Int)) := by
  have hn : n = 3 ∨ n = 4 ∨ n = 5 := by omega
  rcases hn with h3|h4|h5 <;> subst n <;> decide

theorem four_light_costs (a b c e h : Rat)
    (ha : 1/9 ≤ a) (hab : a ≤ b) (hbc : b ≤ c)
    (hh : 1/3 ≤ h) (hs : a+b+c+e+h ≤ 1) :
    2*e+h ≤ 1 := by grind

theorem five_light_costs (a b c e f h : Rat)
    (ha : 1/9 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hce : c ≤ e) (hef : e ≤ f)
    (hh : 1/3 ≤ h) (hs : a+b+c+e+f+h ≤ 1) :
    2*f+h ≤ 1 ∧ 3*c+h ≤ 1 ∧ 4*e+f ≤ 1 := by grind

theorem two_heavy_costs (a b h j : Rat)
    (ha : 1/9 ≤ a)
    (hh : 1/3 ≤ h) (hj : 1/3 ≤ j) (hs : a+b+h+j ≤ 1) :
    3*b+h ≤ 1 ∧ 3*b+j ≤ 1 := by grind

theorem one_light_two_heavy_costs (a h j : Rat)
    (hh : 1/3 ≤ h) (hj : 1/3 ≤ j) (hs : a+h+j ≤ 1) :
    2*a+h ≤ 1 ∧ 2*a+j ≤ 1 := by grind

theorem single_score_bound (a t : Rat) (ha : a ≤ 1/3) (h0 : 0 ≤ t) (ht : t ≤ 1) :
    pp (a+t-1) ≤ t/3 := by
  unfold pp
  grind

theorem four_light_payment (l t : Rat) (hl : l ≤ 4/3) :
    pp (l+t-2) ≤ (3/8)*pp (l+4*t-4) := by
  unfold pp
  grind

theorem weighted_pp_ge (z : Rat) : (39/80)*z ≤ pp z := by
  unfold pp
  grind

theorem five_light_payment (l t : Rat) (hl : l ≤ 5/3) :
    pp (l+t-2) ≤ (7/10)*pp (l-5/4) + (1/3)*pp (l+5*t-5)
      + (3/16)*pp ((2/3)*l+t-13/9) := by
  have h1 : l-5/4 ≤ pp (l-5/4) := by unfold pp; grind
  have h3 : (2/3)*l+t-13/9 ≤ pp ((2/3)*l+t-13/9) := by unfold pp; grind
  have h2 := weighted_pp_ge (l+5*t-5)
  have n1 := Rat.mul_le_mul_of_nonneg_left h1 (show 0 ≤ (7/10 : Rat) by grind)
  have n2 := Rat.mul_le_mul_of_nonneg_left h2 (show 0 ≤ (1/3 : Rat) by grind)
  have n3 := Rat.mul_le_mul_of_nonneg_left h3 (show 0 ≤ (3/16 : Rat) by grind)
  have p1 : 0 ≤ (7/10)*pp (l-5/4) :=
    Rat.mul_nonneg (by grind) (by unfold pp; grind)
  have p2 : 0 ≤ (1/3)*pp (l+5*t-5) :=
    Rat.mul_nonneg (by grind) (by unfold pp; grind)
  have p3 : 0 ≤ (3/16)*pp ((2/3)*l+t-13/9) :=
    Rat.mul_nonneg (by grind) (by unfold pp; grind)
  unfold pp at *
  grind

theorem single_light_payment (l h j : Rat) (hh : h ≤ 1) (hj : j ≤ 1) :
    pp (l+h+j-2) ≤ (1/2)*(pp (l+h-1)+pp (l+j-1)) := by
  unfold pp
  grind

theorem two_light_payment (a b h j : Rat) (hh : h ≤ 1) (hj : j ≤ 1) :
    pp (a+b+h+j-2) ≤ (11/24)*(pp (a+h-1)+pp (a+j-1)+pp (b+h-1)+pp (b+j-1))
        +(1/12)*(pp (a+b+h-1)+pp (a+b+j-1)) := by
  have x1 : a+h-1 ≤ pp (a+h-1) := by unfold pp; grind
  have x2 : a+j-1 ≤ pp (a+j-1) := by unfold pp; grind
  have x3 : b+h-1 ≤ pp (b+h-1) := by unfold pp; grind
  have x4 : b+j-1 ≤ pp (b+j-1) := by unfold pp; grind
  have x5 : a+b+h-1 ≤ pp (a+b+h-1) := by unfold pp; grind
  have x6 : a+b+j-1 ≤ pp (a+b+j-1) := by unfold pp; grind
  have p1 := Rat.mul_nonneg (show 0 ≤ (11/24 : Rat) by grind)
    (show 0 ≤ pp (a+h-1)+pp (a+j-1)+pp (b+h-1)+pp (b+j-1) by unfold pp; grind)
  have p2 := Rat.mul_nonneg (show 0 ≤ (1/12 : Rat) by grind)
    (show 0 ≤ pp (a+b+h-1)+pp (a+b+j-1) by unfold pp; grind)
  unfold pp
  grind

#print axioms pair_multiplier
#print axioms pair_source_multiplier
#print axioms four_light_costs
#print axioms five_light_costs
#print axioms two_heavy_costs
#print axioms one_light_two_heavy_costs
#print axioms single_score_bound
#print axioms four_light_payment
#print axioms five_light_payment
#print axioms single_light_payment
#print axioms two_light_payment

end Erdos708.CubicHeavyThirdLight
