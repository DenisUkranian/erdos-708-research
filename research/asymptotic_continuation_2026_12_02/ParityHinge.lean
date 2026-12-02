import Std
import Lean

namespace Erdos708.ParityHinge

def f (d x : Rat) : Rat := max 0 (x-d)

def mixed (d x a b : Rat) : Rat :=
  f d (x+a+b) - f d (x+a) - f d (x+b) + f d x

theorem mixed_bounds (d x a b : Rat) (ha : 0 ≤ a) (hb : 0 ≤ b) (hb1 : b ≤ 1) :
    0 ≤ mixed d x a b ∧ mixed d x a b ≤ 1 := by
  unfold mixed f
  grind

theorem mixed_zero_before (d x a b : Rat) (hx : x+a+b ≤ d)
    (ha : 0 ≤ a) (hb : 0 ≤ b) : mixed d x a b = 0 := by
  unfold mixed f
  grind

theorem mixed_zero_after (d x a b : Rat) (hx : d ≤ x)
    (ha : 0 ≤ a) (hb : 0 ≤ b) : mixed d x a b = 0 := by
  unfold mixed f
  grind

theorem disjoint_mixed_bound (d x a b y c e : Rat)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hb1 : b ≤ 1)
    (hc : 0 ≤ c) (he : 0 ≤ e) (he1 : e ≤ 1) (hxy : x+a+b ≤ y) :
    mixed d x a b + mixed d y c e ≤ 1 := by
  by_cases hd : d ≤ y
  · rw [mixed_zero_after d y c e hd hc he]
    have h := (mixed_bounds d x a b ha hb hb1).2
    grind
  · have hd' : x+a+b ≤ d := by grind
    rw [mixed_zero_before d x a b hd' ha hb]
    have h := (mixed_bounds d y c e hc he he1).2
    grind

theorem adjacent_mixed_bound (d x a b c : Rat)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hl : x+a ≤ d) (hr : d ≤ x+a+b) :
    mixed d x a b + mixed d (x+a) b c ≤ b := by
  unfold mixed f
  grind

theorem odd_omission (rank length skipped : Nat)
    (h : rank = length + skipped + 1) (hs : skipped % 2 = 0) :
    rank % 2 ≠ length % 2 := by omega

theorem no_constant_mixture (theta : Rat) :
    ¬ ((17/5)*theta-(189/20)*(1-theta) ≥ 5/2 ∧
       -(77/10)*theta+(18/5)*(1-theta) ≥ 59/20) := by
  grind

#print axioms mixed_bounds
#print axioms mixed_zero_before
#print axioms mixed_zero_after
#print axioms disjoint_mixed_bound
#print axioms adjacent_mixed_bound
#print axioms odd_omission
#print axioms no_constant_mixture

end Erdos708.ParityHinge
