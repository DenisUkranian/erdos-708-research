import Std
import Lean

/-!
Exact constants and local support inequalities for the weighted rooted
tail comparison at relative cost 6/25 and global exponent 6/31.
-/
namespace Erdos708.SixThirtyOneTail

def fact : Nat → Nat
  | 0 => 1
  | k+1 => (k+1)*fact k

def expTrunc (t : Rat) : Nat → Rat
  | 0 => 1
  | k+1 => expTrunc t k + t^(k+1) / (fact (k+1) : Rat)

theorem reciprocal_cutoffs :
    25/12 < expTrunc (735/1000) 11 ∧
    19/12 < expTrunc (46/100) 11 ∧
    13/6 < expTrunc (775/1000) 11 ∧
    7/6 < expTrunc (155/1000) 11 ∧
    26/25 < expTrunc (4/100) 11 ∧
    13/12 < expTrunc (81/1000) 11 ∧
    38/25 < expTrunc (419/1000) 11 := by decide +kernel

theorem reserve_costs :
    (775/1000 : Rat) + 4/100 + (155/1000)^2/2 < 1 ∧
    (4/100 : Rat)*(81/1000) + (155/1000)^3/6 < 4/1000 := by decide +kernel

theorem lower_taylor_coeffs :
    (1578/10000 : Rat) < (6/19)/2 ∧
    (692/10000 : Rat) < (150/361)/6 ∧
    (282/10000 : Rat) < (4650/6859)/24 := by decide +kernel

def bas (s : Rat) : Rat := 581/1000 + (1578/10000)*s + (692/10000)*s^2 + (282/10000)*s^3

def net (s : Rat) : Rat :=
    bas s - s - min (46/100) (735/1000-s)/2 - (735/1000-s)^2/2 - 4/1000

def withCut (s c d : Rat) : Rat :=
    bas s - s - (c+d*s)/2 - (735/1000-s)^2/2 - 4/1000

theorem concavity_bound (s a b c d : Rat) (hab : a < b)
    (_ha : 0 ≤ a) (has : a ≤ s) (hsb : s ≤ b) (hb : b ≤ 735/1000)
    (hla : 6/1000 ≤ withCut a c d) (hlb : 6/1000 ≤ withCut b c d) :
    6/1000 ≤ withCut s c d := by
  have hs := Rat.mul_nonneg (show 0 ≤ s-a by grind) (show 0 ≤ b-s by grind)
  have hr : 0 ≤ (4308/10000:Rat)-(282/10000)*(s+a+b) := by grind
  have hdiff := Rat.mul_nonneg hs hr
  have hscale := Rat.mul_nonneg hdiff (show 0 ≤ b-a by grind)
  have hleft := Rat.mul_nonneg (show 0 ≤ b-s by grind) (show 0 ≤ withCut a c d-6/1000 by grind)
  have hright := Rat.mul_nonneg (show 0 ≤ s-a by grind) (show 0 ≤ withCut b c d-6/1000 by grind)
  have hprod : 0 ≤ (b-a)*(withCut s c d-6/1000) := by
    unfold withCut bas at *
    grind
  by_cases hp : 6/1000 ≤ withCut s c d
  · exact hp
  · have hneg : (b-a)*(6/1000-withCut s c d) > 0 :=
      Rat.mul_pos (show 0 < b-a by grind) (show 0 < 6/1000-withCut s c d by grind)
    grind

theorem good_reserve (s : Rat) (h0 : 0 ≤ s) (h1 : s ≤ 735/1000) :
    6/1000 ≤ net s := by
  unfold net
  by_cases h : s ≤ 275/1000
  · rw [show min (46/100) (735/1000-s) = (46/100 : Rat) by grind]
    have hs := concavity_bound s 0 (275/1000) (46/100) 0
      (by decide +kernel) (by decide +kernel) h0 h (by decide +kernel) (by decide +kernel) (by decide +kernel)
    unfold withCut at hs
    grind
  · rw [show min (46/100) (735/1000-s) = 735/1000-s by grind]
    have hs := concavity_bound s (275/1000) (735/1000) (735/1000) (-1)
      (by decide +kernel) (by decide +kernel) (by grind) h1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    unfold withCut at hs
    grind

theorem roof_four_pair (a b c d u : Rat) (hu : u ≤ 1) (h : 1+u < a+b+c+d) :
    u < a+b ∨ u < c+d := by grind

theorem roof_four_cost (a b c d : Rat)
    (ha : 6/25 < a) (hb : 6/25 < b) (hc : 6/25 < c) (hd : 6/25 < d)
    (ht : a+b+c+d ≤ 1) :
    a < 7/25 ∧ b < 7/25 ∧ c < 7/25 ∧ d < 7/25 := by grind

theorem expensive_anchor (a b c : Rat)
    (ha : 1/2 < a) (hb : 6/25 < b) (hc : 6/25 < c) (h : a+b+c ≤ 1) :
    a < 13/25 ∧ b < 13/50 ∧ c < 13/50 ∧ b+2*c < 1 := by grind

theorem relative_pivot (p q : Rat) (hp : 6/31 < p) (hq : 6/31 < q) :
    (6/25)*(1-q) < p := by grind

#print axioms reciprocal_cutoffs
#print axioms good_reserve
#print axioms roof_four_pair
#print axioms expensive_anchor

end Erdos708.SixThirtyOneTail
