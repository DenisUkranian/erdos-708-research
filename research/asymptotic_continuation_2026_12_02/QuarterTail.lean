import Std
import Lean

/-!
Local algebra for the one-spare weighted tail certificate with cost floor
one quarter. The prime-mass and graph arguments are in QuarterTail.md.
-/
namespace Erdos708.QuarterTail

def lower (s : Rat) : Rat :=
  1/2 + s/4 + s^2/12 - s - min (41/100) (7/10-s)/2 - (7/10-s)^2/2

theorem reserve (s : Rat) (h0 : 0 ≤ s) (h1 : s ≤ 7/10) :
    1/2500 ≤ lower s := by
  unfold lower
  by_cases h : s ≤ 29/100
  · have hm : min (41/100) (7/10-s) = (41/100 : Rat) := by grind
    rw [hm]
    have hi := Rat.mul_nonneg (show 0 ≤ (29/100:Rat)-s by grind)
                              (show 0 ≤ (29/100:Rat)+s by grind)
    grind
  · have hm : min (41/100) (7/10-s) = 7/10-s := by grind
    rw [hm]
    have hi := Rat.mul_nonneg (show 0 ≤ s-(29/100:Rat) by grind)
                              (show 0 ≤ (7/10:Rat)-s by grind)
    grind

theorem qualifying_pair (a b u : Rat) (ha : a ≤ 1) (hb : b ≤ 1)
    (h : 1+u < a+b) : u < a ∧ u < b := by grind

theorem qualifying_triple (a b c u : Rat)
    (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1) (h : 1+u < a+b+c) :
    u < a+b ∧ u < a+c ∧ u < b+c := by grind

theorem spare_edge (a b c : Rat) (hbc : b ≤ c) (h : a+b+c ≤ 1) :
    a+2*b ≤ 1 := by grind

theorem wedge_at_low (a b c : Rat) (hbc : b ≤ c) (h : a+2*c ≤ 1) :
    a+b+c ≤ 1 := by grind

theorem wedge_at_high (a b c : Rat) (hac : a ≤ c) (h : b+2*c ≤ 1) :
    a+b+c ≤ 1 := by grind

theorem cross_from_min (a b c : Rat) (hab : a ≤ b) (hbc : b ≤ c)
    (h : b+2*c ≤ 1) : a+b+c ≤ 1 ∧ a+2*b ≤ 1 ∧ a+2*c ≤ 1 := by grind

theorem cross_triple_is_unqualified (a b c u : Rat) (hab : a+b ≤ u)
    (hc : c ≤ 1) : a+b+c ≤ 1+u := by grind

theorem expensive_excludes_triple (a b c : Rat) (ha : 1/2 < a)
    (hb : 1/4 < b) (hc : 1/4 < c) : 1 < a+b+c := by grind

theorem source_rank_four_impossible (a b c d : Rat) (ha : 1/4 < a)
    (hb : 1/4 < b) (hc : 1/4 < c) (hd : 1/4 < d) : 1 < a+b+c+d := by grind

theorem edge_endpoints (a b : Rat) (ha : 1/4 < a) (hab : a ≤ b)
    (h : a+2*b ≤ 1) : a < 3/8 ∧ b < 3/8 := by grind

theorem compatible_third (a b c : Rat) (ha : 1/4 < a) (hb : 1/4 < b)
    (h : a+b+c ≤ 1) : c < 1/2 := by grind

theorem cross_charge (s v : Rat) (hs : 1 ≤ s) (hv : 2 ≤ v) :
    1 ≤ s*v/2 := by
  have hi := Rat.mul_nonneg (show 0 ≤ s-1 by grind)
                            (show 0 ≤ v-2 by grind)
  grind

#print axioms reserve
#print axioms qualifying_triple
#print axioms cross_from_min
#print axioms cross_charge

end Erdos708.QuarterTail
