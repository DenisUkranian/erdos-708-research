import Std
import Lean

namespace Erdos708.FiveRank

def pos (x : Rat) : Rat := max 0 x

theorem bernoulli_upper (k : Int) (hk : 0 ≤ k) :
    k*(5-k) ≤ if 0 < k then 6 else 0 := by
  by_cases h : 0 < k
  · by_cases h2 : k ≤ 2
    · have hm := Int.mul_nonneg (show 0 ≤ 2-k by omega) (show 0 ≤ 3-k by omega)
      grind
    · have hm := Int.mul_nonneg (show 0 ≤ k-2 by omega) (show 0 ≤ k-3 by omega)
      grind
  · have he : k = 0 := by omega
    simp [he]

theorem bernoulli_nonnegative (k : Int) (h0 : 0 ≤ k) (h5 : k ≤ 5) :
    0 ≤ k*(5-k) := Int.mul_nonneg h0 (by omega)

theorem two_pred (u v : Rat)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hu1 : u ≤ 1) (hv1 : v ≤ 1) :
    (u+v)/2 ≤ (2*(u+v)-u*v)/3 := by
  have h := Rat.mul_nonneg hu (show 0 ≤ 1-v by grind)
  have h' := Rat.mul_nonneg hv (show 0 ≤ 1-u by grind)
  grind

theorem third_pred (u v z : Rat) (hu : u ≤ 1) (hv : v ≤ 1) (hz : 0 ≤ z) :
    (2*(u+v)-u*v)/3 ≤ (2*(u+v+z)-u*v-u*z-v*z)/3 := by
  have h := Rat.mul_nonneg hz (show 0 ≤ 2-u-v by grind)
  grind

theorem rank_three_budget (a b c : Rat) (hb : b ≤ 1) (hc : c ≤ 1) :
    pos (a+b+c-2) ≤ 2*(pos (a+b-1)+pos (a+c-1))/3 := by
  unfold pos
  grind

theorem rank_four_budget (a b c e l r : Rat)
    (hl : c-((1-a)+(1-b))/2 ≤ l)
    (hr : e-((1-a)+(1-b))/2 ≤ r) :
    a+b+c+e-2 ≤ l+r := by grind

theorem rank_five_restore (prefixLoad last : Rat) (h : last ≤ 1) :
    pos (prefixLoad+last-2) ≤ pos (prefixLoad-1) := by
  unfold pos
  grind

theorem target_from_slack (base target slackAtPrefix extra : Rat)
    (hprefix : slackAtPrefix ≤ target-base) (hextra : extra ≤ slackAtPrefix) :
    base+extra ≤ target := by grind

#print axioms bernoulli_upper
#print axioms bernoulli_nonnegative
#print axioms two_pred
#print axioms third_pred
#print axioms rank_three_budget
#print axioms rank_four_budget
#print axioms rank_five_restore
#print axioms target_from_slack

end Erdos708.FiveRank
