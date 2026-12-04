import Std
import Lean

namespace Erdos708.WeakPriceTransfer

/-- Shift the two background loads in opposite directions. -/
theorem offset_hinge (s m r W : Rat)
    (hs : 0 ≤ s) (hm : 3*r ≤ m) (hrcap : 2*r ≤ 1)
    (hW : 0 ≤ W) :
    max (s+m+r+W-2) 0 ≤
      max (s+m-r-1) 0 + max (W-2*max (1-s-m+r) 0) 0 := by
  by_cases h : 1 ≤ s+m-r
  · have h₁ : max (s+m-r-1) 0 = s+m-r-1 := by grind
    have h₂ : max (1-s-m+r) 0 = 0 := by grind
    rw [h₁, h₂]
    grind
  · have h₁ : max (s+m-r-1) 0 = 0 := by grind
    have h₂ : max (1-s-m+r) 0 = 1-s-m+r := by grind
    rw [h₁,h₂]
    grind

private theorem square_nonnegative (x : Rat) : 0 ≤ x*x := by
  by_cases hx : 0 ≤ x
  · exact Rat.mul_nonneg hx hx
  · have hn := Rat.mul_nonneg (show 0 ≤ -x by grind) (show 0 ≤ -x by grind)
    grind

/-- A one-sided variance estimate without division. -/
theorem one_sided_tail (x r : Rat) :
    (4*r) * max (x-r) 0 ≤ x*x := by
  have h := square_nonnegative (x-2*r)
  have hx := square_nonnegative x
  by_cases hp : 0 ≤ x-r
  · have he : max (x-r) 0 = x-r := by grind
    rw [he]
    grind
  · have he : max (x-r) 0 = 0 := by grind
    rw [he]
    grind

theorem variance_budget (b m V : Rat)
    (hb : 0 ≤ b) (hbm : b ≤ m) (hm : m ≤ 8)
    (hV : V ≤ b*m+3*b*b) :
    V ≤ (4*min (m/3) (1/2))*(16*b) := by
  have h₁ := Rat.mul_nonneg hb (show 0 ≤ m-b by grind)
  have h₂ := Rat.mul_nonneg hb (show 0 ≤ 8-m by grind)
  have h₃ := Rat.mul_nonneg hb (show 0 ≤ m by grind)
  by_cases hc : m/3 ≤ 1/2
  · have he : min (m/3) (1/2) = m/3 := by grind
    rw [he]
    have q : (4*(m/3))*(16*b) = (64/3)*(b*m) := by grind
    rw [q]
    grind
  · have he : min (m/3) (1/2) = 1/2 := by grind
    rw [he]
    grind

#print axioms offset_hinge
#print axioms one_sided_tail
#print axioms variance_budget
end Erdos708.WeakPriceTransfer
