import Std
import Lean

namespace Erdos708.RankThreeCap

private theorem square_nonnegative (x : Rat) : 0 ≤ x*x := by
  by_cases hx : 0 ≤ x
  · exact Rat.mul_nonneg hx hx
  · have hn := Rat.mul_nonneg (show 0 ≤ -x by grind) (show 0 ≤ -x by grind)
    grind

/-- The three greatest prices are h, b and d. Absent prices are padded with zero. -/
theorem capped_pair_triple (h b d : Rat)
    (hd : 0 ≤ d) (hdb : d ≤ b) (hbh : b ≤ h) (hb : b ≤ 1) :
    9*(b+d) ≤ 5 + 4*(h*b+h*d+b*d) + 8*h*b*d := by
  have hb0 : 0 ≤ b := by grind
  have dp := Rat.mul_nonneg hb0 hd
  have monotone := Rat.mul_nonneg (show 0 ≤ h-b by grind)
    (show 0 ≤ 4*(b+d)+8*(b*d) by grind)
  have low := Rat.mul_nonneg (show 0 ≤ 1-b by grind) (show 0 ≤ 5-4*b by grind)
  have high := Rat.mul_nonneg (square_nonnegative (2*b-1)) (show 0 ≤ 2*b+5 by grind)
  by_cases hs : 0 ≤ 8*b+8*b*b-9
  · have slope := Rat.mul_nonneg hd hs
    grind
  · have slope := Rat.mul_nonneg (show 0 ≤ b-d by grind)
      (show 0 ≤ -(8*b+8*b*b-9) by grind)
    grind

theorem capped_square (h b d : Rat) (hd : 0 ≤ d) (hdb : d ≤ b) (hbh : b ≤ h) :
    3*(b+d)*(b+d) ≤ 4*(h*b+h*d+b*d) := by
  have gain := Rat.mul_nonneg (show 0 ≤ b-d by grind) (show 0 ≤ b+3*d by grind)
  have extra := Rat.mul_nonneg (show 0 ≤ h-b by grind) (show 0 ≤ b+d by grind)
  grind

#print axioms capped_pair_triple
#print axioms capped_square
end Erdos708.RankThreeCap
