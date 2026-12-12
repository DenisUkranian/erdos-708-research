import CapShiftFG

/-! Signed Chebyshev combination used to compensate large-prime losses. -/
namespace Erdos708.IntegralBound.CapShift

def chi (t : Nat) : Nat := t + t/30 - (t/2 + t/3 + t/5)

def coeffs : List (Nat × ℤ) :=
  [(1,-32),(2,16),(3,40),(5,36),(6,-48),(7,68),(8,-10),(9,16),(10,-46),
   (11,38),(13,23),(16,-17),(17,66),(22,-2),(29,22),(41,78),(42,32)]

def score (t : Nat) : ℚ :=
  ((coeffs.map (fun a => a.2 * (chi (t/a.1) : ℤ))).sum : ℤ) / (128:ℚ)

theorem score_one : score 1 = -1/4 := by decide +kernel
theorem score_two : score 2 = -1/8 := by decide +kernel

end Erdos708.IntegralBound.CapShift
