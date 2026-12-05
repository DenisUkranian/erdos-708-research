import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

namespace Erdos708.HalfSamplingGap

def hinge (v x : ℝ) : ℝ := max (x - v) 0

/-- The loss in splitting the total into two parts is at least any common
lower bound on both parts, the threshold, and the total excess. -/
theorem splitGap {x y v c : ℝ} (hx : c ≤ x) (hy : c ≤ y)
    (hv : c ≤ v) (ht : c ≤ x + y - v) :
    hinge v x + hinge v y + c ≤ hinge v (x+y) := by
  unfold hinge
  apply le_trans _ (le_max_left ..)
  by_cases h1 : v ≤ x <;> by_cases h2 : v ≤ y
  · rw [max_eq_left (by linarith : 0 ≤ x-v), max_eq_left (by linarith : 0 ≤ y-v)]
    linarith
  · rw [max_eq_left (by linarith : 0 ≤ x-v), max_eq_right (by linarith : y-v ≤ 0)]
    linarith
  · rw [max_eq_right (by linarith : x-v ≤ 0), max_eq_left (by linarith : 0 ≤ y-v)]
    linarith
  · rw [max_eq_right (by linarith : x-v ≤ 0), max_eq_right (by linarith : y-v ≤ 0)]
    linarith

theorem nearUnitGap {x y v : ℝ} (hx : 9/10 ≤ x) (hy : 9/10 ≤ y)
    (hlo : 39/40 ≤ v) (hhi : v ≤ 1) :
    hinge v x + hinge v y + 4/5 ≤ hinge v (x+y) :=
  splitGap (by linarith) (by linarith) (by linarith) (by linarith)

#print axioms splitGap
#print axioms nearUnitGap
end Erdos708.HalfSamplingGap
