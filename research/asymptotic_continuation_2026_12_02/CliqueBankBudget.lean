import Std
import Lean

namespace Erdos708.CliqueBankBudget

def ssLeft (weights : List (Rat × Rat)) : Rat :=
  (weights.map (fun ab => ab.1 * ab.1)).sum

def ssRight (weights : List (Rat × Rat)) : Rat :=
  (weights.map (fun ab => ab.2 * ab.2)).sum

def prodSum (weights : List (Rat × Rat)) : Rat :=
  (weights.map (fun ab => ab.1 * ab.2)).sum

def square (x : Rat) : Rat := x*x

theorem square_nonnegative (x : Rat) : 0 ≤ square x := by
  by_cases hx : 0 ≤ x
  · exact Rat.mul_nonneg hx hx
  · have hxneg : 0 ≤ -x := by grind
    have h := Rat.mul_nonneg hxneg hxneg
    unfold square
    grind

theorem sum_squares_nonnegative (xs : List Rat) :
    0 ≤ (xs.map square).sum := by
  induction xs with
  | nil => simp
  | cons x rest ih =>
    exact Rat.add_nonneg (square_nonnegative x) ih

theorem cross_identity (a b : Rat) (weights : List (Rat × Rat)) :
    (weights.map (fun ab => square (a*ab.2-b*ab.1))).sum =
    a*a*ssRight weights + b*b*ssLeft weights - 2*a*b*prodSum weights := by
  induction weights with
  | nil => simp [ssLeft, ssRight, prodSum, Rat.mul_zero, Rat.add_zero] <;> grind
  | cons ab rest ih =>
    simp only [ssLeft, ssRight, prodSum, List.map_cons, List.sum_cons,
      square] at *
    grind

/-- Cauchy–Schwarz follows by adding the squared determinants
that involve one new vector entry at a time. -/
theorem gram_bound (weights : List (Rat × Rat)) :
    prodSum weights * prodSum weights ≤ ssLeft weights * ssRight weights := by
  induction weights with
  | nil => simp [prodSum, ssLeft, ssRight]
  | cons ab rest ih =>
    have hn := sum_squares_nonnegative (rest.map (fun xy => ab.1*xy.2-ab.2*xy.1))
    rw [List.map_map] at hn
    have hcross := cross_identity ab.1 ab.2 rest
    have hsum : 0 ≤ ab.1*ab.1*ssRight rest + ab.2*ab.2*ssLeft rest -
      2*ab.1*ab.2*prodSum rest := by
      rw [← hcross]
      exact hn
    simp only [ssLeft, ssRight, prodSum, List.map_cons, List.sum_cons] at *
    grind

theorem clique_budget (weights : List (Rat × Rat)) (h : ssLeft weights ≤ 1) :
    prodSum weights * prodSum weights ≤ ssRight weights := by
  have hn := sum_squares_nonnegative (weights.map (fun ab => ab.2))
  rw [List.map_map] at hn
  have hn' : 0 ≤ ssRight weights := by exact hn
  have hi := gram_bound weights
  have hj := Rat.mul_le_mul_of_nonneg_right h hn'
  grind

theorem bonferroni_comparison (m e : Rat) (h : m*m ≤ e) :
    m-e/2 ≤ m-m*m/2 := by grind

#print axioms gram_bound
#print axioms clique_budget
end Erdos708.CliqueBankBudget
