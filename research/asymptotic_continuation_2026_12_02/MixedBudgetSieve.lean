import Std

namespace Erdos708.MixedBudgetSieve

def f (d x : Int) : Int := max 0 (d-x)

def diff1 (d a x : Int) : Int := f d (x+a) - f d x

def diff2 (d a b x : Int) : Int := diff1 d a (x+b) - diff1 d a x

def diff3 (d a b c x : Int) : Int := diff2 d a b (x+c) - diff2 d a b x

theorem f_nonnegative (d x : Int) : 0 ≤ f d x := by
  unfold f
  omega

theorem f_value_nonneg (d x : Int) (hx : 0 ≤ x) (hd : 0 ≤ d) :
    f d x ≤ d := by
  simp [f] <;> omega

theorem f_spare (d x spare : Int) (hspare : 0 ≤ spare) :
    f d x - f (d+spare) x + spare = min (max 0 (x-d)) spare := by
  unfold f
  omega

theorem diff1_bounds (d a x : Int) (ha : 0 ≤ a) :
    -a ≤ diff1 d a x ∧ diff1 d a x ≤ 0 := by
  unfold diff1 f
  omega

theorem diff1_excess (d a x : Int) (hd : 0 ≤ d) (ha : 0 ≤ a) (hx : 0 ≤ x) :
    0 ≤ diff1 d a x - diff1 d a 0 ∧
      diff1 d a x - diff1 d a 0 ≤ min a (max 0 (x+a-d)) := by
  unfold diff1 f
  omega

theorem diff2_bounds (d a b x : Int) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 ≤ diff2 d a b x ∧ diff2 d a b x ≤ min (min a b) (max 0 (x+a+b-d)) := by
  unfold diff2 diff1 f
  omega

theorem diff2_load_bounds (d a b x : Int) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 ≤ diff2 d a b x ∧ diff2 d a b x ≤ min a b := by
  have h := diff2_bounds d a b x ha hb
  omega

theorem diff3_small_weight_range (d a b c x y : Int)
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    diff3 d a b c x - diff3 d a b c y ≤ 2 * min a b := by
  unfold diff3
  have h₁ := diff2_load_bounds d a b (x+c) ha hb
  have h₂ := diff2_load_bounds d a b x ha hb
  have h₃ := diff2_load_bounds d a b (y+c) ha hb
  have h₄ := diff2_load_bounds d a b y ha hb
  omega

theorem diff3_large_case (d a b c x : Int)
    (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d)
    (h : d ≤ a+b) (hx : 0 ≤ x) :
    -a ≤ diff3 d a b c x ∧ diff3 d a b c x ≤ max 0 (2*d-a-b-c) := by
  unfold diff3 diff2 diff1 f
  have h₁ : max 0 (d-(x+a+b+c)) = 0 := by omega
  have h₂ : max 0 (d-(x+a+b)) = 0 := by omega
  have h₃ : max 0 (d-(x+a+c)) = 0 := by omega
  have h₄ : max 0 (d-(x+b+c)) = 0 := by omega
  have h₅ : max 0 (d-(x+c+b+a)) = 0 := by omega
  have h₆ : max 0 (d-(x+c+b)) = 0 := by omega
  have h₇ : max 0 (d-(x+c+a)) = 0 := by omega
  have h₈ : max 0 (d-(x+b+a)) = 0 := by omega
  rw [h₅,h₆,h₇,h₈]
  omega

theorem diff3_range (d a b c x y : Int)
    (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d)
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    diff3 d a b c x - diff3 d a b c y ≤ min d (2*a) := by
  have small := diff3_small_weight_range d a b c x y ha (by omega)
  by_cases h : 2*a ≤ d
  · omega
  · have h₁ := diff3_large_case d a b c x ha hab hbc hcd (by omega) hx
    have h₂ := diff3_large_case d a b c y ha hab hbc hcd (by omega) hy
    omega

#print axioms diff1_excess
#print axioms diff2_bounds
#print axioms diff3_range

end Erdos708.MixedBudgetSieve
