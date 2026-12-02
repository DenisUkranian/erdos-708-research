import Lean

namespace Erdos708.ConcentratedPrices

def hinge (x : Rat) : Rat := max x 0

def magnitude (x : Rat) : Rat := max x (-x)

theorem square_nonnegative (x : Rat) : 0 ≤ x*x := by
  by_cases hx : 0 ≤ x
  · exact Rat.mul_nonneg hx hx
  · have hnx : 0 ≤ -x := by grind
    have hs := Rat.mul_nonneg hnx hnx
    grind

theorem hinge_shift_left (w low mean : Rat) :
    hinge (w+low) ≤ hinge (w+mean) + magnitude (low-mean) := by
  unfold hinge magnitude
  grind

theorem hinge_shift_right (w low mean : Rat) :
    hinge (w+mean) ≤ hinge (w+low) + magnitude (low-mean) := by
  unfold hinge magnitude
  grind

theorem moment_budget (smallMeanDiff largeMean smallVariance largeVariance : Rat)
    (hSmall : smallMeanDiff*smallMeanDiff ≤ smallVariance)
    (hLarge : 4*largeMean*largeMean ≤ 3*largeVariance) :
    (smallMeanDiff + 2*largeMean)*(smallMeanDiff+2*largeMean) ≤
      4*(smallVariance+largeVariance) := by
  have hs := square_nonnegative (3*smallMeanDiff-2*largeMean)
  grind

theorem sqrt_step (x sum sq n : Rat) (hn : 0 < n) (h : sum*sum ≤ n*sq) :
    (x+sum)*(x+sum) ≤ (n+1)*(x*x+sq) := by
  have hterm := Rat.mul_nonneg (show 0 ≤ n+1 by grind) (show 0 ≤ n*sq-sum*sum by grind)
  have hs := square_nonnegative (n*x-sum)
  apply Rat.le_of_mul_le_mul_right _ hn
  grind

theorem finite_cauchy (xs : List Rat) :
    xs.sum * xs.sum ≤ (xs.length : Rat) * (xs.map fun x => x*x).sum := by
  induction xs with
  | nil => cbv
  | cons x rest ih =>
    cases rest with
    | nil => simp [Rat.add_zero]
    | cons y tail =>
      rw [List.sum_cons, List.map_cons, List.sum_cons, List.length_cons, Rat.natCast_add]
      have hpos : (0 : Rat) < ((y :: tail).length : Rat) := Rat.natCast_pos.mpr (by simp)
      simpa using sqrt_step x (y :: tail).sum
        (((y :: tail).map fun u => u*u).sum) ((y :: tail).length : Rat) hpos ih

theorem log2_certificate :
    (1 : Rat)+(3/4 : Rat)+(3/4)^2/2+(3/4)^3/6>2 := by cbv

theorem shift_at_least_one (mean w : Rat) (hm : 1 ≤ mean) (hw : 0 ≤ w) :
    hinge (mean+w-2) ≤ hinge (mean+w-1) ∧
      hinge (mean+w-1) = mean+w-1 := by
  unfold hinge
  grind

theorem complementary_step (a b c : Rat) (h₁ : a+b=1) (h₂ : b+c=1) : a=c := by
  grind

theorem complementary_odd (a b : Rat) (h₁ : a+b=1) (h₂ : a=b) : a=1/2 := by
  grind

theorem complementary_lock (a b low : Rat) (h : a+b=1) (hLow : 0 < low)
    (hB : low ≤ b) (locked : a=low ∨ a=1) : a=low ∧ b=1-low := by
  grind

#print axioms square_nonnegative
#print axioms hinge_shift_left
#print axioms hinge_shift_right
#print axioms moment_budget
#print axioms sqrt_step
#print axioms finite_cauchy
#print axioms log2_certificate
#print axioms shift_at_least_one
#print axioms complementary_step
#print axioms complementary_odd
#print axioms complementary_lock

end Erdos708.ConcentratedPrices
