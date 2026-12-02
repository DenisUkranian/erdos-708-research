import Std

namespace Erdos708.ThirdCapEight

def ppart (r : Rat) : Rat := max 0 r

theorem branchThree (s : Rat) (hs1 : s ≤ 1) :
    ppart (10-3*s) + 21*s ≤ 40 := by unfold ppart; grind

theorem branchFour (s : Rat) (hs1 : s ≤ 1) :
    4*ppart (7-3*s) + 24*s ≤ 40 := by unfold ppart; grind

theorem branchFive (s : Rat) (hs : 0 ≤ s) (hs1 : s ≤ 1) :
    10*ppart (4-3*s) + 10*s ≤ 40 := by
  unfold ppart
  grind

theorem branchSix (s : Rat) (hs : 0 ≤ s) :
    20*ppart (1-3*s) ≤ 40 := by unfold ppart; grind

theorem saturatedBranch (k s : Rat) (hk : 7 ≤ k) (hs : 0 ≤ s) :
    ppart (19-3*k-3*s) = 0 ∧ ppart (16-3*k) = 0 := by unfold ppart; grind

theorem stretched_term (delta w v : Rat)
    (hw : w ≤ 1/3) (hv : delta ≤ w) (hdelta : 0 ≤ delta) (hV : v ≤ 7/3) :
    (9/40*(v-1+delta)-1/4)*(w-delta) ≤ 5/288 := by
  have hv1 : 0 ≤ w-delta := by grind
  have hm := Rat.mul_nonneg (show 0 ≤ 7/3-v by grind) hv1
  have hw1 := Rat.mul_nonneg (show 0 ≤ 1/3-w by grind)
      (show 0 ≤ 1/20+9/40*delta by grind)
  have hsq : 0 ≤ (delta-1/18)*(delta-1/18) := by
    by_cases h0 : 1/18 ≤ delta
    · exact Rat.mul_nonneg (by grind) (by grind)
    · have h := Rat.mul_nonneg (show 0 ≤ 1/18-delta by grind)
          (show 0 ≤ 1/18-delta by grind)
      grind
  grind

theorem sum_negative_reserve : 35*(5/288 : Rat) < 2/3 ∧ (175/288 : Rat) < 7/9 := by decide +kernel

theorem minimum_source_multipliers :
    ([3,4,5,6] : List Nat).all (fun n =>
      ((max 0 (19 - 3*(n : Int))) : Rat)*((n * (n - 1) * (n-2) / 6 : Nat) : Rat)/40 ≥ 1/4)
    = true := by decide +kernel

#print axioms branchFour
#print axioms stretched_term
#print axioms minimum_source_multipliers
end Erdos708.ThirdCapEight
