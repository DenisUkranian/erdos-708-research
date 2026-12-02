import Lean

namespace Erdos708.OneDeletionMomentObstruction

/-- Bits 0–3 cost 3/10. Bits 4–5 cost 7/10. -/
def costInTenths (mask : Nat) : Nat :=
  ((List.range 6).map (fun i =>
    if mask.testBit i then if i < 4 then 3 else 7 else 0)).sum

def card (mask : Nat) : Nat :=
  ((List.range 6).filter fun i => mask.testBit i).length

def contains (row mask : Nat) : Bool :=
  (List.range 6).all fun i => !mask.testBit i || row.testBit i

def source : List Nat := [7,11,13,14,17,18,20,24,33,34,36,40]

def target : List Nat := [0,3,5,6,9,10,12,15,49,50,52,56]

def countMoment (law : List Nat) (mask : Nat) : Nat :=
  (law.filter fun row => contains row mask).length

theorem source_feasible_and_robust :
    source.all (fun row => decide (costInTenths row ≤ 10 ∧ 2 ≤ card row)) = true := by
  decide +kernel

theorem compatible_moments_equal :
    (List.range 64).all (fun mask => if costInTenths mask ≤ 10 then
      countMoment source mask == countMoment target mask else true) = true := by
  decide +kernel

theorem no_empty_source_and_positive_empty_target :
    countMoment source 0 = 12 ∧ source.count 0 = 0 ∧ target.count 0 = 1 ∧
    source.length = target.length := by decide +kernel

abbrev Row := Nat × Nat

def weightedMoment (law : List Row) (mask : Nat) : Nat :=
  ((law.filter fun row => contains row.1 mask).map Prod.snd).sum

def ofWeight (weight : Nat) (masks : List Nat) : List Row :=
  masks.map fun mask => (mask, weight)

def smallPairs : List Nat := [3,5,6,9,10,12]

def smallTriples : List Nat := [7,11,13,14]

def mixedPairs : List Nat := [17,18,20,24,33,34,36,40]

def mixedTriples : List Nat := [49,50,52,56]

def factorSource : List Row :=
  [(0,40)] ++ ofWeight 4 smallPairs ++ ofWeight 2 smallTriples ++ ofWeight 7 mixedPairs

def factorTarget : List Row :=
  [(0,42),(15,2)] ++ ofWeight 6 smallPairs ++ ofWeight 2 mixedTriples ++ ofWeight 5 mixedPairs

def marginalProductNumerator (mask : Nat) : Nat :=
  ((List.range 6).map fun i =>
    if mask.testBit i then if i < 4 then 32 else 28 else 1).foldl (· * ·) 1

theorem weighted_moments_factor :
    (List.range 64).all (fun mask => if costInTenths mask ≤ 10 then
      let den := 128 ^ card mask
      let num := 128 * marginalProductNumerator mask
      den * weightedMoment factorSource mask == num &&
        den * weightedMoment factorTarget mask == num else true) = true := by
  decide +kernel

theorem factor_source_feasible_and_robust_when_nonempty :
    factorSource.all (fun row => decide (costInTenths row.1 ≤ 10 ∧
      (row.1 = 0 ∨ 2 ≤ card row.1))) = true := by
  decide +kernel

theorem factor_gap :
    weightedMoment factorSource 0 = 128 ∧ weightedMoment factorTarget 0 = 128 ∧
    ((factorSource.filter fun row => row.1 != 0).map Prod.snd).sum = 88 ∧
    ((factorTarget.filter fun row => row.1 != 0).map Prod.snd).sum = 86 := by
  decide +kernel

/-- Twice the rank-two singleton/edge certificate is at most two on the target. -/
theorem rank_two_upper (k : Int) (hk : 0 ≤ k) : 2*k - k*(k-1) ≤ 2 := by
  by_cases h : 2 ≤ k
  · have hp := Int.mul_nonneg (show 0 ≤ k-1 by omega) (show 0 ≤ k-2 by omega)
    grind
  · have ht : k = 0 ∨ k = 1 := by omega
    rcases ht with rfl | rfl <;> decide

#print axioms weighted_moments_factor
#print axioms factor_source_feasible_and_robust_when_nonempty
#print axioms factor_gap
#print axioms rank_two_upper
#print axioms source_feasible_and_robust
#print axioms compatible_moments_equal
#print axioms no_empty_source_and_positive_empty_target

end Erdos708.OneDeletionMomentObstruction
