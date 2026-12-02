import Std
import Lean

namespace Erdos708.HalfFloorSeven

/-- Binomial coefficients through degree three, evaluated exactly. -/
def c₂ (n : Nat) : Int := Int.ofNat (n*(n-1)/2)
def c₃ (n : Nat) : Int := Int.ofNat (n*(n-1)*(n-2)/6)

/-- The two charges are in units of one twenty-fourth. -/
def unit (n : Nat) : Int := 12*(Int.ofNat n)-4*c₂ n
def half (h l : Nat) : Int :=
  6*(Int.ofNat h)+4*c₂ l-2*c₂ h-3*c₃ l-(Int.ofNat h)*c₂ l-(Int.ofNat l)*c₂ h

/-- The half-root target coefficient after clamping both counts. -/
theorem half_target_grid :
    ∀ h : Fin 4, ∀ l : Fin 5,
    half h.val l.val ≤ (if h.val=0 ∧ l.val≤1 then 0 else 12) := by decide

/-- A rank-seven feasible root cannot have more than six predecessors. -/
theorem nonnegative_grid :
    ∀ h : Fin 7, ∀ l : Fin 7, h.val+l.val≤6 →
    0 ≤ half h.val l.val ∧ 0 ≤ unit (h.val+l.val) := by decide

/-- Count all configurations of corner prices. A true flag means price one. -/
def priceLists : Nat → List (List Bool)
  | 0 => [[]]
  | n+1 => (priceLists n).flatMap (fun s => [false::s,true::s])

def countUnits (xs : List Bool) : Nat := (xs.filter id).length

/-- The smallest locally allowed charge in a source mask of rank m
at zero-based root j. The eligible predecessor sets are initial segments. -/
def minimumAt (m j : Nat) (qs : List Bool) : Int :=
  let later := m-(j+1)
  let low₂ := j - (1-later)
  let low₃ := j - (2-later)
  let options := ((List.range (j+1)).filter (fun n₂ => low₂≤n₂)).flatMap (fun n₂ =>
    ((List.range (n₂+1)).filter (fun n₃ => low₃≤n₃)).map (fun n₃ =>
      if qs[j]! then unit n₂
      else
        let h := countUnits (qs.take n₃)
        half h (n₃-h)))
  options.foldl min 24

def sourcePaid (qs : List Bool) : Int :=
  ((List.range qs.length).map (fun j => minimumAt qs.length j qs)).sum

def sourceHinge (qs : List Bool) : Int :=
  max 0 (12*(Int.ofNat (qs.length + countUnits qs))-48)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem baselinePaysThroughSix :
    ((List.range 7).flatMap priceLists).all (fun qs =>
      sourceHinge qs ≤ sourcePaid qs) = true := by decide

#print axioms half_target_grid
#print axioms nonnegative_grid
#print axioms baselinePaysThroughSix

end Erdos708.HalfFloorSeven
