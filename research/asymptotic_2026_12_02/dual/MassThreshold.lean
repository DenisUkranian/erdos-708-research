import Std
import Lean

namespace Erdos708.MassThreshold

def scale : Nat := 1000000000
def grid : Nat := 20

-- rev stores the preceding values in reverse order.
def dickmanBoundsAux : Nat → Nat → List Nat → List Nat
  | 0, _, rev => rev
  | steps + 1, k, rev =>
      let next := (rev.take (grid - 1)).sum / (k - 1)
      dickmanBoundsAux steps (k + 1) (next :: rev)

def dickmanLowerAt71 : Nat :=
  (dickmanBoundsAux 51 21 (List.replicate 21 scale)).headD 0

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem dickman_lower_numerical :
    dickmanLowerAt71 = 12403154 ∧ 3 * scale ≤ 250 * dickmanLowerAt71 := by decide +kernel

def t : Rat := 1263/1000

def term (x : Rat) : Nat → Rat
  | 0 => 1
  | n + 1 => term x n * x / (n + 1 : Nat)

def expUpper (x : Rat) : Rat :=
  ((List.range 13).map (term x)).foldl (· + ·) 0 +
    term x 13 / (1 - x/14)

theorem cutoff_numerical :
    0 < t ∧ t < 14 ∧ expUpper t < 71/20 ∧
      1 + (1:Rat)/4000 < t - (1 - (3:Rat)/250)*t^2/6 := by cbv

theorem capped_count (k : Nat) :
    6*k + (if k = 2 then 2 else 0) ≤ 6*min k 2 + k*(k-1) := by
  by_cases hk : k ≤ 4
  · have h : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
    rcases h with h | h | h | h | h <;> subst k <;> decide
  · have h2 : 2 ≤ k := by omega
    have h6 : 6 ≤ k-1 ∨ k=5 ∨ k=6 := by omega
    rcases h6 with h6 | h6 | h6
    · have hm : 6*k ≤ (k-1)*k := Nat.mul_le_mul_right k h6
      rw [Nat.mul_comm (k-1) k] at hm
      rw [Nat.min_eq_right h2, if_neg (by omega : k ≠ 2)]
      omega
    · subst k; decide
    · subst k; decide

#print axioms dickman_lower_numerical
#print axioms cutoff_numerical
#print axioms capped_count

end Erdos708.MassThreshold
