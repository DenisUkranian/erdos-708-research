import Std
import Lean.Elab.Tactic.Omega

namespace Erdos708.MixedHalf

/-- Target cap with prices 1 and 1/2, rescaled to integer units. -/
theorem targetCap (n h : Nat) (hle : h ≤ n) :
    min 2 (n + h) = min 2 n + (if n = 1 ∧ h = 1 then 1 else 0) := by
  simp only [Nat.min_def]
  split <;> split <;> split <;> omega

/-- A marked high-price token not paid by the source cap 4 has two other tokens. -/
theorem extraDeficit (n h : Nat) (hle : h ≤ n) :
    n + h - 4 ≤ (n - 4) + (if 3 ≤ n then h else 0) := by
  split <;> omega

/-- All extra marked target tokens have at least one other token. -/
theorem targetHinge (n h : Nat) (hle : h ≤ n) :
    n + h - 2 = (n - 2) + (if 2 ≤ n then h else 0) := by
  split <;> omega

/-- Monochromatic target interpolation between prices 1/k and 1/(k+1)
 when full-price labels occur separately. Data are integer-scaled:
 D is the denominator, k*a ≤ D ≤ (k+1)*a. For zero full-price labels
 the target cap is linear on the entire price interval. -/
theorem lowTargetBelow (k a D l : Nat) (hab : k * a ≤ D)
    (hl : l ≤ k) : min D (l * a) = l * a := by
  exact Nat.min_eq_right (Nat.le_trans (Nat.mul_le_mul_right a hl) hab)

theorem lowTargetAbove (k a D l : Nat) (hab : D ≤ (k + 1) * a)
    (hl : k + 1 ≤ l) : min D (l * a) = D := by
  exact Nat.min_eq_left (Nat.le_trans hab (Nat.mul_le_mul_right a hl))

theorem fullTarget (D a l : Nat) : min D (D + a * l) = D :=
  Nat.min_eq_left (by omega)

end Erdos708.MixedHalf

namespace Erdos708.MixedHalf

def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _+1 => 0
  | n+1, k+1 => choose n k + choose n (k+1)

theorem chooseOne (n : Nat) : choose n 1 = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [choose, ih, Nat.add_comm]

theorem chooseTwoPos (n : Nat) : 1 ≤ choose (n+2) 2 := by
  induction n with
  | zero => decide
  | succ n ih =>
    change 1 ≤ choose (n+2) 1 + choose (n+2) 2
    omega

theorem chooseThreeStep (n : Nat) : n + 2 ≤ choose (n+4) 3 := by
  induction n with
  | zero => decide
  | succ n ih =>
    change (n+1) + 2 ≤ choose (n+4) 2 + choose (n+4) 3
    have hp : 1 ≤ choose (n+4) 2 := by
      simpa only [Nat.add_assoc] using chooseTwoPos (n+2)
    omega

theorem quarticLarge (n : Nat) :
    3 + choose (n+4) 2 ≤ 2*(n+4) + choose (n+4) 4 := by
  induction n with
  | zero => decide
  | succ n ih =>
    change 3 + (choose (n+4) 1 + choose (n+4) 2) ≤
      2*(n+1+4) + (choose (n+4) 3 + choose (n+4) 4)
    rw [chooseOne]
    have hp := chooseThreeStep n
    omega

theorem quartic (n : Nat) :
    (if 2 ≤ n then 3 else if n = 1 then 2 else 0) + choose n 2 ≤
    2*n + choose n 4 := by
  cases n with
  | zero => decide
  | succ n =>
    cases n with
    | zero => decide
    | succ n =>
      cases n with
      | zero => decide
      | succ n =>
        cases n with
        | zero => decide
        | succ n =>
          have h := quarticLarge n
          simp only [show 2 ≤ n+4 by omega, if_true]
          exact h

theorem sharperExtra (n h : Nat) (hle : h ≤ n) :
    3*(n+h-4) ≤ 3*(n-4) +
      (if 4 ≤ n then 3*h else if n=3 then 2*h else 0) := by
  split <;> (try split) <;> omega

theorem dropOneLarge (other small : Nat) (ha : other ≤ small+1) :
    (if 3 ≤ other then 3 else if other = 2 then 2 else 0)
    ≤ (if 2 ≤ small then 3 else if small = 1 then 2 else 0) := by
  split <;> (try split) <;> (try split) <;> (try split) <;> omega

theorem rootThreshold :
    (24/25 : Rat)+(24/25 : Rat)^3/24 < 1 := by decide +kernel

theorem logBoundCertificate :
    (1 : Rat)+24/25+(24/25)^2/2+(24/25)^3/6 > 5/2 := by decide +kernel

end Erdos708.MixedHalf
