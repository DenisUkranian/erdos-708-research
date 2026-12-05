import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic

namespace Erdos708.LighterBin

/-- The smaller bin has the square of its mass bounded by the mass of both bins. -/
theorem lighterSquare {small large : ℕ} (h : small ≤ large) :
    small * small ≤ small * large := Nat.mul_le_mul_left small h

/-- A lighter bin has an extra lower bound on quotient lengths in its primary
candidate lists when the head is large. -/
theorem primaryRoom {d q u H M : ℕ} (hq : H ≤ q)
    (h : d * ((q*u)*(q*u)) ≤ M) :
    (d*q) * (H * (u*u)) ≤ M := by
  calc
    _ ≤ (d*q) * (q * (u*u)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hq)
    _ = d * ((q*u)*(q*u)) := by ring
    _ ≤ M := h

/-- The backup lists omit the head, so the same bound has two large factors. -/
theorem backupRoom {d q u H M : ℕ} (hq : H ≤ q)
    (h : d * ((q*u)*(q*u)) ≤ M) :
    d * ((H*H) * (u*u)) ≤ M := by
  calc
    _ ≤ d * ((q*q) * (u*u)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul hq hq))
    _ = d * ((q*u)*(q*u)) := by ring
    _ ≤ M := h

/-- The individual square bounds also control the lcm for the intersection
of two candidate lists. -/
theorem overlapRoom {d u v H M : ℕ}
    (pu : 0 < u) (pv : 0 < v)
    (hu : d * (H * (u*u)) ≤ M) (hv : d * (H * (v*v)) ≤ M) :
    d * (H * u.lcm v) ≤ M := by
  have h := Nat.lcm_le_mul (m := u) (n := v) pu pv
  refine (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h)).trans ?_
  rcases le_total u v with h' | h'
  · exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h'))).trans hv
  · exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h'))).trans hu

#print axioms lighterSquare
#print axioms primaryRoom
#print axioms backupRoom
#print axioms overlapRoom
end Erdos708.LighterBin
