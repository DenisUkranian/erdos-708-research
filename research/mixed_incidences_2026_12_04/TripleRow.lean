import Std
import Lean

namespace Erdos708.TripleRow

def total : List Rat → Rat
  | [] => 0
  | x :: xs => x + total xs

def pair : List Rat → Rat
  | [] => 0
  | x :: xs => x * total xs + pair xs

def triple : List Rat → Rat
  | [] => 0
  | x :: xs => x * pair xs + triple xs

def capped (h : Rat) (xs : List Rat) : Prop :=
  ∀ x ∈ xs, 0 ≤ x ∧ x ≤ h

theorem tail_capped {h x : Rat} {xs : List Rat} (hb : capped h (x :: xs)) : capped h xs :=
  fun v hv => hb v (by simp [hv])

theorem positive_moments (h : Rat) (xs : List Rat) (hb : capped h xs) :
    0 ≤ total xs ∧ 0 ≤ pair xs ∧ 0 ≤ triple xs := by
  induction xs with
  | nil => simp [total, pair, triple]
  | cons x xs ih =>
    have H := ih (tail_capped hb)
    have X := hb x (by simp)
    have A := Rat.mul_nonneg X.1 H.1
    have B := Rat.mul_nonneg X.1 H.2.1
    simp only [total, pair, triple]
    grind

theorem square_bound (h : Rat) (xs : List Rat) (hb : capped h xs) :
    total xs * total xs ≤ h * total xs + 2 * pair xs := by
  induction xs with
  | nil => simp [total, pair]; grind
  | cons x xs ih =>
    have X := hb x (by simp)
    have P := Rat.mul_nonneg X.1 (show 0 ≤ h - x by grind)
    have T := ih (tail_capped hb)
    simp only [total, pair]
    grind

theorem sum_pair (h : Rat) (xs : List Rat) (hb : capped h xs) :
    total xs * pair xs ≤ 2 * h * pair xs + 3 * triple xs := by
  induction xs with
  | nil => simp [total, pair, triple]; grind
  | cons x xs ih =>
    have X := hb x (by simp)
    have H := tail_capped hb
    have N := (positive_moments h xs H).1
    have S := square_bound h xs H
    have T := ih H
    have P := Rat.mul_nonneg X.1 (show 0 ≤ h * total xs + 2 * pair xs - total xs * total xs by grind)
    have Q := Rat.mul_nonneg (Rat.mul_nonneg X.1 N) (show 0 ≤ h - x by grind)
    simp only [total, pair, triple]
    grind

theorem cubic_bound (h : Rat) (xs : List Rat) (hb : capped h xs) (hh : 0 ≤ h) :
    total xs * (total xs * total xs - pair (h :: xs)) ≤ 3 * triple (h :: xs) := by
  have H := positive_moments h xs hb
  have T := sum_pair h xs hb
  have S := square_bound h xs hb
  have P := Rat.mul_nonneg H.1 (show 0 ≤ h * total xs + 2 * pair xs - total xs * total xs by grind)
  have Q := Rat.mul_nonneg hh H.2.1
  simp only [pair, triple]
  grind

theorem square_nonneg (x : Rat) : 0 ≤ x * x := by
  by_cases hp : 0 ≤ x
  · exact Rat.mul_nonneg hp hp
  · have p := Rat.mul_nonneg (show 0 ≤ -x by grind) (show 0 ≤ -x by grind)
    grind

/-- Cleared-denominator form of the bound with an arbitrary scale u. -/
theorem scaled_scalar (u r p t : Rat)
    (hu : 0 ≤ u) (hr : 0 ≤ r) (ht : 0 ≤ t)
    (hp : r*r ≤ 2*p) (hc : r*(r*r-p) ≤ 3*t) :
    6*u*u*r ≤ 3*u*u*u + 3*u*p + 10*t := by
  have S := Rat.mul_nonneg hu (square_nonneg (r-u))
  by_cases h : 10*r ≤ 9*u
  · have P := Rat.mul_nonneg (show 0 ≤ 9*u-10*r by grind) (show 0 ≤ 2*p-r*r by grind)
    have A := Rat.mul_nonneg (square_nonneg (r-5*u/6)) (show 0 ≤ r+5*u/3 by grind)
    have B := Rat.mul_nonneg hu (square_nonneg (3*(r-5*u/6)-u/36))
    have C := Rat.mul_nonneg hu (square_nonneg u)
    grind
  · by_cases g : r*r ≤ p
    · have D := Rat.mul_nonneg hu (show 0 ≤ p-r*r by grind)
      grind
    · have D := Rat.mul_nonneg (show 0 ≤ 10*r-9*u by grind) (show 0 ≤ r*r-p by grind)
      grind

theorem scaled_row (h u : Rat) (xs : List Rat) (hu : 0 ≤ u) (hb : capped h xs) (hh : 0 ≤ h) :
    6*u*u*total xs ≤ 3*u*u*u + 3*u*pair (h :: xs) + 10*triple (h :: xs) := by
  have H := positive_moments h xs hb
  have C := cubic_bound h xs hb hh
  have T := Rat.mul_nonneg hh H.2.1
  have S := square_bound h xs hb
  have P := Rat.mul_nonneg hh H.1
  apply scaled_scalar _ _ _ _ hu H.1
  · simp only [triple]
    grind
  · simp only [pair]
    grind
  · exact C

/-- The price h is a maximum on the row. The list xs contains all remaining prices. -/
theorem row_certificate (h : Rat) (xs : List Rat) (hb : capped h xs) (hh : 0 ≤ h) :
    total xs ≤ 1/2 + pair (h :: xs)/2 + (5/3)*triple (h :: xs) := by
  have C := scaled_row h 1 xs (by decide) hb hh
  grind

#print axioms scaled_row
#print axioms cubic_bound
#print axioms row_certificate
end Erdos708.TripleRow
