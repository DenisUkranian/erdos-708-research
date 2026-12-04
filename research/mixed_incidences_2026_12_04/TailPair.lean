import Std
import Lean

namespace TailPair

def psum : List Rat → Rat
  | [] => 0
  | x :: xs => x + psum xs

def pair : List Rat → Rat
  | [] => 0
  | x :: xs => x * psum xs + pair xs

def squares : List Rat → Rat
  | [] => 0
  | x :: xs => x*x + squares xs

theorem square_sum (xs : List Rat) :
    psum xs * psum xs = squares xs + 2 * pair xs := by
  induction xs with
  | nil => cbv
  | cons x xs ih => simp only [psum,pair,squares]; grind

theorem square_cap (h : Rat) (xs : List Rat)
    (hb : ∀ x ∈ xs, 0 ≤ x ∧ x ≤ h) :
    squares xs ≤ h * psum xs := by
  induction xs with
  | nil => simp [squares,psum]
  | cons x xs ih =>
    have hx := hb x (by simp)
    have ht := ih (fun v hv => hb v (by simp [hv]))
    have hp := Rat.mul_nonneg hx.1 (show 0 ≤ h-x by grind)
    simp only [squares,psum]
    grind

theorem rest_square (h : Rat) (xs : List Rat)
    (hb : ∀ x ∈ xs, 0 ≤ x ∧ x ≤ h)
    (hh : 0 ≤ h) : psum xs * psum xs ≤ 2 * pair (h::xs) := by
  have hs : 0 ≤ psum xs := by
    induction xs with
    | nil => simp [psum]
    | cons x xs ih =>
      have hx := hb x (by simp)
      have ht := ih (fun v hv => hb v (by simp [hv]))
      simp only [psum]
      grind
  have hp := Rat.mul_nonneg hh hs
  have hq := square_cap h xs hb
  have hi := square_sum xs
  simp only [pair]
  grind

#print axioms rest_square
end TailPair
