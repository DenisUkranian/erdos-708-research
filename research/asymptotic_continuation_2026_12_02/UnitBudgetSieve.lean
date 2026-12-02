import Std

namespace Erdos708.UnitBudgetSieve

def sign (positive : Bool) : Int := if positive then 1 else -1

def floorSign (positive : Bool) : Int := if positive then 0 else -1

def exact (positive : Bool) : List Nat → Int
  | [] => sign positive
  | _ :: _ => 0

def lower (budget : Nat) (used : Nat) (positive : Bool) : List Nat → Int
  | [] => sign positive
  | x :: xs =>
      lower budget used positive xs +
      if budget < used + x + x then floorSign (!positive)
      else lower budget (used + x) (!positive) xs

def upper (budget : Nat) (used : Nat) (positive : Bool) : List Nat → Int
  | [] => sign positive
  | x :: xs =>
      upper budget used positive xs +
      if budget < used + x + x then -floorSign positive
      else upper budget (used + x) (!positive) xs

theorem exact_cons (positive : Bool) (x : Nat) (xs : List Nat) :
    exact positive (x :: xs) = exact positive xs + exact (!positive) xs := by
  cases positive <;> cases xs <;> simp [exact, sign]

theorem floor_error (positive : Bool) (xs : List Nat) :
    floorSign positive ≤ exact positive xs ∧ exact positive xs ≤ floorSign positive + 1 := by
  cases positive <;> cases xs <;> simp [exact, floorSign, sign]

theorem upper_complement (budget used : Nat) (positive : Bool) (xs : List Nat) :
    upper budget used positive xs = -lower budget used (!positive) xs := by
  induction xs generalizing used positive with
  | nil => cases positive <;> simp [lower, upper, sign]
  | cons x xs ih =>
    simp only [lower, upper]
    by_cases hi : budget < used + x + x
    · rw [if_pos hi, if_pos hi, ih]
      simp <;> omega
    · rw [if_neg hi, if_neg hi, ih, ih]
      simp <;> omega

theorem lower_bound (budget used : Nat) (positive : Bool) (xs : List Nat) :
    lower budget used positive xs ≤ exact positive xs := by
  induction xs generalizing used positive with
  | nil => simp [lower, exact]
  | cons x xs ih =>
    rw [lower, exact_cons]
    have h₁ := ih used positive
    by_cases hi : budget < used + x + x
    · rw [if_pos hi]
      have h₂ := (floor_error (!positive) xs).1
      omega
    · rw [if_neg hi]
      have h₂ := ih (used+x) (!positive)
      omega

theorem spare_exact (budget used spare : Nat) (positive : Bool) (xs : List Nat)
    (h : used + xs.sum + spare ≤ budget)
    (hcost : ∀ x ∈ xs, x ≤ spare) :
    lower budget used positive xs = exact positive xs := by
  induction xs generalizing used positive with
  | nil => rfl
  | cons x xs ih =>
    rw [List.sum_cons] at h
    have hx := hcost x (by simp)
    have hs : ∀ z ∈ xs, z ≤ spare := by
      intro z hz
      apply hcost z
      simp [hz]
    have hs₁ : used + xs.sum + spare ≤ budget := by omega
    have hs₂ : used + x + xs.sum + spare ≤ budget := by omega
    have hs₃ : ¬ budget < used + x + x := by omega
    rw [lower, exact_cons, if_neg hs₃, ih used positive hs₁ hs,
      ih (used+x) (!positive) hs₂ hs]

theorem lower_gap_on_fitting (budget used : Nat) (positive : Bool) (xs : List Nat)
    (h : used + xs.sum ≤ budget)
    (hsort : List.Pairwise (fun a b : Nat => b ≤ a) xs) :
    exact positive xs ≤ lower budget used positive xs + 1 := by
  induction xs generalizing used positive with
  | nil => simp [exact, lower] <;> omega
  | cons x xs ih =>
    rw [List.pairwise_cons] at hsort
    rw [List.sum_cons] at h
    have hs : used + xs.sum + x ≤ budget := by omega
    rw [lower, exact_cons, spare_exact budget used x positive xs hs hsort.1]
    by_cases hi : budget < used + x + x
    · rw [if_pos hi]
      have h₂ := (floor_error (!positive) xs).2
      omega
    · rw [if_neg hi]
      have hz : used + x + xs.sum ≤ budget := by omega
      have h₂ := ih (used+x) (!positive) hz hsort.2
      omega

/-- The upper sieve for the cap of a unit-price count is valid on every observed mask. -/
theorem unit_cap_universal (budget : Nat) (xs : List Nat) :
    (if xs.isEmpty then 0 else 1 : Int) ≤ 1 - lower budget 0 true xs := by
  have h := lower_bound budget 0 true xs
  cases xs <;> simp_all [lower, exact, sign] <;> omega

/-- On a fitting observed mask the extra upper-sieve cost fits one more unit. -/
theorem unit_cap_fitting (budget : Nat) (xs : List Nat)
    (h : xs.sum ≤ budget)
    (hsort : List.Pairwise (fun a b : Nat => b ≤ a) xs) :
    1 - lower budget 0 true xs ≤ min (Int.ofNat xs.length) 2 := by
  cases xs with
  | nil => simp [lower, sign] <;> omega
  | cons x xs =>
    cases xs with
    | nil =>
      simp [lower, sign, floorSign] <;> omega
    | cons y ys =>
      have hl := lower_gap_on_fitting budget 0 true (x :: y :: ys) (by omega) hsort
      simp only [exact] at hl
      have hr : (2 : Int) ≤ Int.ofNat (x :: y :: ys).length := by simp; omega
      rw [Int.min_eq_right hr]
      omega

#print axioms lower_bound
#print axioms lower_gap_on_fitting
#print axioms unit_cap_fitting

end Erdos708.UnitBudgetSieve
