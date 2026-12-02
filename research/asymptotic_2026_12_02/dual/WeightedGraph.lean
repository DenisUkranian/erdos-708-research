import Std
import Lean

namespace Erdos708.WeightedGraph

def pair (u : List Rat) : Rat :=
  match u with
  | [] => 0
  | x :: xs => x * xs.sum + pair xs

def triple (u : List Rat) : Rat :=
  match u with
  | [] => 0
  | x :: xs => x * pair xs + triple xs

def squares (u : List Rat) : Rat := (u.map fun x => x*x).sum
def cubes (u : List Rat) : Rat := (u.map fun x => x*x*x).sum

theorem pair_identity (u : List Rat) :
    2*pair u = u.sum*u.sum-squares u := by
  induction u with
  | nil => simp [pair,squares] <;> grind
  | cons x xs ih =>
    simp only [pair,squares,List.sum_cons,List.map_cons] at *
    grind

theorem triple_identity (u : List Rat) :
    6*triple u = u.sum*u.sum*u.sum-3*u.sum*squares u+2*cubes u := by
  induction u with
  | nil => simp [triple,squares,cubes] <;> grind
  | cons x xs ih =>
    have hq := pair_identity xs
    simp only [triple,squares,cubes,List.sum_cons,List.map_cons] at *
    grind

theorem square_mass (u : List Rat)
    (h : ∀ x ∈ u, 0 ≤ x ∧ x ≤ 1/10) :
    squares u ≤ u.sum/10 := by
  induction u with
  | nil => simp [squares, Rat.div_def]
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht : ∀ z ∈ xs, 0 ≤ z ∧ z ≤ 1/10 := fun z hz => h z (by simp [hz])
    have hle := ih ht
    have hxx := Rat.mul_le_mul_of_nonneg_left hx.2 hx.1
    simp only [squares,List.map_cons,List.sum_cons] at *
    grind

theorem cube_mass_nonnegative (u : List Rat)
    (h : ∀ x ∈ u, 0 ≤ x) : 0 ≤ cubes u := by
  induction u with
  | nil => simp [cubes]
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht : ∀ z ∈ xs, 0 ≤ z := fun z hz => h z (by simp [hz])
    have hle := ih ht
    have hxx := Rat.mul_nonneg (Rat.mul_nonneg hx hx) hx
    simp only [cubes,List.map_cons,List.sum_cons] at *
    grind

/-- At large total marking intensity, the distinct triple sum controls
    the square, so there are no diagonal errors in the tail estimate. -/
theorem weighted_triple_tail (u : List Rat)
    (h : ∀ x ∈ u, 0 ≤ x ∧ x ≤ 1/10) (hlarge : 1 ≤ u.sum) :
    u.sum*u.sum ≤ 12*triple u := by
  have hs := square_mass u h
  have hc := cube_mass_nonnegative u (fun x hx => (h x hx).1)
  have ht := triple_identity u
  have h₁ := Rat.mul_le_mul_of_nonneg_left hs (show 0 ≤ u.sum by grind)
  have hSq := Rat.mul_nonneg (show 0 ≤ u.sum by grind) (show 0 ≤ u.sum by grind)
  have h₂ := Rat.mul_le_mul_of_nonneg_right hlarge hSq
  grind

def noMark (u : List Rat) : Rat :=
  match u with
  | [] => 1
  | x :: xs => (1-x)*noMark xs

theorem no_mark_nonnegative (u : List Rat) (h : ∀ x ∈ u, x ≤ 1) :
    0 ≤ noMark u := by
  induction u with
  | nil => simp [noMark]; decide
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht : ∀ z ∈ xs, z ≤ 1 := fun z hz => h z (by simp [hz])
    exact Rat.mul_nonneg (by grind) (ih ht)

theorem intensity_nonnegative (u : List Rat) (h : ∀ x ∈ u, 0 ≤ x) :
    0 ≤ u.sum := by
  induction u with
  | nil => simp
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht : ∀ z ∈ xs, 0 ≤ z := fun z hz => h z (by simp [hz])
    exact Rat.add_nonneg hx (ih ht)

theorem no_mark_bound (u : List Rat)
    (h : ∀ x ∈ u, 0 ≤ x ∧ x ≤ 1) : noMark u*(1+u.sum) ≤ 1 := by
  induction u with
  | nil => simp [noMark, Rat.add_zero, Rat.mul_one]
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht : ∀ z ∈ xs, 0 ≤ z ∧ z ≤ 1 := fun z hz => h z (by simp [hz])
    have hp := no_mark_nonnegative xs (fun z hz => (ht z hz).2)
    have hs := intensity_nonnegative xs (fun z hz => (ht z hz).1)
    have hu := ih ht
    have hprod := Rat.mul_nonneg hx.1 (Rat.add_nonneg hx.1 hs)
    have hmono := Rat.mul_le_mul_of_nonneg_right
      (show (1-x)*(1+(x+xs.sum)) ≤ 1+xs.sum by grind) hp
    simp only [noMark, List.sum_cons]
    grind

theorem mark_at_least_half_intensity (u : List Rat)
    (h : ∀ x ∈ u, 0 ≤ x ∧ x ≤ 1) (hsmall : u.sum ≤ 1) :
    u.sum/2 ≤ 1-noMark u := by
  have hs := intensity_nonnegative u (fun x hx => (h x hx).1)
  have hsum := no_mark_bound u h
  have hprod := Rat.mul_nonneg hs (show 0 ≤ 1-u.sum by grind)
  have h₁ : (u.sum/2)*(1+u.sum) ≤ u.sum := by grind
  have h₂ : u.sum ≤ (1-noMark u)*(1+u.sum) := by grind
  exact Rat.le_of_mul_le_mul_right (Rat.le_trans h₁ h₂) (by grind)

theorem exact_budget_constants :
    (4 : Rat)*(1+1/62500)*(1/625+1/25)<1/4 ∧
    (201/100 : Rat)^3*(1/625)/6 + 1/100 + 1/5 < 1/4 := by cbv

#print axioms weighted_triple_tail
#print axioms mark_at_least_half_intensity
#print axioms exact_budget_constants
end Erdos708.WeightedGraph
