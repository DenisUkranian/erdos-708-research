import Std
import Lean

/-!
# Ordered local comparison for prices in [3/4, 1]

The lists contain the *present* predecessors of one present label.
For the source all pairs of the list are jointly admissible with this label.
For the target the list comprises just the cheap predecessors, and `other`
is the total nonnegative load of the other predecessors. The evaluation of
the two local polynomials is independent of the ambient number of labels.
All prices and loads are rational.
-/
namespace Erdos708.OrderedLocal

structure Price where
  val : Rat
  lower : 3 ≤ 4 * val
  upper : val ≤ 1

def load : List Price → Rat
  | [] => 0
  | a :: xs => a.val + load xs

def phi (threshold s : Rat) : Rat := max (s - threshold) 0

def increment (threshold s : Rat) (q : Price) : Rat :=
  phi threshold (s+q.val) - phi threshold s

def pairPrice (q a b : Price) : Rat := q.val + a.val + b.val - 2

def star (q a : Price) : List Price → Rat
  | [] => 0
  | b :: xs => pairPrice q a b + star q a xs

/-- Sum of pair coefficients over all unordered pairs of present predecessors. -/
def sourcePolynomial (q : Price) : List Price → Rat
  | [] => 0
  | a :: xs => star q a xs + sourcePolynomial q xs

def targetPolynomial (q : Price) : List Price → Rat
  | [] => 0
  | a :: xs => (q.val + a.val - 1) - star q a xs + targetPolynomial q xs

private theorem pairNonnegative (q a b : Price) : 0 ≤ pairPrice q a b := by
  have := q.lower; have := a.lower; have := b.lower
  unfold pairPrice
  grind

private theorem starNonnegative (q a : Price) (xs : List Price) : 0 ≤ star q a xs := by
  induction xs with
  | nil => exact Rat.le_refl
  | cons b xs ih =>
    have := pairNonnegative q a b
    simp only [star]
    grind

private theorem sourceNonnegative (q : Price) (xs : List Price) :
    0 ≤ sourcePolynomial q xs := by
  induction xs with
  | nil => exact Rat.le_refl
  | cons a xs ih =>
    have := starNonnegative q a xs
    simp only [sourcePolynomial]
    grind

private theorem loadNonnegative (xs : List Price) : 0 ≤ load xs := by
  induction xs with
  | nil => exact Rat.le_refl
  | cons a xs ih =>
    have := a.lower
    simp only [load]
    grind

private theorem incrementLePrice (threshold s : Rat) (q : Price) :
    increment threshold s q ≤ q.val := by
  have := q.lower
  unfold increment phi
  grind

/-- The local cubic source polynomial majorizes the increment at threshold 2. -/
theorem sourcePointwise (q : Price) (xs : List Price) :
    increment 2 (load xs) q ≤ sourcePolynomial q xs := by
  cases xs with
  | nil =>
    have := q.upper
    simp only [load, sourcePolynomial, increment, phi]
    grind
  | cons a xs =>
    cases xs with
    | nil =>
      have := a.upper; have := q.upper
      simp only [load, sourcePolynomial, star, increment, phi]
      grind
    | cons b xs =>
      cases xs with
      | nil =>
        have := a.upper; have := b.upper; have := q.upper
        have := a.lower; have := b.lower; have := q.lower
        simp only [load, sourcePolynomial, star, pairPrice, increment, phi]
        grind
      | cons c xs =>
        have bound := incrementLePrice 2 (load (a::b::c::xs)) q
        have ha := a.lower; have hb := b.lower; have hc := c.lower; have hq := q.lower
        have h1 := starNonnegative q a xs
        have h2 := starNonnegative q b xs
        have h3 := starNonnegative q c xs
        have h4 := sourceNonnegative q xs
        simp only [sourcePolynomial, star, pairPrice]
        grind

/-- Once two cheap predecessors are present, adding another cannot increase
the target polynomial. The first two pair deductions already pay for the
new singleton, and all remaining pair deductions are nonnegative. -/
private theorem targetStep (q a b c : Price) (xs : List Price) :
    targetPolynomial q (a::b::c::xs) ≤ targetPolynomial q (b::c::xs) := by
  have ha := a.lower; have hb := b.lower; have hc := c.lower; have hq := q.lower
  have h := starNonnegative q a xs
  change (q.val + a.val - 1) - star q a (b::c::xs) + targetPolynomial q (b::c::xs)
    ≤ targetPolynomial q (b::c::xs)
  simp only [star, pairPrice]
  grind

private theorem targetTwoPlus (q a b : Price) (xs : List Price) :
    targetPolynomial q (a::b::xs) ≤ q.val := by
  induction xs generalizing a b with
  | nil =>
    simp only [targetPolynomial, star, pairPrice]
    grind
  | cons c xs ih =>
    have h := targetStep q a b c xs
    have h' := ih b c
    grind

/-- The local linear-minus-quadratic target polynomial minorizes the increment
at threshold 1, even with an arbitrary nonnegative extra predecessor load. -/
theorem targetPointwise (q : Price) (cheap : List Price) (other : Rat) (hn : 0 ≤ other) :
    targetPolynomial q cheap ≤ increment 1 (load cheap + other) q := by
  cases cheap with
  | nil =>
    have := q.lower
    simp only [load, targetPolynomial, increment, phi]
    grind
  | cons a xs =>
    cases xs with
    | nil =>
      have := a.lower; have := a.upper; have := q.lower; have := q.upper
      simp only [load, targetPolynomial, star, increment, phi]
      grind
    | cons b xs =>
      have h := targetTwoPlus q a b xs
      have ha := a.lower; have hb := b.lower; have hq := q.lower
      have hrest := loadNonnegative xs
      have heq : increment 1 (load (a::b::xs) + other) q = q.val := by
        simp only [increment, phi, load]
        grind
      rw [heq]
      exact h

/-- Two individually cheap predecessors form a jointly admissible triple. -/
theorem cheapTripleCost (q a b : Rat) (ha : 2*a+q ≤ 1) (hb : 2*b+q ≤ 1) :
    a+b+q ≤ 1 := by grind

/-- At most one present predecessor of a source row can be individually
compatible but outside the cheap class. -/
theorem notTwoExpensive (q a b : Rat) (ha : 1 < 2*a+q) (hb : 1 < 2*b+q) :
    1 < a+b+q := by grind

theorem pairThird (q a b : Price) : q.val ≤ 3*pairPrice q a b := by
  have := q.lower; have := a.lower; have := b.lower
  unfold pairPrice
  grind

private theorem filteredLoadLe (p : Price → Bool) (xs : List Price) :
    load (xs.filter p) ≤ load xs := by
  induction xs with
  | nil => simp [load]
  | cons a xs ih =>
    by_cases h : p a = true
    · simp only [List.filter_cons, h, if_true, load]
      grind
    · have hv := a.lower
      simp only [List.filter_cons, h, load]
      grind

/-- The current head is the last present label in the original cost order. -/
def sourceTotal : List Price → Rat
  | [] => 0
  | q::xs => sourcePolynomial q xs + sourceTotal xs

/-- At each head, choose any sublist of the other present labels by a Boolean
predicate. In the application this marks the cheap predecessors. -/
def targetTotal (select : Price → List Price → Price → Bool) : List Price → Rat
  | [] => 0
  | q::xs => targetPolynomial q (xs.filter (select q xs)) + targetTotal select xs

theorem sourceOrdered (xs : List Price) : phi 2 (load xs) ≤ sourceTotal xs := by
  induction xs with
  | nil => simp only [load, sourceTotal, phi]; grind
  | cons q xs ih =>
    have h := sourcePointwise q xs
    unfold increment at h
    simp only [load, sourceTotal]
    have eq : q.val + load xs = load xs + q.val := by grind
    rw [eq]
    grind

theorem targetOrdered (select : Price → List Price → Price → Bool) (xs : List Price) :
    targetTotal select xs ≤ phi 1 (load xs) := by
  induction xs with
  | nil => simp only [load, targetTotal, phi]; grind
  | cons q xs ih =>
    let c := xs.filter (select q xs)
    have hc : load c ≤ load xs := filteredLoadLe _ _
    have hn : 0 ≤ load xs - load c := by grind
    have ht := targetPointwise q c (load xs - load c) hn
    have eq : load c + (load xs - load c) = load xs := by grind
    rw [eq] at ht
    unfold increment at ht
    change targetPolynomial q c + targetTotal select xs ≤ phi 1 (q.val + load xs)
    have eq' : q.val + load xs = load xs + q.val := by grind
    rw [eq']
    grind

end Erdos708.OrderedLocal
