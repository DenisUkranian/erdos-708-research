import Std
import Lean

/-!
# Ordered local comparison for prices in [2/3, 1]

The lists contain the *present* predecessors of one present label.
For the source all pairs of the list are jointly admissible with this label.
For the target the list comprises just the cheap predecessors, and `other`
is the total nonnegative load of the other predecessors. The evaluation of
the two local polynomials is independent of the ambient number of labels.
All prices and loads are rational.
-/
namespace Erdos708.OrderedTwoThirds

structure Price where
  val : Rat
  lower : 2 ≤ 3 * val
  upper : val ≤ 1

def load : List Price → Rat
  | [] => 0
  | a :: xs => a.val + load xs

def phi (threshold s : Rat) : Rat := max (s - threshold) 0

def increment (threshold s : Rat) (q : Price) : Rat :=
  phi threshold (s+q.val) - phi threshold s

def pairPrice (q a b : Price) : Rat := q.val + a.val + b.val - 2

def adjustment (q a b : Price) : Rat :=
  max (6 - 3*a.val - 3*b.val - 2*q.val) 0 / 6

def deduction (q a b : Price) : Rat := pairPrice q a b + adjustment q a b

def extra (q a b c : Price) : Rat :=
  2 * max (3 - a.val - b.val - c.val - q.val) 0

def extraStar (q a b : Price) : List Price → Rat
  | [] => 0
  | c::xs => extra q a b c + extraStar q a b xs

def extraPairs (q a : Price) : List Price → Rat
  | [] => 0
  | b::xs => extraStar q a b xs + extraPairs q a xs

def penalties (q a : Price) : List Price → Rat
  | [] => 0
  | b::xs => deduction q a b + penalties q a xs

def star (q a : Price) : List Price → Rat
  | [] => 0
  | b :: xs => pairPrice q a b + star q a xs

/-- Pair sum plus the positive correction over all predecessor triples. -/
def sourcePolynomial (q : Price) : List Price → Rat
  | [] => 0
  | a :: xs => star q a xs + extraPairs q a xs + sourcePolynomial q xs

def targetPolynomial (q : Price) : List Price → Rat
  | [] => 0
  | a :: xs => (q.val + a.val - 1) - penalties q a xs + targetPolynomial q xs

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

private theorem extraStarNonnegative (q a b : Price) (xs : List Price) :
    0 ≤ extraStar q a b xs := by
  induction xs with
  | nil => exact Rat.le_refl
  | cons c xs ih =>
    simp only [extraStar, extra]
    grind

private theorem extraPairsNonnegative (q a : Price) (xs : List Price) :
    0 ≤ extraPairs q a xs := by
  induction xs with
  | nil => exact Rat.le_refl
  | cons b xs ih =>
    have := extraStarNonnegative q a b xs
    simp only [extraPairs]
    grind

private theorem pairAdjustmentBound (q a b : Price) :
    6 - 3*a.val - 3*b.val - 2*q.val ≤ 6*adjustment q a b := by
  unfold adjustment
  grind

private theorem adjustmentNonnegative (q a b : Price) : 0 ≤ adjustment q a b := by
  unfold adjustment
  grind

private theorem penaltyThird (q a b : Price) :
    q.val+a.val-1 ≤ 3*deduction q a b := by
  have hq := q.lower; have ha := a.lower; have hb := b.lower
  have hadj := pairAdjustmentBound q a b
  unfold deduction pairPrice
  grind

private theorem penaltiesNonnegative (q a : Price) (xs : List Price) :
    0 ≤ penalties q a xs := by
  induction xs with
  | nil => exact Rat.le_refl
  | cons b xs ih =>
    have hp := pairNonnegative q a b
    have ha := adjustmentNonnegative q a b
    simp only [penalties, deduction]
    grind

private theorem sourceNonnegative (q : Price) (xs : List Price) :
    0 ≤ sourcePolynomial q xs := by
  induction xs with
  | nil => exact Rat.le_refl
  | cons a xs ih =>
    have := starNonnegative q a xs
    have := extraPairsNonnegative q a xs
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

/-- The local source polynomial of degree at most four majorizes the increment at threshold 2. -/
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
      simp only [load, sourcePolynomial, extraPairs, star, increment, phi]
      grind
    | cons b xs =>
      cases xs with
      | nil =>
        have := a.upper; have := b.upper; have := q.upper
        have := a.lower; have := b.lower; have := q.lower
        simp only [load, sourcePolynomial, extraPairs, extraStar, star, pairPrice, increment, phi]
        grind
      | cons c xs =>
        have bound := incrementLePrice 2 (load (a::b::c::xs)) q
        have ha := a.lower; have hb := b.lower; have hc := c.lower; have hq := q.lower
        have h1 := starNonnegative q a xs
        have h2 := starNonnegative q b xs
        have h3 := starNonnegative q c xs
        have h4 := sourceNonnegative q xs
        have e1 := extraPairsNonnegative q a xs
        have e2 := extraPairsNonnegative q b xs
        have e3 := extraPairsNonnegative q c xs
        have e4 := extraStarNonnegative q a b xs
        have e5 := extraStarNonnegative q a c xs
        have e6 := extraStarNonnegative q b c xs
        simp only [sourcePolynomial, extraPairs, extraStar, star, pairPrice, extra]
        grind

/-- For each added predecessor, any three old pair deductions together pay
for its entire singleton contribution. -/
private theorem targetStep (q a b c d : Price) (xs : List Price) :
    targetPolynomial q (a::b::c::d::xs) ≤ targetPolynomial q (b::c::d::xs) := by
  have hb := penaltyThird q a b
  have hc := penaltyThird q a c
  have hd := penaltyThird q a d
  have hn := penaltiesNonnegative q a xs
  change (q.val + a.val - 1) - penalties q a (b::c::d::xs) +
    targetPolynomial q (b::c::d::xs) ≤ targetPolynomial q (b::c::d::xs)
  simp only [penalties]
  grind

private theorem targetThreePlus (q a b c : Price) (xs : List Price) :
    targetPolynomial q (a::b::c::xs) ≤ q.val := by
  induction xs generalizing a b c with
  | nil =>
    have hab := pairAdjustmentBound q a b
    have hac := pairAdjustmentBound q a c
    have hbc := pairAdjustmentBound q b c
    simp only [targetPolynomial, penalties, deduction, pairPrice]
    grind
  | cons d xs ih =>
    have h := targetStep q a b c d xs
    have h' := ih b c d
    grind

private theorem targetTwoPlus (q a b : Price) (xs : List Price) :
    targetPolynomial q (a::b::xs) ≤ q.val := by
  cases xs with
  | nil =>
    have := adjustmentNonnegative q a b
    simp only [targetPolynomial, penalties, deduction, pairPrice]
    grind
  | cons c xs => exact targetThreePlus q a b c xs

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
      simp only [load, targetPolynomial, penalties, increment, phi]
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

end Erdos708.OrderedTwoThirds
