import Std
import Lean

/-! Finite algebraic part of the sieve comparison. Prices are rational, sizes are
integers. `two a b` stores the largest and the second-largest size encountered.
`released` is the increase in the sum outside these two reserved items. -/
namespace Erdos708.TieredSpares

structure Item where
  size : Nat
  price : Rat
  nonnegative : 0 ≤ price

inductive Bank where
  | empty
  | one (a : Item)
  | two (a b : Item)

def Bank.mass : Bank → Rat
  | .empty => 0
  | .one a => a.price
  | .two a b => a.price + b.price

def Bank.below : Bank → Rat → Prop
  | .empty, _ => True
  | .one a, w => a.price ≤ w
  | .two a b, w => a.price ≤ w ∧ b.price ≤ w

def step : Bank → Item → Bank × Rat
  | .empty, x => (.one x, 0)
  | .one a, x => if a.size ≤ x.size then (.two x a, 0) else (.two a x, 0)
  | .two a b, x =>
    if a.size ≤ x.size then (.two x a, b.price)
    else if b.size ≤ x.size then (.two a x, b.price)
    else (.two a b, x.price)

theorem conserve (s : Bank) (x : Item) :
    (step s x).1.mass + (step s x).2 = s.mass + x.price := by
  cases s with
  | empty => simp only [step, Bank.mass]; grind
  | one a => by_cases ha : a.size ≤ x.size <;> simp [step, Bank.mass, ha] <;> grind
  | two a b =>
    by_cases ha : a.size ≤ x.size <;> by_cases hb : b.size ≤ x.size <;>
      simp [step, Bank.mass, ha, hb] <;> grind

theorem releaseBounds (s : Bank) (x : Item) (h : s.below x.price) :
    0 ≤ (step s x).2 ∧ (step s x).2 ≤ x.price := by
  have hx := x.nonnegative
  cases s with
  | empty => simp [step]; grind
  | one a => simp only [step]; split <;> simp <;> grind
  | two a b =>
    have hb := b.nonnegative
    simp only [Bank.below] at h
    by_cases ha : a.size ≤ x.size <;> by_cases hb' : b.size ≤ x.size <;>
      simp [step, ha, hb'] <;> grind

def hinge (h s : Rat) := max (s-h) 0

def charge (h s w : Rat) := hinge h (s+w)-hinge h s

def charges (h s : Rat) : List (Rat × Rat) → Rat
  | [] => 0
  | (w,d) :: tail => charge h s w + charges h (s+d) tail

def released : List (Rat × Rat) → Rat
  | [] => 0
  | (_,d) :: tail => d + released tail

/-- All ordinary steps can be charged at their full current price. The final
pivot is charged at full price without a subsequent reservation update. -/
theorem lastPivot (h s w : Rat) (steps : List (Rat × Rat))
    (hw : ∀ t ∈ steps, t.2 ≤ t.1) :
    hinge h (s + released steps + w) - hinge h s ≤
      charges h s steps + charge h (s + released steps) w := by
  induction steps generalizing s with
  | nil => simp [released, charges, charge, Rat.add_zero, Rat.zero_add]
  | cons t tail ih =>
    rcases t with ⟨v,d⟩
    have hd : d ≤ v := hw (v,d) (by simp)
    have ht : ∀ t ∈ tail, t.2 ≤ t.1 := fun t hmem => hw t (List.mem_cons_of_mem _ hmem)
    have hi := ih (s:=s+d) ht
    have hc : hinge h (s+d) ≤ hinge h (s+v) := by unfold hinge; grind
    simp only [charges, released]
    have eqn : s+(d+released tail) = s+d+released tail := by grind
    rw [eqn]
    unfold charge at *
    grind

/-- A counted source threshold is still crossed after deleting the two
reserved predecessors when their combined price is bounded by `reserve`. -/
theorem survivesTwo (s r₁ r₂ u reserve : Rat)
    (he : r₁+r₂ ≤ reserve) (hs : u+reserve < s+r₁+r₂) : u < s := by grind

/-- Exact cost left over from one charged pivot. -/
theorem retainedCost (h s w : Rat) (hw : 0 ≤ w) :
    w-charge h s w = min w (max (h-s) 0) := by
  unfold charge hinge
  grind

/-- Once the released load has saturated the threshold, every later
nonnegative price is paid in full by the hinge increment. -/
theorem saturated (h s w : Rat) (hs : h ≤ s) (hw : 0 ≤ w) :
    charge h s w = w := by
  unfold charge hinge
  grind

end Erdos708.TieredSpares
