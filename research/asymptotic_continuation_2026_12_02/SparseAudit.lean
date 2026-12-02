import Std
import Lean

namespace Erdos708.SparseAudit

def hinge (x : Rat) : Rat := if 0 ≤ x - 1 then x - 1 else 0

def capBase (x : Rat) : Rat := if x ≤ 1 then x else 1

def capLoad (prices : List Rat) : Rat :=
  (prices.map capBase).sum

private theorem capBase_nonneg {x : Rat} (hx : 0 ≤ x) :
    0 ≤ capBase x := by
  unfold capBase
  split <;> grind

private theorem capBase_le (x : Rat) :
    capBase x ≤ x := by
  unfold capBase
  split <;> grind

private theorem capLoad_nonneg (prices : List Rat)
    (hp : ∀ x ∈ prices, 0 ≤ x) : 0 ≤ capLoad prices := by
  induction prices with
  | nil => rfl
  | cons x xs ih =>
    unfold capLoad at *
    simp only [List.map_cons, List.sum_cons]
    exact Rat.add_nonneg (capBase_nonneg (hp x (by simp)))
      (ih fun y hy => hp y (by simp [hy]))

private theorem capLoad_le_sum (prices : List Rat) : capLoad prices ≤ prices.sum := by
  induction prices with
  | nil => rfl
  | cons x xs ih =>
    unfold capLoad at *
    simp only [List.map_cons, List.sum_cons]
    have hc := capBase_le x
    grind

private theorem one_le_capLoad_of_clipping (prices : List Rat)
    (hp : ∀ x ∈ prices, 0 ≤ x) (hclip : capLoad prices < prices.sum) :
    1 ≤ capLoad prices := by
  induction prices with
  | nil => simp [capLoad] at hclip
  | cons x xs ih =>
    have hxs : ∀ y ∈ xs, 0 ≤ y := fun y hy => hp y (by simp [hy])
    have hNonneg := capLoad_nonneg xs hxs
    simp only [capLoad, List.map_cons, List.sum_cons] at hclip ⊢
    change capBase x + capLoad xs < x + xs.sum at hclip
    change 1 ≤ capBase x + capLoad xs
    by_cases hx : x ≤ 1
    · have hc : capBase x = x := if_pos hx
      rw [hc] at hclip ⊢
      have htail := ih hxs (by grind)
      have hpx := hp x (by simp)
      grind
    · have hc : capBase x = 1 := if_neg hx
      rw [hc]
      grind

/-- Clipping a base keeps its excess exactly when it changes the load. -/
theorem hinge_difference_after_cap (prices : List Rat)
    (hp : ∀ x ∈ prices, 0 ≤ x) :
    hinge prices.sum - hinge (capLoad prices) = prices.sum - capLoad prices := by
  have hle := capLoad_le_sum prices
  by_cases hh : capLoad prices < prices.sum
  · have h1 := one_le_capLoad_of_clipping prices hp hh
    have h2 : 1 ≤ prices.sum := Rat.le_trans h1 hle
    have h1' : 0 ≤ capLoad prices - 1 := by grind
    have h2' : 0 ≤ prices.sum - 1 := by grind
    simp only [hinge, if_pos h1', if_pos h2']
    grind
  · have heq : capLoad prices = prices.sum := by grind
    rw [heq]
    grind

/-- The three ranges used in the vanishing-density proof. -/
theorem split (t D L : Rat) :
    t ≤ D ∨ (D < t ∧ 4*t ≤ L) ∨ L < 4*t := by
  by_cases hd : t ≤ D
  · exact Or.inl hd
  · by_cases hl : 4*t ≤ L
    · exact Or.inr (Or.inl ⟨by grind, hl⟩)
    · exact Or.inr (Or.inr (by grind))

/-- The slow range has room for a bounded increase of the logarithmic
deficit when rows with an exceptional prime are peeled. -/
theorem slow_handoff (t t0 D K : Rat) (hD : K ≤ D) (ht : t ≤ D)
    (hpeel : t0 ≤ t + K) : t0 ≤ 2*D := by grind

/-- In the intermediate range, source peeling retains the wider
dual theorem's upper margin. -/
theorem intermediate_handoff (t t0 L K : Rat) (hL : 20*K ≤ L)
    (ht : 4*t ≤ L) (hpeel : t0 ≤ t + K) : 10*t0 ≤ 3*L := by grind

/-- Exponent comparison after taking logs: use FIVE_QUARTERS with
epsilon one twelfth, strictly inside its proven range. -/
theorem polynomial_handoff (t L : Rat) (ht : L < 4*t) :
    (5/4 + 1/12 : Rat) * (L - t) < L := by
  grind

/-- If the covered remainder and all restored rows share a budget,
two sites per peeled row preserve the same relative error. -/
theorem restore_budget (n n0 k b0 b : Nat) (hn : n0 ≤ n)
    (h0 : k*b0 ≤ 2*k*n0 + n)
    (h : b ≤ b0 + 2*(n-n0)) : k*b ≤ (2*k+1)*n := by
  have hh := Nat.mul_le_mul_left k h
  have hsub : n0 + (n-n0) = n := by omega
  simp only [Nat.mul_add, Nat.add_mul, Nat.one_mul] at hh ⊢
  calc
    k*b ≤ k*b0 + k*(2*(n-n0)) := hh
    _ ≤ 2*k*n0 + n + k*(2*(n-n0)) := Nat.add_le_add_right h0 _
    _ = (2*k)*n + n := by
      rw [← hsub]
      grind

#print axioms hinge_difference_after_cap
#print axioms split
#print axioms polynomial_handoff
#print axioms restore_budget

end Erdos708.SparseAudit
