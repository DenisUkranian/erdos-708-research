import Std
import Lean

namespace Erdos708.TieredLayer

/-- x and y are the source frequencies of at least two and at least three
distinct primes above a price level. The bounds use the second and third
factorial moments at that same level. -/
theorem level_bounds (x y r m : Rat)
    (hy : 0 ≤ y) (hx : x ≤ r) (hyx : y ≤ x)
    (pair : x + 2*y ≤ m*m/2) (triple : y ≤ m*m*m/6) :
    x+y ≤ m*m/2 ∧ x+y ≤ r/2+m*m/4 ∧
    x+y ≤ r+m*m*m/6 ∧ x+y ≤ 2*r := by grind

/-- Cleared-denominator count tests for a single integer row. -/
theorem count_tests (k : Nat) :
    (if 2 ≤ k then 2 else 0)+(if 3 ≤ k then 4 else 0) ≤ k*(k-1) ∧
    (if 3 ≤ k then 6 else 0) ≤ k*(k-1)*(k-2) := by
  cases k with
  | zero => decide
  | succ k => cases k with
    | zero => decide
    | succ k => cases k with
      | zero => decide
      | succ k =>
        simp only [Nat.succ_sub_one]
        have h : 2 ≤ k+2 := by omega
        have h₁ : 3 ≤ k+3 := by omega
        have h₂ : 1 ≤ k+1 := by omega
        have p := Nat.mul_le_mul h₁ h
        have q := Nat.mul_le_mul p h₂
        simp only [show 2 ≤ k.succ.succ.succ by omega, show 3 ≤ k.succ.succ.succ by omega, if_true]
        exact ⟨p,q⟩

theorem two_price_endpoint (b : Rat) (hc : b ≤ 1) :
    9*b ≤ 5+4*b*b := by
  have h := Rat.mul_nonneg (show 0 ≤ 1-b by grind) (show 0 ≤ 5-4*b by grind)
  grind

theorem three_price_endpoint (b : Rat) (hb : 0 ≤ b) :
    18*b ≤ 5+12*b*b+8*b*b*b := by
  have s : 0 ≤ (2*b-1)*(2*b-1) := by
    by_cases h : 0 ≤ 2*b-1
    · exact Rat.mul_nonneg h h
    · have p := Rat.mul_nonneg (show 0 ≤ 1-2*b by grind) (show 0 ≤ 1-2*b by grind)
      grind
  have h := Rat.mul_nonneg s (show 0 ≤ 2*b+5 by grind)
  grind

private theorem radius_bound (r : Rat) (hs : 256*r*r ≤ 3) :
    r ≤ 13/120 := by
  by_cases h : r ≤ 13/120
  · exact h
  · have p := Rat.mul_nonneg (show 0 ≤ r-13/120 by grind) (show 0 ≤ r+13/120 by grind)
    grind

private def g (m : Rat) : Rat := m/4-m*m*m/6

private theorem g_mid (m : Rat) (h : 2/3 ≤ m) (k : m ≤ 5/7) :
    13/120 ≤ g m := by
  have p := Rat.mul_nonneg (show 0 ≤ 5/7-m by grind) (show 0 ≤ 5/7+m by grind)
  have q := Rat.mul_nonneg (show 0 ≤ m by grind) (show 0 ≤ (5/7)*(5/7)-m*m by grind)
  unfold g
  grind

private theorem g_decreases (u v : Rat) (h : 5/7 ≤ u) (k : u ≤ v) :
    g v ≤ g u := by
  have p := Rat.mul_nonneg (show 0 ≤ u-5/7 by grind) (show 0 ≤ u+5/7 by grind)
  have q := Rat.mul_nonneg (show 0 ≤ v-u by grind) (show 0 ≤ v+u by grind)
  have s := Rat.mul_nonneg (show 0 ≤ v-u by grind) (show 0 ≤ u by grind)
  have t := Rat.mul_nonneg (show 0 ≤ v-u by grind) (show 0 ≤ v*v+u*v+u*u-3/2 by grind)
  unfold g
  grind

/-- The rational hypothesis on r means r ≤ sqrt(3)/16; the conclusion holds
for the level-set envelope at every nonnegative reciprocal mass m. -/
theorem family_bound (x y r m : Rat)
    (hr : 0 ≤ r) (hs : 256*r*r ≤ 3) (hm : 0 ≤ m)
    (hy : 0 ≤ y) (hx : x ≤ r) (hyx : y ≤ x)
    (pair : x+2*y ≤ m*m/2) (triple : y ≤ m*m*m/6) : x+y ≤ m/4 := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := level_bounds x y r m hy hx hyx pair triple
  have rmax := radius_bound r hs
  by_cases h : m ≤ 1/2
  · have p := Rat.mul_nonneg hm (show 0 ≤ 1/2-m by grind)
    grind
  by_cases k : m ≤ 2/3
  · have p := Rat.mul_nonneg (show 0 ≤ m-1/3 by grind) (show 0 ≤ 2/3-m by grind)
    grind
  by_cases l : m ≤ 5/7
  · have p := g_mid m (by grind) l
    unfold g at p
    grind
  by_cases n : 8*r ≤ m
  · grind
  have p := g_decreases m (8*r) (by grind) (by grind)
  have q := Rat.mul_nonneg hr (show 0 ≤ 3-256*r*r by grind)
  unfold g at p
  grind

/-- Arithmetic improvement once the third-moment reserve from the prime
size split has been supplied in the short critical mass interval. -/
theorem arithmetic_family_bound (x y r m : Rat)
    (hr : r ≤ 68/625) (hm : 0 ≤ m)
    (hy : 0 ≤ y) (hx : x ≤ r) (hyx : y ≤ x)
    (pair : x+2*y ≤ m*m/2) (triple : y ≤ m*m*m/6)
    (reserve : 21/25 ≤ m → m ≤ 544/625 → y ≤ m*m*m/6-57/50000) :
    x+y ≤ m/4 := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := level_bounds x y r m hy hx hyx pair triple
  by_cases h : m ≤ 1/2
  · have p := Rat.mul_nonneg hm (show 0 ≤ 1/2-m by grind)
    grind
  by_cases k : m ≤ 2/3
  · have p := Rat.mul_nonneg (show 0 ≤ m-1/3 by grind) (show 0 ≤ 2/3-m by grind)
    grind
  by_cases l : m ≤ 5/7
  · -- Keep the actual bound on this intermediate interval.
    have p₁ := Rat.mul_nonneg (show 0 ≤ 5/7-m by grind) (show 0 ≤ 5/7+m by grind)
    have p₂ := Rat.mul_nonneg hm (show 0 ≤ (5/7)*(5/7)-m*m by grind)
    grind
  by_cases n : m ≤ 21/25
  · have p := g_decreases m (21/25) (by grind) n
    unfold g at p
    grind
  by_cases q : m ≤ 544/625
  · have p := g_decreases m (544/625) (by grind) q
    have hres := reserve (by grind) q
    unfold g at p
    grind
  · grind

theorem arithmetic_constants :
    (57/50000 : Rat) < (19/100)^3/6 ∧
    (57/50000 : Rat) < (9/25)^4*(1-9/25)/8 ∧
    (544/625 : Rat)^3/6-68/625 < 57/50000 := by cbv

#print axioms arithmetic_family_bound
#print axioms arithmetic_constants
#print axioms count_tests
#print axioms level_bounds
#print axioms two_price_endpoint
#print axioms three_price_endpoint
#print axioms family_bound
end Erdos708.TieredLayer
