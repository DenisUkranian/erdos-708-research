import Std
import Lean

namespace Erdos708.MixedIncidence

def lightSum : List Rat → Rat
  | [] => 0
  | x :: xs => x + lightSum xs

def lightPairs : List Rat → Rat
  | [] => 0
  | x :: xs => x * lightSum xs + lightPairs xs

def lightTriples : List Rat → Rat
  | [] => 0
  | x :: xs => x * lightPairs xs + lightTriples xs

/-- Two successive Bonferroni inequalities for light prices at most one half. -/
theorem light_bounds (xs : List Rat)
    (h : ∀ x ∈ xs, 0 ≤ x ∧ x ≤ 1/2) :
    0 ≤ lightSum xs ∧ 0 ≤ lightPairs xs ∧ 0 ≤ lightTriples xs ∧
      0 ≤ 1 - 2*lightSum xs + 4*lightPairs xs ∧
      0 ≤ 1 - lightSum xs + 4*lightTriples xs := by
  induction xs with
  | nil => cbv
  | cons x xs ih =>
    have hx := h x (by simp)
    obtain ⟨hs, hp, ht, htwo, hthree⟩ := ih (fun a ha => h a (by simp [ha]))
    have hcomp : 0 ≤ 1-2*x := by grind
    have hxsum := Rat.mul_nonneg hx.1 hs
    have hxpair := Rat.mul_nonneg hx.1 hp
    have h2 := Rat.mul_nonneg hcomp htwo
    have h3 := Rat.mul_nonneg hcomp hthree
    have h4 := Rat.mul_nonneg hx.1 htwo
    have h5 := Rat.mul_nonneg hx.1 ht
    simp only [lightSum, lightPairs, lightTriples]
    grind

theorem light_excess (xs : List Rat)
    (h : ∀ x ∈ xs, 0 ≤ x ∧ x ≤ 1/2) :
    max (lightSum xs-1) 0 ≤ 4*lightTriples xs := by
  obtain ⟨_, _, ht, _, hx⟩ := light_bounds xs h
  grind

/-- H and L are the two clipped class loads. The rational k is an integer
heavy count, encoded by the three cases needed for this estimate. -/
theorem mixed_incidence (k d H L : Rat) (xs : List Rat)
    (hcount : k = 0 ∨ k = 1 ∨ 2 ≤ k)
    (hd : 0 ≤ d) (hH : H ≤ k*d) (hL : L ≤ lightSum xs)
    (h : ∀ x ∈ xs, 0 ≤ x ∧ x ≤ 1/2) :
    max (min H (1+d) + min L (1+d) - (1+d)) 0 ≤
      (k*(k-1)/2)*lightSum xs + 4*k*lightTriples xs := by
  obtain ⟨hs, _, ht, _, hx⟩ := light_bounds xs h
  rcases hcount with hk | hk | hk
  · subst k
    grind
  · subst k
    grind
  · have h1 := Rat.mul_nonneg (show 0 ≤ k-2 by grind) (show 0 ≤ k+1 by grind)
    have h2 := Rat.mul_nonneg (show 0 ≤ k*(k-1)/2-1 by grind) hs
    have h3 := Rat.mul_nonneg (show 0 ≤ k by grind) ht
    grind

#print axioms light_excess
#print axioms mixed_incidence
end Erdos708.MixedIncidence
