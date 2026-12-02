import Std
import Lean

namespace Erdos708.CoupledPrices

def pos (x : Rat) := max 0 x

theorem mixed_pair_exact (heavy light : Rat) :
    pos (2*heavy-1+2*light-1)/2 = pos (heavy+light-1) := by
  unfold pos
  grind

theorem hinge_trim (x extra : Rat) (h : 0 ≤ extra) :
    pos (x+extra-1)-pos (x-1) ≤ extra := by
  unfold pos
  grind

theorem high_pair_saturation (heavy heavy' rest : Rat)
    (h : (1 : Rat)/2 ≤ heavy) (h' : (1 : Rat)/2 ≤ heavy') (hr : 0 ≤ rest) :
    pos (heavy+heavy'+rest-1) = heavy+heavy'+rest-1 := by
  unfold pos
  grind

def u : Rat := 13/10
def t : Rat := 59/100
def p : Rat := (u^3-1)/3-(u^2-1)/2
def r : Rat := t^2/2-t^3/3

theorem unit_reserve_constants :
    u-u^2/6 > 1+1/60 ∧ r-p > 1/60 ∧ t < 1-811/2000 := by cbv

theorem half_count_quadratic (k : Int) (hk : 0 ≤ k) :
    6 * max 0 (k-2) ≤ k*(k-1) := by
  by_cases h : k ≤ 1
  · have hh : k = 0 ∨ k = 1 := by omega
    rcases hh with h0 | h1
    · simp [h0] <;> omega
    · simp [h1] <;> omega
  · have h2 : 0 ≤ k-2 := by omega
    rw [show max 0 (k-2) = k-2 by omega]
    by_cases h3 : k ≤ 3
    · have h33 : 0 ≤ -(k-3) := by omega
      have h44 : 0 ≤ -(k-4) := by omega
      have hh := Int.mul_nonneg h33 h44
      grind
    · have h33 : 0 ≤ k-3 := by omega
      have h44 : 0 ≤ k-4 := by omega
      have hh := Int.mul_nonneg h33 h44
      grind

theorem scale_hinge (b x : Rat) (hb : 0 ≤ b) :
    b*pos x = pos (b*x) := by
  by_cases hx : 0 ≤ x
  · have := Rat.mul_nonneg hb hx
    unfold pos
    grind
  · have hx' : 0 ≤ -x := by grind
    have := Rat.mul_nonneg hb hx'
    unfold pos
    grind

#print axioms mixed_pair_exact
#print axioms hinge_trim
#print axioms high_pair_saturation
#print axioms unit_reserve_constants
#print axioms half_count_quadratic
#print axioms scale_hinge
end Erdos708.CoupledPrices
