import Std
import Lean

namespace Erdos708.MixedCoreCap

theorem cap_vertices (k : Nat) :
    (if k = 0 then 0 else 2*k) ≤ 2 + k*(k-1) ∧
    4*k ≤ 6 + k*(k-1) ∧
    6*k ≤ 12 + k*(k-1) := by
  by_cases h : 7 ≤ k
  · have hh : 6 ≤ k-1 := by omega
    have hm : 6*k ≤ (k-1)*k := Nat.mul_le_mul_right k hh
    rw [Nat.mul_comm (k-1) k] at hm
    have hz : k ≠ 0 := by omega
    rw [if_neg hz]
    omega
  · have hs : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 := by omega
    rcases hs with h | h | h | h | h | h | h <;> subst k <;> decide

theorem cap_small (d : Rat) (hd : 0 ≤ d) :
    (1-d)*(1+d/2)^2 ≤ 1 := by
  have hd2 := Rat.mul_nonneg hd hd
  have hd3 := Rat.mul_nonneg hd hd2
  grind

theorem cap_large (d : Rat) (hd : 0 ≤ d) (hd' : d ≤ 1) :
    ((2-d)/3)*(1+d/2)^2 ≤ 1 := by
  have hd2 := Rat.mul_nonneg hd hd
  have hd3 := Rat.mul_nonneg hd hd2
  grind

theorem normalized_room :
    (317/250 : Rat)/(1-1/800) < 127/100 ∧
    (0 : Rat) < 3-317/250 ∧ (3-317/250 : Rat)^2 < 3 := by
  decide +kernel

#print axioms cap_vertices
#print axioms cap_small
#print axioms cap_large
#print axioms normalized_room

end Erdos708.MixedCoreCap
