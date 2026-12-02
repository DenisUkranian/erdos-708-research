import Lean

set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

namespace Erdos708.MixedThirdUnit

def c2 (z : Nat) : Nat := z*(z-1)/2
def c3 (z : Nat) : Nat := z*(z-1)*(z-2)/6

def sourceExtra (z y k : Nat) : Nat :=
  (z+y+1+2*k-6)-(z+y+1-6)

theorem sourceBound (z y k : Nat) : sourceExtra z y k ≤ 2*k := by
  unfold sourceExtra
  omega

theorem targetExtra (n k : Nat) (hk : k ≤ n) :
    k * min 2 (n-1) ≤ (n+2*k-3)-(n-3) := by
  by_cases hn : n = 0
  · have h0 : k = 0 := by omega
    subst n
    subst k
    decide
  by_cases hn1 : n = 1
  · subst n
    simp
  by_cases hn2 : n = 2
  · subst n
    have hmin : min 2 (2-1) = 1 := by decide
    rw [hmin, Nat.mul_one]
    omega
  have hmin : min 2 (n-1) = 2 := Nat.min_eq_left (by omega)
  rw [hmin, Nat.mul_comm k 2]
  omega

def sourceOK (z y j v : Nat) : Bool :=
  let k := 1+j+v
  let d := sourceExtra z y k
  let c := y+2*(j+v)
  decide (10*d + 5*k*c2 z ≤ k*(10*z+3*c3 z) ∧
    11*d ≤ k*(3*c2 z+2*y+2*c) ∧
    5*d ≤ k*(c2 z+3*y+c) ∧
    5*d ≤ k*(c2 z+4*c))

theorem source_checks : (List.range 6).all (fun z =>
    (List.range (z+1)).all fun j =>
      (List.range 2).all fun y =>
        (List.range (y+1)).all fun v => sourceOK z y j v) = true := by decide

theorem target_checks : (List.range 8).all (fun z =>
    decide (3*z ≤ 3*min 2 z+c2 z ∧ 4*z ≤ 5*min 2 z+c2 z)) = true := by decide

def gridOK (i : Nat) : Bool :=
  let a := 1660+2*i
  let b := min (a+2) 3789
  let m := 3789-a
  let T₁ := 330*a*1000-55*b^2
  let T₂ := 264*a*1000-33*b^2
  let S₁ := 45*b^2+60*(694+m)*1000
  let S₂ := 33*b^2+(198*694+66*m)*1000
  let S₃ := 33*b^2+264*m*1000
  decide (min S₁ (min S₂ S₃) + 330000 < max T₁ T₂)

theorem grid : (List.range 1065).all gridOK = true := by decide

theorem log_two_bound :
    (2 : Rat) < 1+694/1000+(694/1000)^2/2+(694/1000)^3/6+
      (694/1000)^4/24+(694/1000)^5/120 := by cbv

theorem small_mass_coefficient : (1660 / 1000 : Rat) ≤ 5/3 := by cbv

#print axioms sourceBound
#print axioms targetExtra
#print axioms source_checks
#print axioms target_checks
#print axioms grid
#print axioms log_two_bound
#print axioms small_mass_coefficient

end Erdos708.MixedThirdUnit
