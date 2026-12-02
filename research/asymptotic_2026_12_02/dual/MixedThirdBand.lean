import Lean

namespace Erdos708.MixedThirdBand

def D : Nat := 25000

def upperSource (z y k e : Nat) : Nat :=
  let n := z+y+1
  let scaledBase := D*n+(n-k)
  e*D*k-2*(6*D-scaledBase)

def smallCases (z y j v : Nat) : Bool :=
  let k := 1+j+v
  decide (upperSource z y k 3 ≤ D*k*z*y ∧
    upperSource z y k 4 ≤ 2*D*k*z)

theorem small_rows : (List.range 2).all (fun z =>
    (List.range (z+1)).all fun j =>
      (List.range 2).all fun y =>
        (List.range (y+1)).all fun v => smallCases z y j v) = true := by decide

theorem epsilon_fits :
    (4/25000 : Rat) < 1/5000 ∧
    (2/5 : Rat)*(3/10+2/25000) < (1-6932/10000)/2 ∧
    (8/5 : Rat)/20+2/25000 < 1/12 := by cbv

def pos (x : Rat) := max x 0

theorem insertion_mono (x y r : Rat) (hxy : x ≤ y) (hr : 0 ≤ r) :
    pos (x+r)-pos x ≤ pos (y+r)-pos y := by
  unfold pos
  grind

#print axioms small_rows
#print axioms epsilon_fits
#print axioms insertion_mono

end Erdos708.MixedThirdBand
