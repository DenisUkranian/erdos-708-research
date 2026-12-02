import Std

namespace Erdos708.TailObstruction

abbrev Law := List (Nat × Nat × Nat × Nat)

/-- Each row records counts in the three classes and an integer mass.
Conditionally on the counts, the subsets in each class are uniform. -/
def source : Law := [
  (0,2,0,30), (0,4,0,15), (1,0,1,30), (3,0,0,100), (5,0,0,30)]

def target : Law := [
  (0,0,0,2), (0,1,1,15), (0,3,0,30), (0,5,0,3),
  (2,0,0,60), (2,0,1,15), (4,0,0,75), (6,0,0,5)]

def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n+1, k+1 => choose n k + choose n (k+1)

def weightedSum (p : Law) (f : Nat → Nat → Nat → Nat) : Nat :=
  (p.map fun (a,b,c,m) => m * f a b c).sum

def moment (p : Law) (i j k : Nat) : Nat :=
  weightedSum p fun a b c => choose a i * choose b j * choose c k

def cost (a b c : Nat) := 17*a + 21*b + 82*c
def price (a b c : Nat) := a + b + c

theorem masses :
    weightedSum source (fun _ _ _ => 1) = 205 ∧
    weightedSum target (fun _ _ _ => 1) = 205 := by decide

theorem legalCounts :
    (source ++ target).all (fun (a,b,c,_) => a ≤ 6 && b ≤ 5 && c ≤ 1) = true := by
  decide

theorem support :
    source.all (fun (a,b,c,_) => cost a b c ≤ 100) = true := by
  decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem allAdmissibleMoments :
    ∀ i : Fin 7, ∀ j : Fin 6, ∀ k : Fin 2, cost i.val j.val k.val ≤ 100 →
      moment source i.val j.val k.val = moment target i.val j.val k.val := by
  decide

theorem tailGap :
    weightedSum source (fun a b c => if price a b c > 1 then 1 else 0) = 205 ∧
    weightedSum target (fun a b c => if price a b c > 0 then 1 else 0) = 203 := by
  decide

/-- This obstruction to a stronger tail comparison does not violate the
    ordinary two-threshold hinge inequality. -/
theorem ordinaryHingeComparison :
    weightedSum source (fun a b c => price a b c - 2) = 220 ∧
    weightedSum target (fun a b c => price a b c - 1) = 427 := by
  decide

/-- In particular, the moments in this obstruction are not factorizable. -/
theorem notFactorized :
    moment source 2 0 0 * 205 * 36 ≠
      (moment source 1 0 0)^2 * 15 := by
  decide

#print axioms allAdmissibleMoments
#print axioms tailGap

end Erdos708.TailObstruction
