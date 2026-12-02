import Std

/-!
# Failure of the largest-cost deletion comparison

There are three classes of five labels. Their respective individual costs,
in units of 1/60, are 12, 25 and 10, and their prices in units of 1/5 are
2, 0 and 3. Each atom below gives the three counts and an unnormalized
integer mass. Given the counts, choose uniformly within each class.

For a fixed subset with class counts (i,j,k), the probability of inclusion
is its binomial moment divided by the common positive quantity
  82288 * choose(5,i) * choose(5,j) * choose(5,k).
Thus the finite equalities below check all admissible mask moments.
-/
namespace Erdos708.DeletionObstruction

abbrev Law := List (Nat × Nat × Nat × Nat)

def source : Law := [
  (0,0,1,400), (0,0,5,48), (0,1,3,4800), (0,2,1,14400),
  (1,0,1,14400), (1,0,4,960), (1,1,0,6720), (1,1,2,19200),
  (2,0,3,2880), (2,1,1,14400), (3,0,0,1920), (3,0,2,1920),
  (4,0,1,240)]

def target : Law := [
  (0,0,4,960), (0,1,0,1401), (0,1,1,6400), (0,1,2,2400),
  (0,2,2,7200), (0,3,0,858), (0,5,0,429), (1,0,3,2880),
  (1,1,1,33600), (1,1,3,4800), (2,0,0,5520), (2,0,2,9120),
  (2,1,0,240), (2,1,2,2400), (3,0,1,640), (3,1,1,3200),
  (4,0,5,48), (4,1,0,136), (4,4,0,56)]

def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n+1, k+1 => choose n k + choose n (k+1)

def weightedSum (p : Law) (f : Nat → Nat → Nat → Nat) : Nat :=
  (p.map fun (a,b,c,m) => m * f a b c).sum

def moment (p : Law) (i j k : Nat) : Nat :=
  weightedSum p fun a b c => choose a i * choose b j * choose c k

def cost (a b c : Nat) := 12*a + 25*b + 10*c
def price (a _b c : Nat) := 2*a + 3*c

/-- Cost order is second class, first class, third class. -/
def removedPrice (a b c : Nat) :=
  if b > 0 then 0 else if a > 0 then 2 else if c > 0 then 3 else 0

def trimmedHinge (a b c : Nat) := price a b c - removedPrice a b c - 5
def targetHinge (a b c : Nat) := price a b c - 5
def ordinarySourceHinge (a b c : Nat) := price a b c - 10

theorem masses :
    weightedSum source (fun _ _ _ => 1) = 82288 ∧
    weightedSum target (fun _ _ _ => 1) = 82288 := by decide

theorem legalCounts :
    (source ++ target).all (fun (a,b,c,_) => a ≤ 5 && b ≤ 5 && c ≤ 5) = true := by
  decide

theorem supported :
    source.all (fun (a,b,c,_) => cost a b c ≤ 60) = true := by
  decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem allAdmissibleMoments :
    ∀ i j k : Fin 6, cost i.val j.val k.val ≤ 60 →
      moment source i.val j.val k.val = moment target i.val j.val k.val := by
  decide

theorem hingeNumerators :
    weightedSum source trimmedHinge = 140496 ∧
    weightedSum target targetHinge = 136800 ∧
    weightedSum source ordinarySourceHinge = 16800 := by decide

/-- The normalized excess is 3696/(5*82288) = 231/25715. -/
theorem failsDeletion :
    weightedSum source trimmedHinge = weightedSum target targetHinge + 3696 ∧
    weightedSum source trimmedHinge > weightedSum target targetHinge := by decide

theorem ordinaryComparisonHolds :
    weightedSum source ordinarySourceHinge < weightedSum target targetHinge := by decide


/-- The first class pair moment is not the product of its singleton
    moments. Thus these laws do not model the arithmetic factorization. -/
theorem notFactorized :
    moment source 2 0 0 * 82288 * 25 ≠ (moment source 1 0 0)^2 * 10 := by
  decide

#print axioms allAdmissibleMoments
#print axioms failsDeletion
#print axioms notFactorized

end Erdos708.DeletionObstruction
