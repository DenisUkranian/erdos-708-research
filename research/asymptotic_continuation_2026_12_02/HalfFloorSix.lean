import Std
import Lean

namespace Erdos708.HalfFloorSix

def half : Rat := 1/2

def price (b i : Nat) : Rat := if b.testBit i then 1 else half

def phi (n : Nat) : Rat :=
  let k : Rat := n
  k * (5-k) / 6

def pos (x : Rat) : Rat := max 0 x

def f (x : Rat) : Rat := min half (pos (x-half))

def pairs (values : List Rat) (g : Rat → Rat → Rat) : Rat :=
  (values.zipIdx.map (fun (x,i) => ((values.drop (i+1)).map (g x)).sum)).sum

def low (cheap : List Rat) (regular : List Rat) : Rat :=
  let n : Rat := cheap.length
  let q := ((7-n)/12) * (cheap.map f).sum
         + ((5-n)/6) * pairs cheap (fun x y => f (x+y)-(f x+f y)/2)
  (2/3) * q + phi ((regular.filter (· == 1)).length) / 6

def high (regular : List Rat) : Rat :=
  (2*regular.sum - pairs regular (· * ·))/3

def preceding (rank root : Nat) (dropLastPred : Bool) : Nat :=
  if dropLastPred && root+1 == rank then root-1 else root

def allowedCheap (rank root regular n : Nat) : Bool :=
  n ≤ regular && regular-n ≤ 2 &&
    (if rank == 4 && root > 0 then 1 ≤ n
     else if rank == 5 && root == 1 then 1 ≤ n
     else if rank == 5 && root ≥ 2 then 2 ≤ n
     else true)

def target (rank b : Nat) : Rat :=
  pos (((List.range rank).map (price b)).sum-2)

def minRoot (rank b root : Nat) (dropLastPred : Bool) : Rat :=
  let n2 := preceding rank root dropLastPred
  let ls := (List.range n2).map (price b)
  if price b root == 1 then high ls else
  let limits := (List.range (n2+1)).filter (allowedCheap rank root n2)
  (limits.map (fun n => low (ls.take n) ls)).foldl min 1

def corner (rank b : Nat) (dropLastPred : Bool) : Bool :=
  target rank b ≤ ((List.range rank).map (fun root => minRoot rank b root dropLastPred)).sum

theorem corner_cases :
    ([3,4,5] : List Nat).all
      (fun r => (List.range (2^r)).all (fun b => corner r b false && corner r b true)) = true := by
  decide +kernel

theorem first_secant (n : Int) :
    n*(7-n) ≤ 12 := by
  by_cases h : n ≤ 3
  · have hm := Int.mul_nonneg (show 0 ≤ 3-n by omega) (show 0 ≤ 4-n by omega)
    grind
  · have hm := Int.mul_nonneg (show 0 ≤ n-3 by omega) (show 0 ≤ n-4 by omega)
    grind

theorem second_secant (n : Int) (h : 2 ≤ n) :
    n*(n-1)*(5-n) ≤ 12 := by
  by_cases hl : n ≤ 4
  · have hc : n = 2 ∨ n = 3 ∨ n = 4 := by omega
    rcases hc with he | he | he <;> subst n <;> decide
  · have hm := Int.mul_nonpos_of_nonneg_of_nonpos
      (Int.mul_nonneg (show 0 ≤ n by omega) (show 0 ≤ n-1 by omega))
      (show 5-n ≤ 0 by omega)
    omega

#print axioms first_secant
#print axioms second_secant
#print axioms corner_cases

end Erdos708.HalfFloorSix
