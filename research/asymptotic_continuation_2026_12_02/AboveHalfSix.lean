import Std

namespace Erdos708.AboveHalfSix

def floorPrice : Rat := 59/100

def pairs (p : List Rat) : Rat :=
  match p with
  | [] => 0
  | x::xs => x*xs.sum+pairs xs

def rooted (price : Rat) (pred : List Rat) : Rat :=
  let u := pred.map (fun w => (w+price-1)/price)
  price * ((2/3)*u.sum-(1/3)*pairs u)

def rowPayment (omitPenultimate : Bool) (ws : List Rat) : Rat :=
  ((List.range ws.length).map (fun j =>
      let seen := if omitPenultimate && j+1 == ws.length then j-1 else j
      rooted ws[j]! (ws.take seen))).sum

def corners : Nat → List (List Rat)
  | 0 => [[]]
  | n+1 => (corners n).flatMap (fun xs => [floorPrice::xs, 1::xs])

def goodCorner (B : List Rat) : Bool :=
  (B.sum-2 ≤ rowPayment false B) && (B.sum-2 ≤ rowPayment true B)

theorem all_corner_inequalities :
    (List.range 6).all (fun n => (corners n).all goodCorner) = true := by decide +kernel

theorem sharp_checked_corner :
    rowPayment true [floorPrice,floorPrice,floorPrice,floorPrice,floorPrice]
      - (5*floorPrice-2) = 11/5900 := by decide +kernel

theorem integer_quadratic_upper (k : Nat) : (k : Int)*(5-(k : Int)) ≤ 6 := by
  have h : 0 ≤ ((k : Int)-2)*((k : Int)-3) := by
    by_cases hk : k ≤ 2
    · apply Int.mul_nonneg_of_nonpos_of_nonpos <;> omega
    · apply Int.mul_nonneg <;> omega
  grind

#print axioms all_corner_inequalities
#print axioms sharp_checked_corner
#print axioms integer_quadratic_upper
end Erdos708.AboveHalfSix
