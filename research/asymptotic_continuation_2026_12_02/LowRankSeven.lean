import Lean

namespace Erdos708.LowRankSeven

def rootBound (t a u : Rat) (n g : Rat) (high : Bool) : Rat :=
  let theta : Rat := if high then 3/2 else 1
  let c := (6-n)/12
  let d := min ((6-n)/(if high then 9 else 10)) (3*c/(theta*(n-2)))
  let r := max 0 (u-1/2)
  let m := min t u
  let z := min t (a+t-1)
  d*g*m+d*(z-m)+(c*n*(n-1)/2-theta*d*g)*r+
    (c-theta*d*(n-2)/3)*max 0 (2*a+3*t-3-3*r)

def bands (t : Rat) : List Bool :=
  if t < 2/5 then [false] else if t > 2/5 then [true] else [false,true]

def vertexOK (a t₁ t₂ t₃ : Rat) : Bool :=
  let u := a+t₁+t₂+t₃-2
  ([(3,1),(4,3)] : List (Rat × Rat)).all fun (n₂,g₂) =>
    ([(3,1),(4,4),(5,6)] : List (Rat × Rat)).all fun (n₃,g₃) =>
      (bands t₁).all fun h₁ =>
        (bands t₂).all fun h₂ =>
          (bands t₃).all fun h₃ =>
            decide (u ≤ max 0 (a-1)/3+rootBound t₁ a u 3 1 h₁+
              rootBound t₂ a u n₂ g₂ h₂+rootBound t₃ a u n₃ g₃ h₃)

/-- A target triple bound when the root price is at least two fifths. -/
theorem saturated_triple (t y z : Rat)
    (ht : 2/5 ≤ t) (hy : y ≤ t) (hz : z ≤ t)
    (h : (2*z+t-1)/3 ≤ y) :
    y/12+max 0 (z-3*y/2)/9 ≤ t/10 := by
  have h₁ : y/12 ≤ t/10 := by grind
  have h₂ : z/9-y/12 ≤ t/10 := by grind
  rw [Rat.max_def]
  split <;> grind

/-- The coarse unsigned target bounds used away from the high rank-five case. -/
def coefficientOK (k : Nat) : Bool :=
  let n := Rat.ofInt (Int.ofNat k)
  let c := (6-n)/12
  let pairs := n*(n-1)/2
  let triples := pairs*(n-2)/3
  decide (c*pairs ≤ 1 ∧ ((6-n)/10)*triples ≤ 1 ∧
    (k ≤ 4 → ((6-n)/9)*triples ≤ 1))

theorem coefficient_table :
    (List.range 6).all coefficientOK = true := by decide +kernel

def vertices0 : List (Rat × Rat × Rat × Rat) :=
  [(1/2, 1/2, 1/2, 1/2),
   (3/5, 2/5, 1/2, 1/2),
   (3/5, 1/2, 2/5, 1/2),
   (3/5, 1/2, 1/2, 2/5),
   (7/10, 2/5, 2/5, 1/2),
   (7/10, 2/5, 1/2, 2/5),
   (7/10, 1/2, 2/5, 2/5),
   (3/4, 1/4, 1/2, 1/2),
   (3/4, 7/20, 2/5, 1/2),
   (3/4, 7/20, 1/2, 2/5),
   (3/4, 2/5, 7/20, 1/2),
   (3/4, 2/5, 2/5, 1/2),
   (3/4, 2/5, 1/2, 7/20),
   (3/4, 2/5, 1/2, 2/5),
   (3/4, 2/5, 1/2, 1/2),
   (3/4, 1/2, 1/4, 1/2),
   (3/4, 1/2, 7/20, 2/5),
   (3/4, 1/2, 2/5, 7/20),
   (3/4, 1/2, 2/5, 2/5),
   (3/4, 1/2, 2/5, 1/2),
   (3/4, 1/2, 1/2, 1/4),
   (3/4, 1/2, 1/2, 2/5),
   (3/4, 1/2, 1/2, 1/2),
   (4/5, 2/5, 2/5, 2/5)]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem vertices0_check :
    vertices0.all (fun (a,t₁,t₂,t₃) => vertexOK a t₁ t₂ t₃) = true := by decide +kernel

def vertices1 : List (Rat × Rat × Rat × Rat) :=
  [(9/10, 1/5, 2/5, 1/2),
   (9/10, 1/5, 1/2, 2/5),
   (9/10, 3/10, 2/5, 2/5),
   (9/10, 2/5, 1/5, 1/2),
   (9/10, 2/5, 3/10, 2/5),
   (9/10, 2/5, 2/5, 3/10),
   (9/10, 2/5, 2/5, 2/5),
   (9/10, 2/5, 2/5, 1/2),
   (9/10, 2/5, 1/2, 1/5),
   (9/10, 2/5, 1/2, 2/5),
   (9/10, 2/5, 1/2, 1/2),
   (9/10, 1/2, 1/5, 2/5),
   (9/10, 1/2, 2/5, 1/5),
   (9/10, 1/2, 2/5, 2/5),
   (9/10, 1/2, 2/5, 1/2),
   (9/10, 1/2, 1/2, 2/5),
   (1, 0, 1/2, 1/2),
   (1, 1/10, 2/5, 1/2),
   (1, 1/10, 1/2, 2/5),
   (1, 1/6, 1/3, 1/2),
   (1, 1/6, 1/2, 1/3),
   (1, 1/5, 2/5, 2/5),
   (1, 4/15, 1/3, 2/5),
   (1, 4/15, 2/5, 1/3)]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem vertices1_check :
    vertices1.all (fun (a,t₁,t₂,t₃) => vertexOK a t₁ t₂ t₃) = true := by decide +kernel

def vertices2 : List (Rat × Rat × Rat × Rat) :=
  [(1, 1/3, 1/6, 1/2),
   (1, 1/3, 4/15, 2/5),
   (1, 1/3, 1/3, 1/3),
   (1, 1/3, 1/3, 2/5),
   (1, 1/3, 1/3, 1/2),
   (1, 1/3, 2/5, 4/15),
   (1, 1/3, 2/5, 1/3),
   (1, 1/3, 2/5, 2/5),
   (1, 1/3, 2/5, 1/2),
   (1, 1/3, 1/2, 1/6),
   (1, 1/3, 1/2, 1/3),
   (1, 1/3, 1/2, 2/5),
   (1, 1/3, 1/2, 1/2),
   (1, 2/5, 1/10, 1/2),
   (1, 2/5, 1/5, 2/5),
   (1, 2/5, 4/15, 1/3),
   (1, 2/5, 1/3, 4/15),
   (1, 2/5, 1/3, 1/3),
   (1, 2/5, 1/3, 2/5),
   (1, 2/5, 1/3, 1/2),
   (1, 2/5, 2/5, 1/5),
   (1, 2/5, 2/5, 1/3),
   (1, 2/5, 2/5, 2/5),
   (1, 2/5, 2/5, 1/2)]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem vertices2_check :
    vertices2.all (fun (a,t₁,t₂,t₃) => vertexOK a t₁ t₂ t₃) = true := by decide +kernel

def vertices3 : List (Rat × Rat × Rat × Rat) :=
  [(1, 2/5, 1/2, 1/10),
   (1, 2/5, 1/2, 1/3),
   (1, 2/5, 1/2, 2/5),
   (1, 2/5, 1/2, 1/2),
   (1, 1/2, 0, 1/2),
   (1, 1/2, 1/10, 2/5),
   (1, 1/2, 1/6, 1/3),
   (1, 1/2, 1/3, 1/6),
   (1, 1/2, 1/3, 1/3),
   (1, 1/2, 1/3, 2/5),
   (1, 1/2, 1/3, 1/2),
   (1, 1/2, 2/5, 1/10),
   (1, 1/2, 2/5, 1/3),
   (1, 1/2, 2/5, 2/5),
   (1, 1/2, 2/5, 1/2),
   (1, 1/2, 1/2, 0),
   (1, 1/2, 1/2, 1/3),
   (1, 1/2, 1/2, 2/5),
   (1, 1/2, 1/2, 1/2),
   (11/10, 0, 2/5, 1/2),
   (11/10, 0, 1/2, 2/5),
   (11/10, 4/15, 2/5, 1/2),
   (11/10, 4/15, 1/2, 2/5),
   (11/10, 2/5, 0, 1/2)]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem vertices3_check :
    vertices3.all (fun (a,t₁,t₂,t₃) => vertexOK a t₁ t₂ t₃) = true := by decide +kernel

def vertices4 : List (Rat × Rat × Rat × Rat) :=
  [(11/10, 2/5, 4/15, 1/2),
   (11/10, 2/5, 2/5, 1/2),
   (11/10, 2/5, 1/2, 0),
   (11/10, 2/5, 1/2, 4/15),
   (11/10, 2/5, 1/2, 2/5),
   (11/10, 2/5, 1/2, 1/2),
   (11/10, 1/2, 0, 2/5),
   (11/10, 1/2, 4/15, 2/5),
   (11/10, 1/2, 2/5, 0),
   (11/10, 1/2, 2/5, 4/15),
   (11/10, 1/2, 2/5, 2/5),
   (11/10, 1/2, 2/5, 1/2),
   (11/10, 1/2, 1/2, 2/5),
   (6/5, 0, 2/5, 2/5),
   (6/5, 1/5, 1/5, 2/5),
   (6/5, 1/5, 2/5, 1/5),
   (6/5, 1/5, 2/5, 2/5),
   (6/5, 2/5, 0, 2/5),
   (6/5, 2/5, 1/5, 1/5),
   (6/5, 2/5, 1/5, 2/5),
   (6/5, 2/5, 2/5, 0),
   (6/5, 2/5, 2/5, 1/5),
   (6/5, 2/5, 2/5, 2/5),
   (6/5, 2/5, 2/5, 1/2)]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem vertices4_check :
    vertices4.all (fun (a,t₁,t₂,t₃) => vertexOK a t₁ t₂ t₃) = true := by decide +kernel

def vertices5 : List (Rat × Rat × Rat × Rat) :=
  [(6/5, 2/5, 1/2, 2/5),
   (6/5, 1/2, 2/5, 2/5),
   (13/10, 2/5, 2/5, 2/5),
   (3/2, 0, 0, 1/2),
   (3/2, 0, 1/10, 2/5),
   (3/2, 0, 2/5, 1/10),
   (3/2, 0, 2/5, 2/5),
   (3/2, 0, 2/5, 1/2),
   (3/2, 0, 1/2, 0),
   (3/2, 0, 1/2, 2/5),
   (3/2, 0, 1/2, 1/2),
   (3/2, 1/10, 0, 2/5),
   (3/2, 1/10, 1/10, 2/5),
   (3/2, 1/10, 2/5, 0),
   (3/2, 1/10, 2/5, 1/10),
   (3/2, 1/10, 2/5, 2/5),
   (3/2, 1/10, 2/5, 1/2),
   (3/2, 1/10, 1/2, 2/5),
   (3/2, 1/5, 2/5, 2/5),
   (3/2, 1/4, 1/4, 1/4),
   (3/2, 2/5, 0, 1/10),
   (3/2, 2/5, 0, 2/5),
   (3/2, 2/5, 0, 1/2),
   (3/2, 2/5, 1/10, 0)]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem vertices5_check :
    vertices5.all (fun (a,t₁,t₂,t₃) => vertexOK a t₁ t₂ t₃) = true := by decide +kernel

def vertices6 : List (Rat × Rat × Rat × Rat) :=
  [(3/2, 2/5, 1/10, 1/10),
   (3/2, 2/5, 1/10, 2/5),
   (3/2, 2/5, 1/10, 1/2),
   (3/2, 2/5, 1/5, 2/5),
   (3/2, 2/5, 2/5, 0),
   (3/2, 2/5, 2/5, 1/10),
   (3/2, 2/5, 2/5, 1/5),
   (3/2, 2/5, 2/5, 2/5),
   (3/2, 2/5, 2/5, 1/2),
   (3/2, 2/5, 1/2, 0),
   (3/2, 2/5, 1/2, 1/10),
   (3/2, 2/5, 1/2, 2/5),
   (3/2, 2/5, 1/2, 1/2),
   (3/2, 1/2, 0, 0),
   (3/2, 1/2, 0, 2/5),
   (3/2, 1/2, 0, 1/2),
   (3/2, 1/2, 1/10, 2/5),
   (3/2, 1/2, 2/5, 0),
   (3/2, 1/2, 2/5, 1/10),
   (3/2, 1/2, 2/5, 2/5),
   (3/2, 1/2, 2/5, 1/2),
   (3/2, 1/2, 1/2, 0),
   (3/2, 1/2, 1/2, 2/5),
   (3/2, 1/2, 1/2, 1/2)]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem vertices6_check :
    vertices6.all (fun (a,t₁,t₂,t₃) => vertexOK a t₁ t₂ t₃) = true := by decide +kernel

#print axioms saturated_triple
#print axioms coefficient_table
#print axioms vertices0_check
#print axioms vertices1_check
#print axioms vertices2_check
#print axioms vertices3_check
#print axioms vertices4_check
#print axioms vertices5_check
#print axioms vertices6_check

end Erdos708.LowRankSeven
