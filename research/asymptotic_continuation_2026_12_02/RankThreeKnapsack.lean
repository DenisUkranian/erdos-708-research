import Std
import Lean

namespace Erdos708.RankThreeKnapsack

def hinge (x : Rat) : Rat := if x > 0 then x else 0

theorem clip_identity (w u g d t : Rat)
    (hc : w = u + g) (hg : 0 ≤ g) (hs : 0 < g → d ≤ u+t) :
    hinge (w+t-d) = g+hinge (u+t-d) := by
  unfold hinge
  by_cases hz : 0 < g
  · have h := hs hz
    split <;> split <;> grind
  · split <;> split <;> grind

theorem clip_source (w u g d : Rat)
    (hc : w = u+g) (hg : 0 ≤ g) :
    hinge (w-1-d) ≤ g+hinge (u-1-d) := by
  unfold hinge
  split <;> split <;> grind

theorem pair_source_zero (x y d : Rat)
    (hx : x ≤ d) (hy : y ≤ d) (hd : d ≤ 1) :
    hinge (x+y-1-d)=0 := by
  unfold hinge
  split <;> grind

theorem pair_pays_triple (x y z d : Rat) (hz : z ≤ 1) :
    hinge (x+y+z-1-d) ≤ hinge (x+y-d) := by
  unfold hinge
  split <;> split <;> grind

theorem cheap_pair_feasible (a b c : Rat) (h : b ≤ c)
    (h' : a+b+c ≤ 1) : a+2*b ≤ 1 := by grind

theorem adjacent_edges_feasible (a b c : Rat)
    (hab : a ≤ b) (hbc : b ≤ c)
    (h : a+2*c ≤ 1 ∨ b+2*c ≤ 1) : a+b+c ≤ 1 := by grind

theorem two_or_three_star_budget (a b c l : Rat)
    (hab : a ≤ b) (hac : a ≤ c) (hl : l ≤ a) :
    (max a b + max a c ≤ a+b+c-l) ∧
    (max a b ≤ a+b-l) := by grind

theorem disjoint_components_budget (paid full d : Rat) (k : Nat)
    (hd : 0 ≤ d) (hk : 1 ≤ k) (hpaid : paid ≤ full) :
    paid-(k : Rat)*d ≤ full-d := by
  have hk' : (1 : Rat) ≤ (k : Rat) := by exact_mod_cast hk
  have hmul := Rat.mul_le_mul_of_nonneg_right hk' hd
  grind

def allMasks (xs : List α) : List (List α) :=
  match xs with
  | [] => [[]]
  | x :: rest => let ys := allMasks rest; ys ++ ys.map (x :: ·)

def maskSize (a : List (Nat × Nat)) : Nat := (a.map Prod.fst).sum

def load (a : List (Nat × Nat)) : Nat := (a.map Prod.snd).sum

def edge (budget d : Nat) : List (Nat × Nat) → Nat
  | [a,b] => if a.1+2*b.1 ≤ budget then a.2+b.2-d else 0
  | _ => 0

def charge (budget One d : Nat) (D : List (Nat × Nat)) : Nat :=
  if D.length == 3 && maskSize D ≤ budget then
    ((allMasks D).map (edge budget d)).sum - (load D-One-d)
  else 0

def polynomial (budget One d : Nat) (B : List (Nat × Nat)) : Int :=
  let masks := allMasks B
  ((masks.map (edge budget d)).sum : Int)
    - (masks.map (charge budget One d)).sum

def positiveGrid : List Nat := [3,4,6,9]

def priceGrid : List Nat := [0,1,2,3,4]

def listsFrom (n : Nat) : List (List (Nat × Nat)) :=
  match n with
  | 0 => [[]]
  | n+1 => (positiveGrid.flatMap
      (fun c => priceGrid.map (fun w => (c,w)))).flatMap
        (fun p => (listsFrom n).map (p :: ·))

def gridCheck (n : Nat) : Bool :=
  (listsFrom n).all (fun mask =>
    let s := mask.mergeSort (fun a b => a.1 ≤ b.1)
    (List.range 5).all (fun d =>
      let w := s.map (fun cw => (cw.1, min cw.2 d))
      let G := polynomial 10 4 d w
      G ≤ (load w - d : Nat) &&
        (maskSize w > 10 || (load w-4-d : Nat) ≤ G)))

theorem finite_grid : gridCheck 4 = true := by native_decide

theorem four_figure :
    4*(24 : Nat) ≤ 100 ∧ 2*(2*24)-24 ≤ 100 ∧
    2*(3*24)-24 > 100 ∧ 2*8-10 = 6 ∧ 4*8-20 = 12 := by decide

#print axioms pair_pays_triple
#print axioms disjoint_components_budget
end Erdos708.RankThreeKnapsack
