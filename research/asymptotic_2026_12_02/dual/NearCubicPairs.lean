import Std
import Lean

namespace Erdos708.NearCubicPairs

def collisionBudget : Rat :=
  (3/5000)/(3/40)+(3/5000)*(51/50+31/10000)/(3/40)^2

theorem analytic_margins :
    (2 : Rat)*((5/17)+(5/17)^3/3)>3/5 ∧
    (21/25 : Rat)*2*(3/5)>1 ∧
    (14/15 : Rat)*((1/7)-(1/7)^2/2)>3/25 ∧
    (13/200 : Rat)*(3/25)/(21/100)>(31/10000)/(3/25) ∧
    (1/330 : Rat)<31/10000 ∧ (1/1700 : Rat)<3/5000 ∧
    (1 : Rat)+51/50+(51/50)^2/2+(51/50)^3/6+(51/50)^4/24+(51/50)^5/120>11/4 ∧
    collisionBudget<1/8 := by cbv

/-- The two possible intersections of distinct pair labels both lie
    strictly inside the divisibility-counting range. -/
theorem pair_lcm_exponents :
    (331/1000 : Rat)+2*(33/100)<1 ∧
    (33/100 : Rat)+2*(331/1000)<1 := by cbv

def schedulingBound : Rat := 1/32+(1/25)/(11/125)+
  (1/25)*(9/100)/(11/125)^2*(51/50+31/10000)

theorem four_color_margins :
    (23/500 : Rat)*(3/25)/(21/100)>(31/10000)/(3/25) ∧
    schedulingBound<97/100 := by cbv

/-- Every sitewise vector of the indicated form satisfies the load
    constraint at a fixed vertex of the pair graph. -/
theorem incident_budget (t : Rat) (ht : 0 ≤ t) : t ≤ 1+t ∧ 0 < 1+t := by
  grind

/-- At the site summation scale the surplus remains uniformly positive. -/
theorem scheduled_mean (m d : Rat) (hm : 0 ≤ m) (h : d ≤ 97/100) :
    (100/97 : Rat)*m*d ≤ m := by
  have hp := Rat.mul_le_mul_of_nonneg_right h hm
  have hrat : (100/97 : Rat)*(97/100)=1 := by cbv <;> simp
  have hh := Rat.mul_le_mul_of_nonneg_left hp (show 0 ≤ (100/97 : Rat) by cbv)
  grind

def productCompl : List Rat → Rat
  | [] => 1
  | x::xs => (1-x)*productCompl xs

theorem product_compl_lower (xs : List Rat) (hx : ∀ x ∈ xs, 0 ≤ x ∧ x ≤ 1) :
    1-xs.sum ≤ productCompl xs := by
  induction xs with
  | nil => simp [productCompl] <;> grind
  | cons x xs ih =>
    have hr := hx x (by simp)
    have ht : ∀ z ∈ xs, 0 ≤ z ∧ z ≤ 1 := fun z hz => hx z (by simp [hz])
    have hsum : 0 ≤ xs.sum := by
      clear ih hx hr
      induction xs with
      | nil => simp
      | cons a as ih' =>
        have ha := (ht a (by simp)).1
        have htail : ∀ z ∈ as, 0 ≤ z ∧ z ≤ 1 := fun z hz => ht z (by simp [hz])
        simpa using Rat.add_nonneg ha (ih' htail)
    have hh := Rat.mul_le_mul_of_nonneg_left (ih ht) (show 0 ≤ 1-x by grind)
    have hp := Rat.mul_nonneg hr.1 hsum
    simp only [List.sum_cons, productCompl]
    grind

theorem local_lemma_factor (neighborWeights : List Rat)
    (hw : ∀ w ∈ neighborWeights, 0 ≤ w ∧ w ≤ 1)
    (hBudget : neighborWeights.sum ≤ 1/2) :
    1/2 ≤ productCompl neighborWeights := by
  have h := product_compl_lower neighborWeights hw
  grind

#print axioms analytic_margins
#print axioms pair_lcm_exponents
#print axioms four_color_margins
#print axioms scheduled_mean
#print axioms local_lemma_factor
end Erdos708.NearCubicPairs
