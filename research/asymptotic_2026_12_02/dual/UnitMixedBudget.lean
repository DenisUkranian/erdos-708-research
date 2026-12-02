import Std
import Lean

namespace Erdos708.UnitMixedBudget

def upper : Rat := 127/100
def cushion : Rat := 1/100
def e : Rat := 7/20
def d : Rat := 4/5
def rate : Rat := (7/10 : Rat)^2/2 - (7/10 : Rat)^3/6

def segments : List (Rat × Rat) :=
  [(0,e), (e,d), (d,d+e), (d+e,upper)]

/-- Cheap light mass, compatible light mass, and target reserve. Each
tuple is affine in the full light mass on the selected segment. -/
def knots (j : Nat) (light : Rat) : Array (Rat × Rat × Rat) :=
  match j with
  | 0 => #[(0,light,0), (0,light,0), (light,light,0), (light,light,0)]
  | 1 => #[(0,e,0), (light-e,light,0), (light,light,0), (light,light,0)]
  | 2 => #[(0,e,0), (light-e,light,0), (d,light,0),
            (light,light,rate*(light-d))]
  | _ => #[(0,e,0), (d,d+e,0), (light-e,light,rate*(light-e-d)),
            (light,light,rate*(light-d))]

def base (c ell reserve : Rat) : Rat := c*(2*ell/3+c/6-1+cushion)-reserve

/-- Coefficients in the cubic Bernstein basis, after division by the full
unit mass. The second argument is the full light mass. -/
def coefficients (j : Nat) (light : Rat) (i k : Nat) : Array Rat :=
  let h := upper-light
  let (c,ell,r) := (knots j light)[i]!
  let (b,ellb,rb) := (knots j light)[k]!
  let kb := base b ellb rb
  let b0 := kb+b*h/2
  let gap := base c ell r-kb
  let quad := (ell-1+c-b+cushion)*h
  #[b0,b0+gap/3,b0+2*gap/3+quad/6,b0+gap+quad/2+h*h/3]

def checkCell (j : Nat) (left right : Rat) : Bool :=
  (List.range 4).all fun i =>
    (List.range (i+1)).all fun k =>
      (List.range 4).all fun x =>
        let a := (coefficients j left i k)[x]!
        let b := (coefficients j ((left+right)/2) i k)[x]!
        let c := (coefficients j right i k)[x]!
        decide (a ≤ 0 ∧ 2*b-(a+c)/2 ≤ 0 ∧ c ≤ 0)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 25000000 in
theorem all_bernstein : (segments.zipIdx).all (fun ((l,r),j) => checkCell j l r) = true := by
  decide +kernel

theorem bernstein_cubic (c f g j t : Rat) :
    c*(1-t)^3 + 3*(c+f/3)*t*(1-t)^2 +
      3*(c+2*f/3+g/3)*t^2*(1-t) + (c+f+g+j)*t^3
        = c+f*t+g*t^2+j*t^3 := by
  grind

theorem bernstein_quadratic (a b c t : Rat) :
    a*(1-t)^2 + 2*(2*b-(a+c)/2)*t*(1-t) + c*t^2
      = a + (4*b-3*a-c)*t + (2*a+2*c-4*b)*t^2 := by
  grind

def reserve (x : Rat) : Rat := x^3/6-x^4/24

/-- The exact difference from the tangent at 7/10. -/
theorem tangent_identity (x : Rat) :
    reserve x - reserve (7/10) - rate*(x-7/10) =
      (x-7/10)*(x-7/10)*(-100*x*x+260*x+413)/2400 := by
  unfold reserve rate
  grind

theorem tangent_intercept :
    0 ≤ rate ∧ 0 < reserve (7/10)-rate*(e+7/10-d) := by decide +kernel

theorem tangent_bound (x : Rat) (hx : 0 ≤ x) (hx' : x ≤ 1) :
    rate*(x+e-d) ≤ reserve x := by
  have hp : 0 ≤ 260*x := by grind
  have hq := Rat.mul_nonneg hx (show 0 ≤ 1-x by grind)
  have hb : 0 ≤ -100*x*x+260*x+413 := by grind
  have hs : 0 ≤ (x-7/10)*(x-7/10) := by
    by_cases h : 7/10 ≤ x
    · have ha : 0 ≤ x-7/10 := by grind
      exact Rat.mul_nonneg ha ha
    · have ha : 0 ≤ 7/10-x := by grind
      have hh := Rat.mul_nonneg ha ha
      grind
  have hz := Rat.mul_nonneg hs hb
  have hnon : 0 ≤ (x-7/10)*(x-7/10)*(-100*x*x+260*x+413)/2400 := by grind
  have hdiff := tangent_identity x
  have hi := tangent_intercept.2
  grind

theorem half_pair (k : Nat) : 6*(k-2) ≤ k*(k-1) := by
  by_cases h : 7 ≤ k
  · have hh : 6 ≤ k-1 := by omega
    have hm : 6*k ≤ (k-1)*k := Nat.mul_le_mul_right k hh
    rw [Nat.mul_comm (k-1) k] at hm
    omega
  · have ha : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by omega
    rcases ha with h0 | h1 | h2 | h3 | h4 | h5 | h6 <;> subst k <;> decide

theorem log2_bound :
    (7/10 : Rat) > 0 ∧ (1+(7/10 : Rat)+(7/10 : Rat)^2/2+(7/10 : Rat)^3/6) > 2 := by
  decide +kernel

theorem mass_room : (1263/1000 : Rat)/(1-1/200) < upper := by
  decide +kernel

#print axioms all_bernstein
#print axioms tangent_bound
#print axioms half_pair
#print axioms log2_bound

end Erdos708.UnitMixedBudget
