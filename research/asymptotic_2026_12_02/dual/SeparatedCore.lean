import Std
import Lean

namespace Erdos708.SeparatedCore

def bankRate : Rat := 109/8-175/17

theorem logarithm_numerators :
    (1 : Rat)+7/4+(7/4)^2/2+(7/4)^3/6+(7/4)^4/24+(7/4)^5/120 > 165/29 ∧
    (1 : Rat)+1/2+(1/2)^2/2 > 50/33 := by cbv

theorem exact_capacity :
    (33/100 : Rat)* (17/50-29/100) / ((29/100)*(17/50-33/100)) = 165/29 ∧
    0 < bankRate ∧ bankRate*(17/50) > 1 ∧ bankRate*(67/100) > 2 := by
  cbv <;> simp

def logArgument (lower upper : Rat) : Rat :=
  upper*(17/50-lower)/(lower*(17/50-upper))

def taylorLower (t : Rat) : Rat :=
  1+t+t^2/2+t^3/6+t^4/24+t^5/120

def sliceRate (lower logUpper : Rat) : Rat :=
  (17/50)*(109/200)/(33/100-lower)-2*logUpper

theorem color_slices :
    logArgument (264/1000) (291/1000) < taylorLower (538/1000) ∧
    logArgument (291/1000) (315/1000) < taylorLower (754/1000) ∧
    logArgument (315/1000) (330/1000) < taylorLower (965/1000) ∧
    (582/1000 : Rat)*sliceRate (264/1000) (538/1000) > 1 ∧
    (311/1000 : Rat)*sliceRate (291/1000) (754/1000) > 1 ∧
    (97/1000 : Rat)*sliceRate (315/1000) (965/1000) > 1 ∧
    (17/50 : Rat)/(66/1000) ≥ 4 ∧
    (17/50 : Rat)-264/1000 ≤ 3*(66/1000) ∧
    (17/50 : Rat)-291/1000 ≤ 3*(39/1000) ∧
    (17/50 : Rat)-315/1000 ≤ 3*(15/1000) ∧
    (67/34 : Rat)>19/10 ∧
    (1 : Rat)+9/20+(9/20)^2/2>50/33 := by cbv

def highBankRate : Rat := (109/200)/(23/200)-(2/(12/25))*(3/5)

theorem disjoint_mix_constants :
    (33/100 : Rat)*(12/25-33/125)/((33/125)*(12/25-33/100))=9/5 ∧
    taylorLower (3/5 : Rat)>9/5 ∧
    highBankRate*(12/25)>1 ∧ highBankRate*(177/200)>19/10 := by
  cbv <;> simp

theorem profile_budget (used singles pairs bank : Nat)
    (hUsed : used ≤ pairs) (hBank : singles+pairs ≤ bank) :
    used + (singles+pairs-used) = singles+pairs ∧ singles+pairs-used ≤ bank-used := by
  omega

#print axioms logarithm_numerators
#print axioms exact_capacity
#print axioms color_slices
#print axioms disjoint_mix_constants
#print axioms profile_budget
end Erdos708.SeparatedCore
