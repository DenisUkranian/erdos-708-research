import Mathlib.Data.Nat.Factorization.Basic

namespace Erdos708.ExactFiniteScreen

/-- A plan uses a divisor at each available slot, or finishes by adding
individual prime valuation units. -/
def addable (B M a : ℕ) : ℕ → ℕ → Bool
  | 0, _ => decide (a = 1)
  | j + 1, used =>
    if a.primeFactorsList.length ≤ j + 1 then true
    else
      (List.range (M / (B + used + 1) + 1)).any
        (fun d => if 2 ≤ d ∧ d ∣ a then addable B M (a / d) j (used + 1) else false)
termination_by j _ => j

/-- Only these sources survive the large-factor and row-plan tests. -/
def hard (B M a : ℕ) : Bool :=
  a.primeFactorsList.all (· ≤ B) && !(addable B M a 3 0)

def candidates (B M : ℕ) : List ℕ :=
  ((List.range (M + 1)).drop 2).filter (hard B M)

def valuationDemand (L : List ℕ) (p : ℕ) : ℕ :=
  (L.map (fun a => a.factorization p)).sum

/-- A lower bound for the valuation supplied by the m highest-valued
positions. Including just the first 16 positive levels is sufficient. -/
def lowerSupply (M p m : ℕ) : ℕ :=
  ((List.range 16).map (fun j => min m (M / p ^ (j + 1)))).sum

def primeCost (B M p needs : ℕ) : ℕ :=
  ((List.range (B + 4)).find? (fun m => needs ≤ lowerSupply M p m)).getD (B + 4)

def wholeCost (B M : ℕ) (L : List ℕ) : ℕ :=
  ((List.range (B + 1)).drop 2 |>.filter (fun p => p.Prime)).map
    (fun p => primeCost B M p (valuationDemand L p)) |>.sum

def safeM (B n M : ℕ) : Bool :=
  if M ≤ B + 3 || !(hard B M M) then true
  else
    let L := candidates B M
    if L.length < n then true else decide (wholeCost B M L ≤ B + 3)

/-- Every length below the smooth-factor bound passes one of the finite tests. -/
def finiteScreen (B n : ℕ) : Bool :=
  (List.range ((B + 3)^2)).all (safeM B n)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem screen10 : finiteScreen 13 10 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem screen11 : finiteScreen 16 11 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem screen12 : finiteScreen 19 12 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem screen13 : finiteScreen 22 13 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem screen14 : finiteScreen 25 14 = true := by decide +kernel

#print axioms screen10
#print axioms screen11
#print axioms screen12
#print axioms screen13
#print axioms screen14

end Erdos708.ExactFiniteScreen
