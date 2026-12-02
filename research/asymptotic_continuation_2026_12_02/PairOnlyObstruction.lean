import Std

namespace Erdos708.PairOnlyObstruction

set_option maxRecDepth 1024
set_option maxHeartbeats 2000000

def hinge (k : Nat) : Nat := k - 1

def binomTwo (k : Nat) : Nat := k * (k - 1) / 2

/-- The two-moment payment loses exactly one on a target carrying three marks. -/
theorem hinge_of_at_most_three (k : Nat) (hk : k ≤ 3) :
    hinge k + (if k = 3 then 1 else 0) = binomTwo k := by
  have h : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases h with h | h | h | h <;> subst k <;> decide

/-- At a position with at least one mark, repeated valuations are additive
in the hinge, while an unmarked position contributes zero in either count. -/
theorem multiple_occurrences_hinge (k extra : Nat) (he : extra > 0 → k > 0) :
    hinge (k + extra) = hinge k + extra := by
  dsimp [hinge]
  by_cases h : extra = 0
  · simp [h]
  · have hkp := he (by omega)
    omega

/-- Summed demand cannot exceed selected-site count plus the hinge of the
entire interval, given that the supplied units dominate the demand. -/
theorem lower_bound (supply demand selected hingeBudget : Nat)
    (h₀ : demand ≤ supply) (h₁ : supply ≤ selected + hingeBudget) :
    demand - hingeBudget ≤ selected := by omega

-- Use a separate literal for the finite continuation checked here.
def finitePrimes : List Nat := (List.range 1008).filter
  (fun p => p ≥ 263 && (List.range p).all (fun d => d < 2 || p % d ≠ 0))

def window : Nat := 10046074

def shift : Nat := 2133581607

def hits (d : Nat) : Nat := (shift + window) / d - shift / d

def sumOverPairs (f : Nat → Nat → Nat) (ps : List Nat) : Nat :=
  match ps with
  | [] => 0
  | p :: rest => (rest.map (f p)).sum + sumOverPairs f rest

def sumOverTriples (f : Nat → Nat → Nat → Nat) (ps : List Nat) : Nat :=
  match ps with
  | [] => 0
  | p :: rest => sumOverPairs (f p) rest + sumOverTriples f rest

def sourceRows : Nat := sumOverPairs (fun p q => window / (p*q)) finitePrimes

def targetPairs : Nat := sumOverPairs (fun p q => hits (p*q)) finitePrimes

def targetTriples : Nat := sumOverTriples (fun p q r => hits (p*q*r)) finitePrimes

def targetRepeated : Nat :=
  (finitePrimes.map (fun p => hits (p^2) + hits (p^3))).sum

theorem window_facts : 263^3 > window ∧ 1007^2 ≤ window ∧
    shift + window < 263^4 ∧ window % (263*269) = 0 := by decide

theorem exact_finite_counts :
    finitePrimes.length = 113 ∧
    sourceRows = 217230 ∧
    targetPairs = 220397 ∧
    targetTriples = 15146 ∧
    targetRepeated = 4595 := by native_decide

theorem marked_cover_bound_verified :
    2*217230 - (220397 - 15146 + 4595) = 224614 ∧
      224614 > 217230 := by decide

end Erdos708.PairOnlyObstruction
