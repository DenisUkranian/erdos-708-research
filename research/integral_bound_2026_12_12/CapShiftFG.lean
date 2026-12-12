import CapShiftScalar

namespace Erdos708.IntegralBound.CapShift
open Finset
open scoped Classical

/-- Scalar condition restricted to cutoffs with at least two included
primes above N/3 and a nonsmooth number to compare. -/
def LargeCutoff : Prop :=
  ∀ (s N r : Nat) (ps : List Nat), ps.Nodup →
    (∀ p, p ∈ ps ↔ Nat.Prime p ∧ p < r) → 9 ≤ N →
    ((range (N/3+1)).filter Nat.Prime).card + 2 ≤ ps.length →
    (∃ q, Nat.Prime q ∧ r ≤ q ∧ q ≤ N) →
    (∑ i ∈ Ioc 0 N, mask (large r) (prob ps) i) ≤
      ∑ i ∈ Ioc s (s+N), prob ps i

def smooth (ps : List Nat) (x : Nat) := ∀ q, Nat.Prime q → q ∣ x → q ∈ ps

def W (ps : List Nat) (s N : Nat) := ∑ x ∈ Ioc s (s+N), prob ps x
noncomputable def B (ps : List Nat) (N : Nat) :=
  ∑ x ∈ Ioc 0 N, mask (smooth ps) (prob ps) x
noncomputable def F (ps : List Nat) (s N : Nat) := B ps N - W ps 0 N + W ps s N
noncomputable def G (ps : List Nat) (s N : Nat) := B ps N + W ps 0 N - W ps s (N+1)

end Erdos708.IntegralBound.CapShift
