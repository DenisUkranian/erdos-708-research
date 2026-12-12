import NarrowReduction
import BaseRangePeriod

/-!
The finite-shift version of NarrowBase.  This does not provide the finite
Hall certificates needed to establish that proposition.
-/
namespace Erdos708.IntegralBound

def NarrowBaseResidue : Prop :=
  ∀ (A : List Nat) (M start : Nat), A.Nodup → 2 ≤ A.length →
    (∀ a ∈ A, 2 ≤ a ∧ a ≤ M) → 2*A.length ≤ M →
    M ≤ 2400 → M < 2*A.length^3 →
    start < product A →
    Covered A.length (product A) (List.range' (start+1) M)

theorem narrowBase_iff_residues : NarrowBase ↔ NarrowBaseResidue := by
  constructor
  · intro h A M start nd hn hbound hdense hsmall hwide hstart
    exact h A M start nd hn hbound hdense hsmall hwide
  · intro checked A M start nd hn hbound hdense hsmall hwide
    have hT : 0 < product A := product_positive A
      (fun a ha => (hbound a ha).1)
    exact covered_all_shifts_of_residues A.length (product A) M hT
      (fun r hr => checked A M r nd hn hbound hdense hsmall hwide hr) start

#print axioms narrowBase_iff_residues
end Erdos708.IntegralBound
