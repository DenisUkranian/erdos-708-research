import FinalReduction

/-!
Logical equivalence audit.  The forward implication does NOT construct
Inputs; the Build obligation is vacuous if IntervalClaim holds outright.
-/
namespace Erdos708.IntegralBound

theorem covered_of_divisor {n T U : Nat} {I : List Nat}
    (hUT : U ∣ T) (h : Covered n T I) : Covered n U I := by
  obtain ⟨B, hB, hn, hc, hdiv⟩ := h
  exact ⟨B, hB, hn, hc, Nat.dvd_trans hUT hdiv⟩

theorem baseRange_of_intervalClaim (h : IntervalClaim) : BaseRange := by
  intro A M start nd hn hbound _ _
  exact h A M start nd (by omega) hbound

theorem build_of_intervalClaim (h : IntervalClaim) : Build := by
  intro A M start nd hn hbound _ _ T hdiv _ hfail
  have hc := h A M start nd (by omega) hbound
  have hT := covered_of_divisor hdiv hc
  exact False.elim (hfail hT)

theorem intervalClaim_iff_baseRange_and_Build :
    IntervalClaim ↔ BaseRange ∧ Build := by
  constructor
  · intro h
    exact ⟨baseRange_of_intervalClaim h, build_of_intervalClaim h⟩
  · intro h
    exact reduction h.1 h.2

#print axioms intervalClaim_iff_baseRange_and_Build

end Erdos708.IntegralBound
