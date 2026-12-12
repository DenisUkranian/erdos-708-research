import IntegerAllocation

/-!
  Independent prime-by-prime assignment to a common set of source rows.
  A matrix entry never exceeds its row's available valuation for that prime.
  Repeated labels and repeated rows are permitted: alignment is by list position.
  This closes the *combinatorial allocation* part, not the open analytic Build.
-/
namespace Erdos708.IntegralBound

inductive MatrixQuota {α β : Type} (rows : List β)
    (capacity : α → β → Int) (demand : α → Int) :
    List α → List (List Int) → Prop where
  | nil : MatrixQuota rows capacity demand [] []
  | cons {p ps allocated rest} :
      QuotaBound allocated (rows.map (capacity p)) →
      allocated.sum = demand p →
      MatrixQuota rows capacity demand ps rest →
      MatrixQuota rows capacity demand (p :: ps) (allocated :: rest)

/-- All independent integer prime-valuation demands can be assigned
simultaneously, without duplicate-label or duplicate-row hypotheses. -/
theorem exists_matrix_quota {α β : Type} (ps : List α) (rows : List β)
    (capacity : α → β → Int) (demand : α → Int)
    (hd : ∀ p ∈ ps, 0 ≤ demand p)
    (hc : ∀ p ∈ ps, ∀ r ∈ rows, 0 ≤ capacity p r)
    (hs : ∀ p ∈ ps, demand p ≤ (rows.map (capacity p)).sum) :
    ∃ matrix : List (List Int), MatrixQuota rows capacity demand ps matrix := by
  induction ps with
  | nil =>
      exact ⟨[], MatrixQuota.nil⟩
  | cons p ps ih =>
      have hp : 0 ≤ demand p := hd p (by simp)
      have hcols : ∀ z ∈ rows.map (capacity p), 0 ≤ z := by
        intro z hz
        obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hz
        exact hc p (by simp) r hr
      have hsupply : demand p ≤ (rows.map (capacity p)).sum := hs p (by simp)
      obtain ⟨allocated, hbounds, hsum⟩ :=
        exists_exact_quota (demand p) (rows.map (capacity p)) hp hcols hsupply
      have hdrest : ∀ q ∈ ps, 0 ≤ demand q := by
        intro q hq
        exact hd q (by simp [hq])
      have hcrest : ∀ q ∈ ps, ∀ r ∈ rows, 0 ≤ capacity q r := by
        intro q hq r hr
        exact hc q (by simp [hq]) r hr
      have hsrest : ∀ q ∈ ps, demand q ≤ (rows.map (capacity q)).sum := by
        intro q hq
        exact hs q (by simp [hq])
      obtain ⟨rest, hrest⟩ := ih hdrest hcrest hsrest
      exact ⟨allocated :: rest, MatrixQuota.cons hbounds hsum hrest⟩

#print axioms exists_matrix_quota
end Erdos708.IntegralBound
