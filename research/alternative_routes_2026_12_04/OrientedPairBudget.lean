import Std
import Lean

namespace Erdos708.OrientedPairBudget

private theorem distinct_subset_length {xs ys : List Nat}
    (distinct : xs.Nodup) (contained : xs ⊆ ys) :
    xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨fresh, tailDistinct⟩ := List.nodup_cons.mp distinct
    have present : x ∈ ys := contained (by simp)
    have rest : xs ⊆ ys.erase x := by
      intro y hy
      have different : y ≠ x := by
        intro same
        subst y
        exact fresh hy
      exact (List.mem_erase_of_ne different).mpr (contained (by simp [hy]))
    have count := ih tailDistinct rest
    have oneRemoved := List.length_erase_of_mem present
    have positive := List.length_pos_of_mem present
    simp only [List.length_cons]
    omega

/-- A nonempty group of pairs has an extra vertex beyond its distinct heads. -/
theorem extra_vertex (pairs : List (Nat × Nat)) (vertices : List Nat)
    (nonempty : pairs ≠ [])
    (increasing : ∀ e ∈ pairs, e.1 < e.2)
    (headsDistinct : (pairs.map Prod.snd).Nodup)
    (endpointsPresent : ∀ e ∈ pairs, e.1 ∈ vertices ∧ e.2 ∈ vertices) :
    pairs.length + 1 ≤ vertices.length := by
  let least := pairs.minOn Prod.snd nonempty
  have leastPresent : least ∈ pairs := List.minOn_mem
  have lower : ∀ e ∈ pairs, least.2 ≤ e.2 := by
    intro e he
    exact List.apply_minOn_le_of_mem he
  have fresh : least.1 ∉ pairs.map Prod.snd := by
    intro overlap
    obtain ⟨e, he, equal⟩ := List.mem_map.mp overlap
    have low := lower e he
    have strict := increasing least leastPresent
    omega
  have distinct : (least.1 :: pairs.map Prod.snd).Nodup :=
    List.nodup_cons.mpr ⟨fresh, headsDistinct⟩
  have contained : least.1 :: pairs.map Prod.snd ⊆ vertices := by
    intro v hv
    rcases List.mem_cons.mp hv with rfl | head
    · exact (endpointsPresent least leastPresent).1
    · rcases List.mem_map.mp head with ⟨e, he, rfl⟩
      exact (endpointsPresent e he).2
  simpa [Nat.add_comm] using distinct_subset_length distinct contained

/-- Keep one copy per vertex. The site and all duplicate requests fit the pair budget. -/
theorem site_budget (pairs : List (Nat × Nat)) (vertices : List Nat)
    (nonempty : pairs ≠ [])
    (increasing : ∀ e ∈ pairs, e.1 < e.2)
    (headsDistinct : (pairs.map Prod.snd).Nodup)
    (endpointsPresent : ∀ e ∈ pairs, e.1 ∈ vertices ∧ e.2 ∈ vertices) :
    1 + (2 * pairs.length - vertices.length) ≤ pairs.length := by
  have extra := extra_vertex pairs vertices nonempty increasing headsDistinct endpointsPresent
  have positive : 0 < pairs.length := by
    cases pairs with
    | nil => exact (nonempty rfl).elim
    | cons _ _ => simp
  omega

#print axioms extra_vertex
#print axioms site_budget
end Erdos708.OrientedPairBudget
