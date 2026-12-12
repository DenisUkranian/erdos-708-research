import Lean

/-!
  Elementary allocation of an integer prime-exponent demand among source rows.
  This is a missing *algebraic* ingredient for building the `alloc` matrix
  of Erdos 708. No distinctness of the source rows or capacities is needed.

  A demand E can be divided among a list of available nonnegative p-adic
  exponents v_p(a) whenever their sum is at least E. The result is a
  componentwise bounded allocation with exactly E units assigned.

  Pure Lean (no Mathlib), intended for Lean 4.19. NOT compiled in this turn.
-/

namespace Erdos708.IntegralBound

private theorem sum_nonneg (xs : List Int)
    (h : ∀ x ∈ xs, 0 ≤ x) : 0 ≤ xs.sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx : 0 ≤ x := h x (by simp)
    have ht := ih (fun y hy => h y (by simp [hy]))
    simp only [List.sum_cons]
    omega

/-- Greedy allocation. With nonnegative demand and capacities, the first
    row receives `min demand capacity` and the remainder passes to the tail. -/
def splitQuota : Int → List Int → List Int
  | _, [] => []
  | demand, cap :: caps =>
      min demand cap :: splitQuota (demand - min demand cap) caps

/-- No row is allocated more than its given exponent capacity. -/
theorem splitQuota_bounds (demand : Int) (caps : List Int)
    (hd : 0 ≤ demand)
    (hc : ∀ c ∈ caps, 0 ≤ c) :
    List.Forall₂ (fun assigned cap => 0 ≤ assigned ∧ assigned ≤ cap)
      (splitQuota demand caps) caps := by
  induction caps generalizing demand with
  | nil => simp [splitQuota]
  | cons c caps ih =>
    have hhead : 0 ≤ c := hc c (by simp)
    have htail : ∀ x ∈ caps, 0 ≤ x := by
      intro x hx
      exact hc x (by simp [hx])
    have ht : 0 ≤ min demand c ∧ min demand c ≤ c := by omega
    have hremain : 0 ≤ demand - min demand c := by omega
    change List.Forall₂ (fun assigned cap => 0 ≤ assigned ∧ assigned ≤ cap)
      (min demand c :: splitQuota (demand - min demand c) caps) (c :: caps)
    exact List.Forall₂.cons ht (ih (demand - min demand c) hremain htail)

/-- A global identity: greedy allocation consumes the minimum of the
    demanded amount and the sum of available capacities. -/
theorem splitQuota_sum_min (demand : Int) (caps : List Int)
    (hd : 0 ≤ demand)
    (hc : ∀ c ∈ caps, 0 ≤ c) :
    (splitQuota demand caps).sum = min demand caps.sum := by
  induction caps generalizing demand with
  | nil => simp [splitQuota, hd]
  | cons c caps ih =>
    have hhead : 0 ≤ c := hc c (by simp)
    have htail : ∀ x ∈ caps, 0 ≤ x := by
      intro x hx
      exact hc x (by simp [hx])
    have hn := sum_nonneg caps htail
    have hremain : 0 ≤ demand - min demand c := by omega
    have hrest := ih (demand - min demand c) hremain htail
    simp only [splitQuota, List.sum_cons]
    rw [hrest]
    by_cases hle : demand ≤ c
    · have he : min demand c = demand := min_eq_left hle
      rw [he]
      omega
    · have he : min demand c = c := min_eq_right (by omega : c ≤ demand)
      rw [he]
      omega

/-- For an available supply that dominates the target exponent, construct
    an exact bounded integer allocation, even with repeated capacities. -/
theorem exists_exact_quota (demand : Int) (caps : List Int)
    (hd : 0 ≤ demand)
    (hc : ∀ c ∈ caps, 0 ≤ c)
    (hcap : demand ≤ caps.sum) :
    ∃ assigned : List Int,
      List.Forall₂ (fun a c => 0 ≤ a ∧ a ≤ c) assigned caps ∧
      assigned.sum = demand := by
  refine ⟨splitQuota demand caps, splitQuota_bounds demand caps hd hc, ?_⟩
  rw [splitQuota_sum_min demand caps hd hc]
  exact min_eq_left hcap

#print axioms splitQuota_bounds
#print axioms splitQuota_sum_min
#print axioms exists_exact_quota

end Erdos708.IntegralBound