import Lean

/-!
Greedy allocation of integer prime-valuation capacity across rows.
No Mathlib and no assumption about the unresolved Build obligation.
-/
namespace Erdos708.IntegralBound

/-- The two lists have equal lengths, and each assigned entry lies
between zero and the corresponding capacity. -/
inductive QuotaBound : List Int → List Int → Prop
  | nil : QuotaBound [] []
  | cons : ∀ {a c : Int} {ys xs : List Int},
      0 ≤ a → a ≤ c → QuotaBound ys xs → QuotaBound (a :: ys) (c :: xs)

private theorem sum_nonneg (xs : List Int)
    (h : ∀ x ∈ xs, 0 ≤ x) : 0 ≤ xs.sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx : 0 ≤ x := h x (by simp)
    have ht := ih (fun y hy => h y (by simp [hy]))
    simp only [List.sum_cons]
    omega

def splitQuota : Int → List Int → List Int
  | _, [] => []
  | demand, cap :: caps =>
      min demand cap :: splitQuota (demand - min demand cap) caps

theorem splitQuota_bounds (demand : Int) (caps : List Int)
    (hd : 0 ≤ demand)
    (hc : ∀ c ∈ caps, 0 ≤ c) :
    QuotaBound (splitQuota demand caps) caps := by
  induction caps generalizing demand with
  | nil => exact QuotaBound.nil
  | cons c caps ih =>
    have hhead : 0 ≤ c := hc c (by simp)
    have htail : ∀ x ∈ caps, 0 ≤ x := by
      intro x hx
      exact hc x (by simp [hx])
    have h0 : 0 ≤ min demand c := by omega
    have h1 : min demand c ≤ c := by omega
    have hremain : 0 ≤ demand - min demand c := by omega
    change QuotaBound (min demand c :: splitQuota (demand - min demand c) caps)
      (c :: caps)
    exact QuotaBound.cons h0 h1 (ih (demand - min demand c) hremain htail)

theorem splitQuota_sum_min (demand : Int) (caps : List Int)
    (hd : 0 ≤ demand)
    (hc : ∀ c ∈ caps, 0 ≤ c) :
    (splitQuota demand caps).sum = min demand caps.sum := by
  induction caps generalizing demand with
  | nil =>
    simp only [splitQuota, List.sum_nil]
    omega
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
    omega

theorem exists_exact_quota (demand : Int) (caps : List Int)
    (hd : 0 ≤ demand)
    (hc : ∀ c ∈ caps, 0 ≤ c)
    (hcap : demand ≤ caps.sum) :
    ∃ assigned : List Int,
      QuotaBound assigned caps ∧ assigned.sum = demand := by
  refine ⟨splitQuota demand caps, splitQuota_bounds demand caps hd hc, ?_⟩
  rw [splitQuota_sum_min demand caps hd hc]
  omega

#print axioms splitQuota_bounds
#print axioms splitQuota_sum_min
#print axioms exists_exact_quota

end Erdos708.IntegralBound
