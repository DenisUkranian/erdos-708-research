import FinalReduction

/-! Collect residual costs by occurrences, including repeated prime factors
in a row and repeated rows. Distinctness is needed only for the prime labels. -/
namespace Erdos708.IntegralBound

def pricedRow (z c : Nat → Nat) (xs : List Nat) : Row :=
  ⟨↑(xs.map z).sum, ↑(xs.map c).sum⟩

private def counted (c : Nat → Nat) (xs : List Nat) (p : Nat) : Int :=
  ↑(xs.count p * c p)

/-- A single occurrence contributes at most once across all tracked labels. -/
private theorem counted_cons (c : Nat → Nat) (x : Nat) (xs labels : List Nat)
    (nd : labels.Nodup) :
    (labels.map (counted c (x::xs))).sum = (labels.map (counted c xs)).sum +
      (if x ∈ labels then (c x : Int) else 0) := by
  induction labels with
  | nil => simp
  | cons p ps ih =>
    obtain ⟨miss,nd'⟩ := List.nodup_cons.mp nd
    simp only [List.map_cons, List.sum_cons]
    rw [ih nd']
    have step : counted c (x::xs) p =
        counted c xs p + (if x = p then (c x : Int) else 0) := by
      by_cases eq : x = p
      · subst x
        simp [counted, Nat.add_mul]
      · simp [counted, eq]
    simp only [step, List.mem_cons]
    by_cases eq : x = p
    · subst x
      simp [miss]
      omega
    · simp only [eq, if_false, false_or]
      omega

private theorem counted_le (c : Nat → Nat) (xs labels : List Nat)
    (nd : labels.Nodup) :
    (labels.map (counted c xs)).sum ≤ ((xs.map c).sum : Int) := by
  induction xs with
  | nil =>
    clear nd
    induction labels with
    | nil => simp
    | cons p ps ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [show counted c [] p = 0 by simp [counted], Int.zero_add]
      exact ih
  | cons x xs ih =>
    rw [counted_cons c x xs labels nd, List.map_cons, List.sum_cons, Int.natCast_add]
    split <;> omega

private theorem sum_append_cost (xs ys : List Nat) :
    (xs ++ ys).sum = xs.sum + ys.sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih, Nat.add_assoc]

private theorem total_charges (rs : List (List Nat)) (z c : Nat → Nat) :
    ((rs.map (pricedRow z c)).map Row.charge).sum = ((rs.flatten.map c).sum : Int) := by
  induction rs with
  | nil => simp
  | cons xs rs ih =>
    simp only [List.map_cons, List.sum_cons, List.flatten_cons, List.map_append,
      sum_append_cost, Int.natCast_add, ih]
    rfl

/-- The sum of the residuals is paid by the charges on the source factors
if every tracked prime occurs at least as often as its demand. -/
theorem collect_residuals (D : Int) (ps : List Entry) (rs : List (List Nat))
    (z c E : Nat → Nat) (nd : (ps.map Entry.p).Nodup)
    (share : ∀ e ∈ ps, (↑(E e.p * c e.p) : Int) = residual D e)
    (demand : ∀ e ∈ ps, E e.p ≤ rs.flatten.count e.p) :
    (ps.map (residual D)).sum ≤ ((rs.map (pricedRow z c)).map Row.charge).sum := by
  rw [total_charges]
  refine Int.le_trans ?_ (counted_le c rs.flatten (ps.map Entry.p) nd)
  rw [List.map_map]
  apply sum_le
  intro e he
  rw [← share e he]
  exact Int.ofNat_le.mpr (Nat.mul_le_mul_right (c e.p) (demand e he))

#print axioms collect_residuals
end Erdos708.IntegralBound
