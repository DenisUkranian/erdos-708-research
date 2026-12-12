import FinalReduction

namespace Erdos708.IntegralBound

private theorem mass_sublist {α : Type} (f : α → Int) {xs ys : List α}
    (sub : xs.Sublist ys) (nn : ∀ y ∈ ys, 0 ≤ f y) :
    (xs.map f).sum ≤ (ys.map f).sum := by
  induction sub
  · exact Int.le_refl _
  · rename_i xs ys y _ ih
    have hy := nn y List.mem_cons_self
    have ht := ih (fun z hz => nn z (List.mem_cons_of_mem y hz))
    simp only [List.map_cons, List.sum_cons]
    omega
  · rename_i xs ys y _ ih
    have ht := ih (fun z hz => nn z (List.mem_cons_of_mem y hz))
    simp only [List.map_cons, List.sum_cons]
    omega

private theorem mass_scale {α : Type} (xs : List α) (f : α → Int) (c : Int) :
    (xs.map (fun a => f a * c)).sum = (xs.map f).sum * c := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih, Int.add_mul]

/-- The discarded coordinates are either zero or D. -/
private theorem integral_part_dvd (D : Int) (I : List Nat) (x : Nat → Int) (v : Nat → Nat)
    (box : ∀ i ∈ I, 0 ≤ x i ∧ x i ≤ D) :
    D ∣ (I.map (fun i => x i * (v i : Int))).sum -
      ((fractional D I x).map (fun i => x i * (v i : Int))).sum := by
  unfold fractional
  induction I with
  | nil => simp
  | cons i is ih =>
    have hi := box i List.mem_cons_self
    have ht := ih (fun j hj => box j (List.mem_cons_of_mem i hj))
    simp only [List.filter_cons, Bool.and_eq_true, decide_eq_true_eq]
    split
    · simp only [List.map_cons, List.sum_cons]
      have cancel (a b c : Int) : a + b - (a + c) = b - c := by omega
      rwa [cancel]
    · simp only [List.map_cons, List.sum_cons, Int.add_sub_assoc]
      refine Int.dvd_add ?_ ht
      rcases (show x i = 0 ∨ x i = D by omega) with h | h
      · rw [h, Int.zero_mul]
        exact Int.dvd_zero D
      · rw [h]
        exact Int.dvd_mul_right _ _

/-- In a tight row meeting the fractional columns, their valuation sum is
a strictly positive multiple of the common denominator. -/
theorem fractional_row_mass (D : Int) (I : List Nat) (x : Nat → Int)
    (v : Nat → Nat) (d : Nat) (box : ∀ i ∈ I, 0 ≤ x i ∧ x i ≤ D)
    (tight : (I.map (fun i => x i * (v i : Int))).sum = D * (d : Int))
    (active : ∃ i ∈ fractional D I x, 0 < v i) :
    D ≤ ((fractional D I x).map (fun i => x i * (v i : Int))).sum := by
  have xd : ∀ i ∈ fractional D I x, 0 < x i := by
    intro i hi
    simp only [fractional, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at hi
    exact hi.2.1
  apply Int.le_of_dvd
  · obtain ⟨i, hi, vi⟩ := active
    have lower := mass_sublist (fun j => x j * (v j : Int)) (List.singleton_sublist.mpr hi)
      (fun j hj => Int.mul_nonneg (Int.le_of_lt (xd j hj)) (by omega))
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Int.add_zero] at lower
    exact Int.lt_of_lt_of_le (Int.mul_pos (xd i hi) (show 0 < (v i : Int) by omega)) lower
  · have full : D ∣ (I.map (fun i => x i * (v i : Int))).sum := ⟨d, tight⟩
    have rem := Int.dvd_sub full (integral_part_dvd D I x v box)
    rwa [Int.sub_sub_self] at rem

/-- Charge each basis price to the fractional columns. Working with D times
the mass avoids dividing individual charges or enlarging the denominator. -/
theorem basis_mass (D : Int) (I : List Nat) (x : Nat → Int) (ps bs : List Entry)
    (v : Nat → Nat → Nat) (demand : Nat → Nat) (pos : 0 < D)
    (box : ∀ i ∈ I, 0 ≤ x i ∧ x i ≤ D) (hp : ∀ e ∈ ps, good D e)
    (sub : bs.Sublist ps)
    (tight : ∀ e ∈ bs, (I.map (fun i => x i * (v e.p i : Int))).sum = D * (demand e.p : Int))
    (active : ∀ e ∈ bs, ∃ i ∈ fractional D I x, 0 < v e.p i)
    (slack : ∀ i ∈ fractional D I x, (ps.map (fun e => (v e.p i : Int) * e.z)).sum ≤ D) :
    (bs.map Entry.z).sum ≤ ((fractional D I x).map x).sum := by
  apply Int.le_of_mul_le_mul_right _ pos
  rw [← mass_scale, ← mass_scale]
  apply matrix_bound bs (fractional D I x) _ _ (fun e i => x i * (v e.p i : Int) * e.z)
  · intro e he
    have h := fractional_row_mass D I x (v e.p) (demand e.p) box (tight e he) (active e he)
    rw [mass_scale _ (fun i => x i * (v e.p i : Int)), Int.mul_comm e.z]
    exact Int.mul_le_mul_of_nonneg_right h (hp e (sub.subset he)).1
  · intro i hi
    have hx := (box i (List.mem_filter.mp hi).1).1
    have h := mass_sublist (fun e => (v e.p i : Int) * e.z) sub
      (fun e he => Int.mul_nonneg (by omega) (hp e he).1)
    have paid := Int.mul_le_mul_of_nonneg_right (Int.le_trans h (slack i hi)) hx
    rw [← mass_scale] at paid
    simpa only [Int.mul_assoc, Int.mul_comm (x i)] using paid

end Erdos708.IntegralBound
