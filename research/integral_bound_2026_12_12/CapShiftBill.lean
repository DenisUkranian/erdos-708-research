import CapShiftFG

/-! The small primes and at most one prime above N/3 fit in the
unit constant of the lower scalar recurrence. -/
namespace Erdos708.IntegralBound.CapShift
open Finset

def priceTail (N p : Nat) : ℚ :=
  if p ≤ 3 then (if p*p ≤ N then 1/4 else 1/2)
  else if N < 9 then 1/4 else if p ≤ N/3 then 0 else 1/2

private theorem tail_bounds (N p : Nat) : 0 ≤ priceTail N p ∧ priceTail N p ≤ 1/2 := by
  unfold priceTail
  split_ifs <;> norm_num

private theorem small_bill (N q : Nat) (ps : Finset Nat) (small : N < 9)
    (hq : Nat.Prime q) (le : q ≤ N) (pr : ∀ p ∈ ps, Nat.Prime p ∧ p < q) :
    ∑ p ∈ ps, priceTail N p ≤ 1 := by
  have nn := fun p => (tail_bounds N p).1
  have q7 : q ≤ 7 := by
    by_contra! h
    have eq : q = 8 := by omega
    rw [eq] at hq
    norm_num at hq
  by_cases hN : 7 ≤ N
  · have sub : ps ⊆ {2,3,5} := by
      intro p hp
      obtain ⟨pp,lt⟩ := pr p hp
      have hi : p ≤ 6 := by omega
      interval_cases p <;> (norm_num at pp <;> norm_num)
    apply le_trans (sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => nn i))
    have h4 : 2*2 ≤ N := by omega
    have h9 : ¬ 3*3 ≤ N := by omega
    simp only [sum_insert (by decide : 2 ∉ ({3,5} : Finset Nat)),
      sum_insert (by decide : 3 ∉ ({5} : Finset Nat)), sum_singleton, priceTail, h4, h9, small]
    norm_num
  · have q5 : q ≤ 5 := by
      by_contra! h
      have eq : q = 6 := by omega
      rw [eq] at hq
      norm_num at hq
    have sub : ps ⊆ {2,3} := by
      intro p hp
      obtain ⟨pp,lt⟩ := pr p hp
      have hi : p ≤ 4 := by omega
      interval_cases p <;> (norm_num at pp <;> norm_num)
    apply le_trans (sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => nn i))
    rw [sum_insert (by decide : 2 ∉ ({3} : Finset Nat)), sum_singleton]
    linarith [(tail_bounds N 2).2, (tail_bounds N 3).2]

theorem cheap_bill (N r : Nat) (ps : List Nat) (nd : ps.Nodup)
    (full : ∀ p, p ∈ ps ↔ Nat.Prime p ∧ p < r)
    (ex : ∃ q, Nat.Prime q ∧ r ≤ q ∧ q ≤ N)
    (cnt : N < 9 ∨ ps.length < ((Finset.range (N/3+1)).filter Nat.Prime).card + 2) :
    (ps.map (priceTail N)).sum ≤ 1 := by
  rw [← List.sum_toFinset _ nd]
  by_cases small : N < 9
  · obtain ⟨q,pq,rq,qN⟩ := ex
    apply small_bill N q ps.toFinset small pq qN
    intro p hp
    obtain ⟨pp,lt⟩ := (full p).mp (List.mem_toFinset.mp hp)
    exact ⟨pp,by omega⟩
  let low := ps.toFinset.filter (fun p => p ≤ N/3)
  let high := ps.toFinset.filter (fun p => ¬ p ≤ N/3)
  have lone : high.card ≤ 1 := by
    by_cases hr : r ≤ N/3+1
    · have em : high = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro p hp
        obtain ⟨hp,gt⟩ := mem_filter.mp hp
        have lt := ((full p).mp (List.mem_toFinset.mp hp)).2
        omega
      rw [em,card_empty]
      omega
    · have sub : (range (N/3+1)).filter Nat.Prime ⊆ low := by
        intro p hp
        obtain ⟨mem,pp⟩ := mem_filter.mp hp
        have lt := mem_range.mp mem
        exact mem_filter.mpr ⟨List.mem_toFinset.mpr ((full p).mpr ⟨pp,by omega⟩),by omega⟩
      have eq : low.card + high.card = ps.toFinset.card := card_filter_add_card_filter_not _
      rw [List.toFinset_card_of_nodup nd] at eq
      have h := card_le_card sub
      omega
  have hi : ∑ p ∈ high, priceTail N p ≤ 1/2 := by
    apply le_trans (sum_le_card_nsmul high _ (1/2) (fun p _ => (tail_bounds N p).2))
    rw [nsmul_eq_mul]
    exact mul_le_of_le_one_left (by norm_num) (by exact_mod_cast lone)
  have lo : ∑ p ∈ low, priceTail N p ≤ 1/2 := by
    have sub : low.filter (fun p => p ≤ 3) ⊆ {2,3} := by
      intro p hp
      obtain ⟨hp,le⟩ := mem_filter.mp hp
      have two := ((full p).mp (List.mem_toFinset.mp (mem_filter.mp hp).1)).1.two_le
      simp only [mem_insert,mem_singleton]
      omega
    have vanish : ∀ p ∈ low, priceTail N p ≠ 0 → p ≤ 3 := by
      intro p hp ne
      by_contra h
      exact ne (by simp [priceTail, h, small, (mem_filter.mp hp).2])
    rw [← sum_filter_of_ne vanish]
    apply le_trans (sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => (tail_bounds N i).1))
    rw [sum_insert (by decide : 2 ∉ ({3} : Finset Nat)), sum_singleton]
    have h4 : 2*2 ≤ N := by omega
    have h9 : 3*3 ≤ N := by omega
    simp only [priceTail, h4, h9]
    norm_num
  rw [← sum_filter_add_sum_filter_not ps.toFinset (fun p => p ≤ N/3)]
  change low.sum _ + high.sum _ ≤ 1
  linarith

#print axioms cheap_bill
end Erdos708.IntegralBound.CapShift
