import StockValues
import StockDisjoint

/-! Sum the stock terms by their distinct source integers, leaving
room for the additional term at four times a prime power. -/
namespace Erdos708.IntegralBound
open Finset

private def indexOfTerm (t : Nat × Nat × Nat) := stockIndex t.1 t.2.1 t.2.2

private def triples (M : Nat) (ps : List Nat) :=
  (ps.toFinset ×ˢ ps.toFinset ×ˢ (List.range' 2 (M-1)).toFinset).filter
    (fun t => indexOfTerm t ≤ M)

private theorem parts {t : Nat × Nat × Nat} {M : Nat} {ps : List Nat}
    (ht : t ∈ triples M ps) :
    t.1 ∈ ps ∧ t.2.1 ∈ ps ∧ 2 ≤ t.2.2 ∧ indexOfTerm t ≤ M := by
  simp only [triples, mem_filter, mem_product, List.mem_toFinset, List.mem_range'_1] at ht
  exact ⟨ht.1.1, ht.1.2.1, ht.1.2.2.1, ht.2⟩

private theorem index_subset (M : Nat) (ps : List Nat) (pr : ∀ q ∈ ps, Nat.Prime q) :
    (triples M ps).image indexOfTerm ⊆ (List.range' 1 M).toFinset := by
  intro x hx
  obtain ⟨⟨q,p,j⟩,ht,rfl⟩ := mem_image.mp hx
  obtain ⟨hq,hp,_,le⟩ := parts ht
  rw [List.mem_toFinset, List.mem_range'_1]
  refine ⟨?_,by omega⟩
  change 0 < stockIndex q p j
  unfold stockIndex
  split
  · exact pow_pos (pr p hp).pos _
  · exact Nat.mul_pos (pow_pos (pr p hp).pos _) (pr q hq).pos

theorem stock_as_sum (M : Nat) (D : Int) (ps : List Nat) (z : Nat → Nat)
    (pos : 0 < D) (nd : ps.Nodup) (pr : ∀ q ∈ ps, Nat.Prime q)
    (zp : ∀ q ∈ ps, (z q : Int) ≤ D) :
    (ps.map (stockSum M D ps z)).sum =
      ∑ i ∈ (triples M ps).image indexOfTerm, priceGap D ps z i := by
  have inj : Set.InjOn indexOfTerm (triples M ps : Set (Nat × Nat × Nat)) := by
    rintro ⟨q,p,j⟩ h ⟨a,b,i⟩ h' eq
    obtain ⟨hq,hp,hj,_⟩ := parts h
    obtain ⟨ha,hb,hi,_⟩ := parts h'
    obtain ⟨rfl,rfl,rfl⟩ := stock_inj (pr q hq) (pr p hp) (pr a ha) (pr b hb) hj hi eq
    rfl
  rw [sum_image inj, triples, sum_filter, sum_product, ← List.sum_toFinset _ nd]
  refine sum_congr rfl ?_
  intro q hq
  rw [stockSum, ← List.sum_toFinset _ nd, sum_product]
  refine sum_congr rfl ?_
  intro p hp
  rw [stockBase, ← List.sum_toFinset _ (List.nodup_range' 1)]
  refine sum_congr rfl ?_
  intro j hj
  exact stock_value M D ps z q p j pos nd pr zp (List.mem_toFinset.mp hq)
    (List.mem_toFinset.mp hp) (List.mem_range'_1.mp (List.mem_toFinset.mp hj)).1

theorem stock_budget (M : Nat) (D : Int) (ps : List Nat) (z : Nat → Nat)
    (pos : 0 < D) (nd : ps.Nodup) (pr : ∀ q ∈ ps, Nat.Prime q)
    (zp : ∀ q ∈ ps, (z q : Int) ≤ D) :
    (ps.map (stockSum M D ps z)).sum ≤ ((List.range' 1 M).map (priceGap D ps z)).sum := by
  rw [stock_as_sum M D ps z pos nd pr zp, ← List.sum_toFinset _ (List.nodup_range' 1)]
  exact sum_le_sum_of_subset_of_nonneg (index_subset M ps pr)
    (fun i _ _ => gap_nonneg D ps z i)

theorem four_budget (M : Nat) (D : Int) (ps : List Nat) (z : Nat → Nat) (p : Nat)
    (pos : 0 < D) (nd : ps.Nodup) (pr : ∀ q ∈ ps, Nat.Prime q)
    (zp : ∀ q ∈ ps, (z q : Int) ≤ D) (hp : p ∈ ps)
    (k : Nat) (hk : 2 ≤ k) (fit : 4*p^k ≤ M) (h2 : 2 ∈ ps) (hne : p ≠ 2)
    (z2 : 2*(z 2 : Int) ≤ D) (hz : D ≤ (k : Int)*z p) :
    (ps.map (stockSum M D ps z)).sum + min (D-2*(z 2 : Int)) (min ((k : Int)*z p) (2*D)-D)
    ≤ ((List.range' 1 M).map (priceGap D ps z)).sum := by
  let S := (triples M ps).image indexOfTerm
  have dis : 4*p^k ∉ S := by
    intro h
    obtain ⟨⟨q,b,j⟩,ht,eq⟩ := mem_image.mp h
    obtain ⟨hq,hb,hj,_⟩ := parts ht
    exact four_disjoint (pr q hq) (pr b hb) (pr p hp) hne hj hk eq
  have inc : insert (4*p^k) S ⊆ (List.range' 1 M).toFinset := by
    apply insert_subset _ (index_subset M ps pr)
    have h0 := pow_pos (pr p hp).pos k
    rw [List.mem_toFinset, List.mem_range'_1]
    omega
  have pay := sum_le_sum_of_subset_of_nonneg inc
    (fun i _ _ => gap_nonneg D ps z i)
  rw [sum_insert dis] at pay
  rw [stock_as_sum M D ps z pos nd pr zp, ← List.sum_toFinset _ (List.nodup_range' 1), add_comm]
  exact le_trans (add_le_add_left (four_value D ps z p k pos nd pr h2 hp hne z2 hz) _) pay

#print axioms stock_budget
noncomputable def twiceRepeated (M : ℕ) : Finset ℕ := by
  classical
  exact (Ioc 0 M).filter fun x => ∃ p q, p ≠ q ∧ 2 ≤ x.factorization p ∧ 2 ≤ x.factorization q

theorem double_budget (M : Nat) (D : Int) (ps : List Nat) (z : Nat → Nat)
    (pos : 0 < D) (nd : ps.Nodup) (pr : ∀ q ∈ ps, Nat.Prime q)
    (zp : ∀ q ∈ ps, (z q : Int) ≤ D) :
    (ps.map (stockSum M D ps z)).sum + (∑ i ∈ twiceRepeated M, priceGap D ps z i) ≤
      ((List.range' 1 M).map (priceGap D ps z)).sum := by
  classical
  let S := (triples M ps).image indexOfTerm
  have dis : Disjoint S (twiceRepeated M) := by
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨⟨q,b,j⟩,ht,rfl⟩ := mem_image.mp hx
    obtain ⟨hq,hb,hj,_⟩ := parts ht
    obtain ⟨p,r,ne,a,c⟩ := (mem_filter.mp hy).2
    have eq := stock_repeated (pr q hq) (pr b hb) hj
    exact ne (((eq p).mp a).symm.trans ((eq r).mp c))
  have inc : S ∪ twiceRepeated M ⊆ (List.range' 1 M).toFinset := by
    apply union_subset (index_subset M ps pr)
    intro x h
    obtain ⟨l,r⟩ := mem_Ioc.mp (mem_filter.mp h).1
    rw [List.mem_toFinset,List.mem_range'_1]
    omega
  rw [stock_as_sum M D ps z pos nd pr zp,← sum_union dis,
    ← List.sum_toFinset _ (List.nodup_range' 1)]
  exact sum_le_sum_of_subset_of_nonneg inc (fun i _ _ => gap_nonneg D ps z i)

#print axioms four_budget
end Erdos708.IntegralBound
