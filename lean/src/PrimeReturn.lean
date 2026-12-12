import WeightedRows


/-! Large prime labels may all land on the same interval site. The increase
of the hinge still pays nine tenths for each distinct label. -/
namespace Erdos708.IntegralBound.Root
open Finset
noncomputable section

def small (P : Finset ℕ) (M : ℕ) := P.filter fun p => p*p ≤ M
def lights (P : Finset ℕ) (z : ℕ → ℝ) (M : ℕ) :=
  (small P M).filter fun p => 19/20 ≤ z p

def large (P : Finset ℕ) (z : ℕ → ℝ) (M : ℕ) :=
  P.filter fun q => M < q*q ∧ 19/20 ≤ z q ∧ ∃ p ∈ lights P z M, p*q ≤ M

def paid (P : Finset ℕ) (z : ℕ → ℝ) (M : ℕ) :=
  lights P z M ∪ large P z M

def gain (P : Finset ℕ) (z : ℕ → ℝ) (M s : ℕ) :=
  ∑ x ∈ Ioc s (s+M), (max (hotCapped P z x - 1) 0 -
    max (hotCapped (small P M) z x - 1) 0)

theorem paid_mem (P : Finset ℕ) (z : ℕ → ℝ) (M p q : ℕ)
    (hp : p ∈ P) (hq : q ∈ P) (zp : 19/20 ≤ z p) (zq : 19/20 ≤ z q)
    (h : p*q ≤ M) : p ∈ paid P z M := by
  by_cases l : p*p ≤ M
  · exact mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr ⟨hp,l⟩,zp⟩)
  have pq : q ≤ p := le_of_not_gt fun hq' => l ((Nat.mul_le_mul_left p hq'.le).trans h)
  exact mem_union_right _ (mem_filter.mpr ⟨hp,by omega,zp,q,
    mem_filter.mpr ⟨mem_filter.mpr ⟨hq,(Nat.mul_le_mul_right q pq).trans h⟩,zq⟩,
    by rw [mul_comm];exact h⟩)

private theorem base_weight (P : Finset ℕ) (z : ℕ → ℝ) (hz : ∀ p ∈ P, 0 ≤ z p)
    (p x : ℕ) (hp : p ∈ P) (pr : p.Prime) (high : 19/20 ≤ z p)
    (hx : 0 < x) (div : p ∣ x) :
    19/20 ≤ hotCapped P z x := by
  refine le_trans ?_ (hotCapped_mono P z hz p x pr.pos hx div)
  unfold hotCapped
  rw [← sum_erase_add _ _ hp,pr.factorization_self,Nat.cast_one,mul_one]
  exact le_add_of_nonneg_of_le (sum_nonneg fun r hr =>
    le_min zero_le_one (mul_nonneg (hz _ (mem_erase.mp hr).2) (by positivity)))
    (le_min (by norm_num) high)

theorem large_return (P : Finset ℕ) (z : ℕ → ℝ) (M s : ℕ)
    (pr : ∀ p ∈ P, Nat.Prime p) (hz : ∀ p ∈ P, 0 ≤ z p) :
    9/10 * ((large P z M).card : ℝ) ≤ gain P z M s := by
  let Q := large P z M
  let L := small P M
  let I := Ioc s (s+M)
  have wit (q : ℕ) (hq : q ∈ Q) :
      ∃ x ∈ I, q ∣ x ∧ 19/20 ≤ hotCapped L z x := by
    obtain ⟨mq,_,_,p,hp,fit⟩ := mem_filter.mp hq
    obtain ⟨pl,wp⟩ := mem_filter.mp hp
    have sub : L ⊆ P := filter_subset _ _
    have pp := pr p (sub pl)
    have pos := Nat.mul_pos pp.pos (pr q mq).pos
    let x := (s/(p*q)+1)*(p*q)
    have a : s < x := (Nat.div_lt_iff_lt_mul pos).mp (Nat.lt_succ_self _)
    have b : x ≤ s+M := by
      unfold x
      rw [Nat.succ_mul]
      exact Nat.add_le_add (Nat.div_mul_le_self _ _) fit
    have d : p*q ∣ x := dvd_mul_left _ _
    exact ⟨x,mem_Ioc.mpr ⟨a,b⟩,(dvd_mul_left _ _).trans d,
      base_weight L z (fun r hr => hz r (sub hr)) p x pl pp wp (by omega)
        ((dvd_mul_right _ _).trans d)⟩
  choose! f hf dv rich using wit
  let D := fun x => Q.filter (fun q => f q = x)
  have one (x : ℕ) (hx : x ∈ I) :
      9/10 * ((D x).card : ℝ) ≤ max (hotCapped P z x - 1) 0 - max (hotCapped L z x - 1) 0 := by
    have pos : 0 < x := (Nat.zero_le s).trans_lt (mem_Ioc.mp hx).1
    have sub : L ∪ D x ⊆ P := union_subset (filter_subset _ _)
      ((filter_subset _ _).trans (filter_subset _ _))
    have dis : Disjoint L (D x) := by
      refine disjoint_left.mpr fun q ql qd => ?_
      exact (not_lt.mpr (mem_filter.mp ql).2) (mem_filter.mp (mem_filter.mp qd).1).2.1
    have u : hotCapped L z x + 19/20 * ((D x).card : ℝ) ≤ hotCapped P z x := by
      have inc : hotCapped (L ∪ D x) z x ≤ hotCapped P z x :=
        sum_le_sum_of_subset_of_nonneg sub (fun q hq _ =>
          le_min zero_le_one (mul_nonneg (hz _ hq) (by positivity)))
      unfold hotCapped at *
      rw [sum_union dis] at inc
      apply le_trans _ inc
      apply add_le_add le_rfl
      rw [mul_comm, ← nsmul_eq_mul, ← sum_const]
      apply sum_le_sum
      intro q hq
      obtain ⟨m,e⟩ := mem_filter.mp hq
      have w : q ∣ x := e ▸ dv q m
      have pq := pr q (mem_filter.mp m).1
      have v := (Nat.factorization_le_iff_dvd pq.ne_zero pos.ne').mpr w q
      rw [pq.factorization_self] at v
      have v' : (1:ℝ) ≤ x.factorization q := by exact_mod_cast v
      exact le_min (by norm_num) (by nlinarith [(mem_filter.mp m).2.2.1,hz q (mem_filter.mp m).1])
    have c : 0 ≤ ((D x).card : ℝ) := by positivity
    rw [le_sub_iff_add_le]
    rcases max_choice (hotCapped L z x - 1) 0 with e|e
    · rw [e]; exact le_max_of_le_left (by linarith)
    rw [e]
    by_cases h : (D x).Nonempty
    · obtain ⟨q,m⟩ := h
      have k : (1:ℝ) ≤ (D x).card := by exact_mod_cast card_pos.mpr ⟨q,m⟩
      obtain ⟨mq,eq⟩ := mem_filter.mp m
      have r := rich q mq
      rw [eq] at r
      exact le_max_of_le_left (by linarith)
    · rw [not_nonempty_iff_eq_empty.mp h];simp
  have cnt : (∑ x ∈ I, (D x).card) = Q.card := card_eq_sum_card_fiberwise hf |>.symm
  unfold gain
  apply le_trans _ (sum_le_sum one)
  rw [← mul_sum, ← Nat.cast_sum,cnt]

end
end Erdos708.IntegralBound.Root
