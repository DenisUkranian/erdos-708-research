import LowerIndependent
import Mathlib.Analysis.SpecificLimits.Normed

/-! A prime band with a controlled gap between two groups. The divergence
argument in LowerIndependent.narrow_prime_family also allows a linear
population threshold in the dyadic index. This pays for a second partition
according to the logarithm of the distance from the last prime in L. -/
namespace Erdos708.IntegralBound
open Finset

private theorem rich_shell (l r : ℕ) :
    ∃ (j : ℕ) (P : Finset ℕ), l+(j+1)*r < P.card ∧ (∀ p ∈ P, p.Prime) ∧
      (∀ p ∈ P, Nat.log 2 p = j) ∧ (∀ p ∈ P, ∀ q ∈ P, 4*p ≤ 5*q) := by
  classical
  let K (j : ℕ) := l+(j+1)*r
  let cost (j : ℕ) := (4*K j : ℝ)*(1/2)^j
  have summ : Summable cost := by
    have lin := summable_pow_mul_geometric_of_norm_lt_one 1
      (r := (1/2 : ℝ)) (by norm_num)
    apply ((summable_geometric_two.mul_left (4*((l:ℝ)+r))).add
      (lin.mul_left (4*(r:ℝ)))).congr
    intro j
    dsimp [cost,K]
    push_cast
    ring
  by_contra noBand
  have noLarge (j : ℕ) (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime)
      (hj : ∀ p ∈ P, Nat.log 2 p = j)
      (hrel : ∀ p ∈ P, ∀ q ∈ P, 4*p ≤ 5*q) : P.card ≤ K j :=
    le_of_not_gt fun h => noBand ⟨j,P,h,hp,hj,hrel⟩
  apply not_summable_one_div_on_primes
  refine summable_of_sum_le (c := ∑' j, cost j)
    (Set.indicator_nonneg (fun p _ => by positivity)) ?_
  intro s
  let S := s.filter Nat.Prime
  let dyadic := fun p : ℕ => Nat.log 2 p
  have hS : ∑ p ∈ s, Set.indicator {p | p.Prime} (fun n : ℕ => (1:ℝ)/n) p =
      ∑ p ∈ S, (1:ℝ)/p := by
    simp [S, Finset.sum_filter, Set.indicator_apply]
  rw [hS]
  have shell (j : ℕ) :
      (S.filter (fun p => dyadic p = j)).card ≤ 4*K j := by
    let T : ℕ := 2^j
    let U := S.filter (fun p => dyadic p = j)
    let col := fun p : ℕ => (4*p)/T
    have hT : 0 < T := by dsimp [T]; positivity
    have primeU {p : ℕ} (h : p ∈ U) : p.Prime :=
      (mem_filter.mp (mem_filter.mp h).1).2
    have bounds {p : ℕ} (h : p ∈ U) : T ≤ p ∧ p < 2*T := by
      have hlog : Nat.log 2 p = j := (mem_filter.mp h).2
      have lo := Nat.pow_log_le_self 2 (primeU h).ne_zero
      have hi := Nat.lt_pow_succ_log_self (by decide : 1 < 2) p
      rw [hlog] at lo hi
      simpa [T, pow_succ, Nat.mul_comm] using And.intro lo hi
    have maps : Set.MapsTo col (↑U : Set ℕ) (↑(Ico 4 8 : Finset ℕ) : Set ℕ) := by
      intro p hp
      have hp' : p ∈ U := hp
      have h := bounds hp'
      apply mem_Ico.mpr
      exact ⟨(Nat.le_div_iff_mul_le hT).2 (by omega), (Nat.div_lt_iff_lt_mul hT).2 (by omega)⟩
    change U.card ≤ 4*K j
    rw [Finset.card_eq_sum_card_fiberwise maps]
    have localBound (i : ℕ) (hi : i ∈ Ico 4 8) :
        (U.filter (fun p => col p = i)).card ≤ K j := by
      apply noLarge j _ (fun p hp => primeU (mem_filter.mp hp).1)
        (fun p hp => (mem_filter.mp (mem_filter.mp hp).1).2)
      intro p hp q hq
      have hpCol : (4*p)/T = i := (mem_filter.mp hp).2
      have hqCol : (4*q)/T = i := (mem_filter.mp hq).2
      have lp := Nat.lt_mul_div_succ (4*p) hT
      have rq := Nat.div_mul_le_self (4*q) T
      rw [hpCol] at lp
      rw [hqCol] at rq
      have hi4 : 4 ≤ i := (mem_Ico.mp hi).1
      have hmul := Nat.mul_le_mul_right T (show 4*(i+1) ≤ 5*i by omega)
      have lp4 := Nat.mul_lt_mul_of_pos_left lp (by decide : 0 < 4)
      have rq5 := Nat.mul_le_mul_left 5 rq
      nlinarith
    calc
      _ ≤ ∑ _i ∈ Ico 4 8, K j := sum_le_sum localBound
      _ = _ := by norm_num
  have boundj (j : ℕ) :
      ∑ p ∈ S with dyadic p = j, (1:ℝ)/p ≤ (4*K j : ℝ)*(1/2)^j := by
    have ha (p : ℕ) (hp : p ∈ S.filter (fun p => dyadic p = j)) :
        (1:ℝ)/p ≤ (1/2)^j := by
      have h : Nat.log 2 p = j := (mem_filter.mp hp).2
      have ppos := ((mem_filter.mp (mem_filter.mp hp).1).2).pos
      have lo := Nat.pow_log_le_self 2 (Nat.ne_of_gt ppos)
      rw [h] at lo
      rw [div_pow, one_pow]
      exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast lo)
    calc
      _ ≤ ∑ _p ∈ S.filter (fun p => dyadic p = j), (1/2 : ℝ)^j := sum_le_sum ha
      _ = ((S.filter (fun p => dyadic p = j)).card : ℝ)*(1/2)^j := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast shell j) (by positivity)
  calc
    ∑ p ∈ S, (1:ℝ)/p =
        ∑ j ∈ S.image dyadic, ∑ p ∈ S with dyadic p = j, (1:ℝ)/p :=
      (sum_fiberwise_of_maps_to (fun p hp => mem_image_of_mem dyadic hp) _).symm
    _ ≤ ∑ j ∈ S.image dyadic, (4*K j : ℝ)*(1/2)^j := sum_le_sum (fun j _ => boundj j)
    _ ≤ ∑' j, cost j := summ.sum_le_tsum _ (fun j _ => by positivity)

private theorem first_block (l : ℕ) (P : Finset ℕ) (hle : l ≤ P.card) :
    ∃ L ⊆ P, L.card = l ∧ ∀ p ∈ L, ∀ q ∈ P \ L, p < q := by
  induction l generalizing P with
  | zero => exact ⟨∅,empty_subset _,card_empty,by simp⟩
  | succ l ih =>
    obtain ⟨a,ha,small⟩ := exists_min_image P id (card_pos.mp (by omega))
    obtain ⟨L,hL,hc,ht⟩ := ih (P.erase a) (by rw [card_erase_of_mem ha]; omega)
    have out : a ∉ L := fun h => (mem_erase.mp (hL h)).1 rfl
    refine ⟨insert a L,insert_subset ha (hL.trans (erase_subset _ _)),
      by rw [card_insert_of_notMem out,hc],?_⟩
    intro p hp q hq
    obtain ⟨hP,miss⟩ := mem_sdiff.mp hq
    have ne : q ≠ a := fun e => miss (mem_insert.mpr (.inl e))
    rcases mem_insert.mp hp with eq | h
    · subst p
      exact lt_of_le_of_ne (small q hP) ne.symm
    · exact ht p h q (mem_sdiff.mpr ⟨mem_erase.mpr ⟨ne,hP⟩,
        fun hqL => miss (mem_insert_of_mem hqL)⟩)

private theorem gap_product {p a q u : ℕ} (hp : p ≤ a) (hq : a+2 ≤ q)
    (hu : a+2 ≤ u) (same : Nat.log 2 (q-a) = Nat.log 2 (u-a)) :
    p*u + q < q^2 := by
  have low := Nat.pow_log_le_self 2 (show q-a ≠ 0 by omega)
  have top := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (u-a)
  rw [← same,pow_succ] at top
  let d := q-a
  have large : 1 < d := by unfold d; omega
  have eq : q = a+d := by unfold d; omega
  have sub : u+1 ≤ a+2*d := by unfold d; omega
  have sq : d < d*d := by nlinarith
  rw [eq]
  nlinarith only [Nat.mul_le_mul_left a sub,Nat.mul_le_mul_right u hp,sq]

/-- The right-hand group occupies one dyadic bin of distances from the
largest prime on the left. One prime between the groups is set aside so
the product bound is strict. -/
theorem prime_bands (l r : ℕ) (hl : 0 < l) :
    ∃ L R : Finset ℕ, L.card = l ∧ R.card = r ∧ Disjoint L R ∧
      (∀ p ∈ L ∪ R, Nat.Prime p) ∧ (∀ p ∈ L ∪ R, ∀ q ∈ L ∪ R, 4*p ≤ 5*q) ∧
      (∀ p ∈ L, ∀ q ∈ R, p < q) ∧
      (∀ p ∈ L, ∀ q ∈ R, ∀ u ∈ R, p*u + q < q^2) := by
  obtain ⟨j,P,big,prime,logP,narrow⟩ := rich_shell (l+1) r
  obtain ⟨T,hT,hc,sep⟩ := first_block (l+1) P (by omega)
  obtain ⟨b,hb,high⟩ := exists_max_image T id (card_pos.mp (by omega))
  let L := T.erase b
  have hL : L ⊆ T := erase_subset _ _
  have cardL : L.card = l := by unfold L; rw [card_erase_of_mem hb,hc]; omega
  obtain ⟨a,ha,top⟩ := exists_max_image L id (card_pos.mp (by omega))
  have ab : a < b := lt_of_le_of_ne (high a (hL ha)) (mem_erase.mp ha).1
  let U := P \ T
  have gap (q : ℕ) (hq : q ∈ U) : a+2 ≤ q := by
    have := sep b hb q hq
    omega
  let bin := fun q : ℕ => Nat.log 2 (q-a)
  have many : (j+1)*r < U.card := by
    unfold U
    rw [card_sdiff_of_subset hT,hc]
    omega
  have maps : Set.MapsTo bin (↑U : Set ℕ) (↑(range (j+1)) : Set ℕ) := by
    intro q hq
    have h := logP q (mem_sdiff.mp hq).1
    apply mem_range.mpr
    exact Nat.lt_succ_of_le ((Nat.log_mono_right (Nat.sub_le q a)).trans h.le)
  have rich : ∃ i ∈ range (j+1), r < (U.filter (fun q => bin q = i)).card := by
    by_contra! no
    apply many.not_ge
    rw [card_eq_sum_card_fiberwise maps]
    calc
      _ ≤ ∑ _i ∈ range (j+1), r := sum_le_sum no
      _ = _ := by simp
  obtain ⟨i,_,pop⟩ := rich
  obtain ⟨R,hR,cardR⟩ := exists_subset_card_eq pop.le
  have hRU : R ⊆ U := hR.trans (filter_subset _ _)
  have all : L ∪ R ⊆ P := union_subset (hL.trans hT) (hRU.trans sdiff_subset)
  have before (p : ℕ) (hp : p ∈ L) (q : ℕ) (hq : q ∈ R) :=
    sep p (hL hp) q (hRU hq)
  refine ⟨L,R,cardL,cardR,disjoint_left.mpr (fun p hp hq => (before p hp p hq).false),
    fun p hp => prime p (all hp), fun p hp q hq => narrow p (all hp) q (all hq),before,?_⟩
  intro p hp q hq u hu
  exact gap_product (top p hp) (gap q (hRU hq)) (gap u (hRU hu))
    ((mem_filter.mp (hR hq)).2.trans (mem_filter.mp (hR hu)).2.symm)

#print axioms prime_bands
end Erdos708.IntegralBound
