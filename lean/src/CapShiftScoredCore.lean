import CapShiftWeighted

/-! A second estimate on F accumulated at long lengths. The old estimate
still handles low cutoffs and supplies the induction step for G. -/
namespace Erdos708.IntegralBound.CapShift
open Finset

def Scored : Prop :=
  ∀ (s t p : Nat) (ps : List Nat), ps.Nodup →
    (∀ q, q ∈ ps ↔ Nat.Prime q ∧ q < p) → 13 < p → t < p →
    1 ≤ t → t ≤ 300 → 1 + 2 * score t ≤ G ps s t

def Credited (r : Nat) := ∀ s N, 100000 ≤ N → r ≤ N+1 →
  1 + ((below r).map (tip N)).sum ≤ F (below r) s N

private theorem tip_paid (hc : Scored) (p N s : Nat) (pp : Nat.Prime p) (fit : p ≤ N)
    (hn : 100000 ≤ N) (g : Gained p) :
    tip N p ≤ 1/2 * G (below p) (s/p) (N/p) +
      1/4 * G (below p) (s/(p^2)) (N/(p^2)) - 1/4 := by
  have old := price_paid p N s pp fit g
  by_cases high : N/301 < p
  · have lp : N/p ≤ 300 := by
      have : N/p < 301 := (Nat.div_lt_iff_lt_mul pp.pos).mpr (by omega)
      omega
    have best := hc (s/p) (N/p) p _ (below_nd p) (fun q => mem_below q p) (by omega)
      (by omega) (Nat.div_pos fit pp.pos) lp
    have rest := (gains_zero_or_pos p g (s/(p^2)) (N/(p^2))).1
    simp only [tip,credit,if_pos high,if_neg (show ¬ p ≤ 3 by omega),sub_zero]
    split
    · next cheap =>
      rw [priceTail,if_neg (show ¬ p ≤ 3 by omega),if_neg (show ¬ N < 9 by omega),
        if_pos cheap,neg_zero] at old
      exact max_le old (by linarith)
    · linarith
  · have cheap : p ≤ N/3 := by omega
    apply le_trans _ old
    simp only [tip,credit,if_neg high,priceTail,if_neg (show ¬ N < 9 by omega),if_pos cheap]
    split_ifs <;> norm_num

private theorem credit_step (hc : Scored) (p : Nat) (pp : Nat.Prime p)
    (c : Credited p) (g : Gained p) : Credited (p+1) := by
  intro s N hn fit
  have recu := F_step s N p (s+N+2) (below p) pp
    (by simp [mem_below]) (fun q hq => ((mem_below q p).mp hq).1) (by omega)
  have tail := two_powers (s+N)
    (fun j => G (below p) (s/p^(j+1)) (N/p^(j+1))) 1 (by norm_num)
    (fun _ => (gains_zero_or_pos p g _ _).1)
  have payment := tip_paid hc p N s pp (by omega) hn g
  have old := c s N hn (by omega)
  simp only [below,if_pos pp,List.map_cons,List.sum_cons]
  simp only [Nat.zero_add,pow_one] at tail
  linarith

theorem nonnegative_F_scored (h : SmallArithmetic) (hl : Weighted)
    (s N r : Nat) (f : Paid r) (c : Credited r) : 0 ≤ F (below r) s N := by
  have full := fun p => mem_below p r
  have eq := source_eq (below r) r N full
  by_cases ex : ∃ q, Nat.Prime q ∧ r ≤ q ∧ q ≤ N
  · obtain ⟨q,pq,rq,qn⟩ := ex
    have cut : r ≤ N := rq.trans qn
    by_cases easy : N < 9 ∨ (below r).length < (scalarPrimes (N/3)).card + 2
    · have b : bill N r ≤ 1 := cheap_bill N r _ (below_nd r) full ⟨q,pq,rq,qn⟩ easy
      linarith [f s N (pq.pos.trans_le qn) (by omega)]
    have count : (scalarPrimes (N/3)).card + 2 ≤ (below r).length := by omega
    have lt : N/3 < r := by
      by_contra! small
      have inc : (below r).toFinset ⊆ scalarPrimes (N/3) := by
        intro p hp
        obtain ⟨pp,pr⟩ := (full p).mp (List.mem_toFinset.mp hp)
        exact scalarPrimes_mem.mpr ⟨pp,by omega⟩
      have le := card_le_card inc
      rw [List.toFinset_card_of_nodup (below_nd r)] at le
      omega
    by_cases big : 100000 ≤ N
    · exact (tip_sum hl N r big lt cut).trans (c s N big (by omega))
    have inc : (below r).toFinset ⊆ scalarPrimes N := by
      intro p hp
      obtain ⟨pp,pr⟩ := (full p).mp (List.mem_toFinset.mp hp)
      exact scalarPrimes_mem.mpr ⟨pp,by omega⟩
    have le := card_le_card inc
    rw [List.toFinset_card_of_nodup (below_nd r)] at le
    obtain ⟨k,hk,ok⟩ := h N (by omega) (by omega) (count.trans le)
    have m := line_shift s N r _ k (below_nd r) full (by omega) cut lt
      (scalarLine_mono hk count le ok)
    rw [eq] at m
    change _ ≤ W (below r) s N at m
    unfold F
    linarith
  · have z : (∑ i ∈ Ioc 0 N, mask (large r) (prob (below r)) i) = 0 := by
      apply sum_eq_zero
      intro i hi
      have ni : ¬ large r i := by
        rintro ⟨q,pq,rq,dq⟩
        have b := mem_Ioc.mp hi
        exact ex ⟨q,pq,rq,(Nat.le_of_dvd b.1 dq).trans b.2⟩
      simp [mask,ni]
    rw [eq] at z
    have nn : 0 ≤ W (below r) s N := sum_nonneg fun _ _ => prob_nn _ _
    unfold F
    linarith


theorem scored_induction (h : SmallArithmetic) (hl : Weighted) (hc : Scored) (r : Nat) :
    Paid r ∧ Gained r ∧ Credited r := by
  induction r with
  | zero =>
    refine ⟨?_,?_,?_⟩
    · intro s N hn _
      simp [bill, below, F_empty s N hn]
    · intro s N hn
      simp [below, gain, G_empty s N hn]
    · intro s N hn _
      simp [below, F_empty s N (by omega)]
  | succ p ih =>
    obtain ⟨f,g,c⟩ := ih
    by_cases pp : Nat.Prime p
    · exact ⟨f_induction p pp f g, g_induction p pp f g
        (fun s N => nonnegative_F_scored h hl s N p f c), credit_step hc p pp c g⟩
    have eq : below (p+1) = below p := by simp [below, pp]
    have h2 : p ≠ 2 := fun e => pp (e.symm ▸ Nat.prime_two)
    have h3 : p ≠ 3 := fun e => pp (e.symm ▸ Nat.prime_three)
    refine ⟨?_,?_,?_⟩
    · intro s N hn fit
      simp only [bill,eq]
      exact f s N hn (by omega)
    · intro s N hn
      have same : gain (p+1) N = gain p N := by
        simp only [gain, show 2 < p+1 ↔ 2 < p by omega, show 3 < p+1 ↔ 3 < p by omega]
      rw [same,eq]
      exact g s N hn
    · intro s N hn fit
      rw [eq]
      exact c s N hn (by omega)

theorem cutoff_of_scored (h : SmallArithmetic) (hl : Weighted) (hc : Scored) : Cutoff := by
  intro s N r ps nd full
  have perm := (List.perm_ext_iff_of_nodup nd (below_nd r)).mpr
    (fun p => by rw [mem_below, full])
  have eq : prob ps = prob (below r) := by
    funext i
    exact (perm.map (fun p => (1/2:ℚ)^(i.factorization p))).prod_eq
  rw [eq,source_eq _ r N (fun p => mem_below p r)]
  obtain ⟨f,_,c⟩ := scored_induction h hl hc r
  have pf := nonnegative_F_scored h hl s N r f c
  unfold F at pf
  change _ ≤ W (below r) s N
  linarith

theorem capped_of_scored (h : SmallArithmetic) (hl : Weighted) (hc : Scored) : CappedGap :=
  capped_of_cutoff (cutoff_of_scored h hl hc)

#print axioms capped_of_scored
end Erdos708.IntegralBound.CapShift
