import CapShiftBill
import CapShiftRecurrence
import CapShiftTail

/-! A simultaneous lower and upper estimate by induction on the prime cutoff.
The G term at quotient length zero is bounded below by minus one.
This lets the same finite telescoping identity handle the entire tail. -/
namespace Erdos708.IntegralBound.CapShift
open Finset

def bill (N r : Nat) := ((below r).map (priceTail N)).sum

def Paid (r : Nat) := ∀ s N, 0 < N → r ≤ N+1 → 1 - bill N r ≤ F (below r) s N
def Gained (r : Nat) := ∀ s N, 0 < N → gain r N ≤ G (below r) s N

theorem nonnegative_F (h : LargeCutoff) (s N r : Nat) (paid : Paid r) :
    0 ≤ F (below r) s N := by
  have full := fun p => mem_below p r
  have eq := source_eq (below r) r N full
  by_cases ex : ∃ q, Nat.Prime q ∧ r ≤ q ∧ q ≤ N
  · obtain ⟨q,pq,rq,qn⟩ := ex
    have pay := paid s N (pq.pos.trans_le qn) (by omega)
    by_cases easy : N < 9 ∨ (below r).length < ((range (N/3+1)).filter Nat.Prime).card + 2
    · have b : bill N r ≤ 1 := cheap_bill N r _ (below_nd r) full ⟨q,pq,rq,qn⟩ easy
      linarith
    · have m := h s N r _ (below_nd _) full (by omega) (by omega) ⟨q,pq,rq,qn⟩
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

theorem gains_zero_or_pos (p : Nat) (g : Gained p) (s t : Nat) :
    -1 ≤ G (below p) s t ∧ (0 < t → 0 ≤ G (below p) s t) := by
  by_cases ht : t = 0
  · subst t
    exact ⟨G_zero _ _, by omega⟩
  have lo := (gain_nonneg p t).trans (g s t (by omega))
  exact ⟨le_trans (by norm_num) lo, fun _ => lo⟩

theorem price_paid (p N s : Nat) (pp : Nat.Prime p) (fit : p ≤ N) (g : Gained p) :
    -priceTail N p ≤
      1/2 * G (below p) (s/p) (N/p) + 1/4 * G (below p) (s/(p^2)) (N/(p^2)) - 1/4 := by
  have one := (gains_zero_or_pos p g (s/p) (N/p)).2
    (Nat.div_pos fit pp.pos)
  obtain ⟨nn,two⟩ := gains_zero_or_pos p g (s/(p^2)) (N/(p^2))
  have large (h : p*p ≤ N) := two (Nat.div_pos (by rwa [pow_two]) (pow_pos pp.pos _))
  unfold priceTail
  split
  · split
    · next h => linarith [large h]
    · linarith
  · next h =>
    have hp : 5 ≤ p := by
      by_contra! lt
      have e : p = 4 := by omega
      subst p
      exact (by decide : ¬Nat.Prime 4) pp
    obtain ⟨sm,mid,hi⟩ := paid_large_prime p N (s/p) hp fit g
    split
    · next h => linarith [sm h]
    · split
      · next h =>
        by_cases sq : p*p ≤ N
        · linarith [large sq, hi h]
        · linarith [mid h (by omega)]
      · linarith

theorem f_induction (p : Nat) (pp : Nat.Prime p) (f : Paid p) (g : Gained p) :
    Paid (p+1) := by
  intro s N hn fit
  have recu := F_step s N p (s+N+2) (below p) pp
    (by simp [mem_below]) (fun q hq => ((mem_below q p).mp hq).1) (by omega)
  have tail := two_powers (s+N)
    (fun j => G (below p) (s/p^(j+1)) (N/p^(j+1))) 1 (by norm_num)
    (fun _ => (gains_zero_or_pos p g _ _).1)
  have payment := price_paid p N s pp (by omega) g
  have old := f s N hn (by omega)
  simp only [bill,below,if_pos pp,List.map_cons,List.sum_cons]
  simp only [Nat.zero_add, pow_one] at tail
  unfold bill at old
  linarith

theorem g_induction (p : Nat) (pp : Nat.Prime p)
    (f : Paid p) (g : Gained p) (nn : ∀ a n, 0 ≤ F (below p) a n) : Gained (p+1) := by
  intro s N hn
  have recu := G_step s N p (s+N+2) (below p) pp
    (by simp [mem_below]) (fun q hq => ((mem_below q p).mp hq).1) (by omega)
  have tail := two_powers (s+N)
    (fun j => F (below p) (s/p^(j+1)) (N/p^(j+1))) 0 le_rfl
    (fun _ => by rw [neg_zero]; exact nn _ _)
  have old := g s N hn
  simp only [Nat.zero_add, pow_one] at tail
  have lo : gain p N + 1/2 * F (below p) (s/p) (N/p) +
      1/4 * F (below p) (s/(p^2)) (N/(p^2)) ≤ G (p::below p) s N := by linarith
  rw [below, if_pos pp]
  apply le_trans _ lo
  have a := nn (s/p) (N/p)
  have b := nn (s/(p^2)) (N/(p^2))
  by_cases h2 : p = 2
  · subst p
    have c : below 2 = [] := by decide
    rw [c] at a b ⊢
    have e (h : 2 ≤ N) := F_empty (s/2) (N/2) (by omega : 0 < N/2)
    have e' (h : 4 ≤ N) := F_empty (s/(2^2)) (N/(2^2)) (by norm_num; omega : 0 < N/(2^2))
    by_cases hi : 4 ≤ N
    · have := e (by omega)
      have := e' hi
      unfold gain
      split_ifs <;> first | omega | linarith
    · by_cases mid : 2 ≤ N
      · have := e mid
        unfold gain
        split_ifs <;> first | omega | linarith
      · unfold gain
        split_ifs <;> first | omega | linarith
  by_cases h3 : p = 3
  · subst p
    by_cases high : 6 ≤ N
    · have m := f (s/3) (N/3) (by omega) (by omega)
      have bnd : bill (N/3) 3 ≤ 1/2 := by
        rw [bill, show below 3 = [2] by decide]
        simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil, add_zero,priceTail]
        split_ifs <;> first | omega | norm_num
      unfold gain
      split_ifs <;> first | omega | linarith
    · unfold gain
      split_ifs <;> first | omega | linarith
  have hp := pp.two_le
  have eq : gain (p+1) N = gain p N := by
    unfold gain
    simp only [show 2 < p+1 by omega, show 3 < p+1 by omega, show 2 < p by omega,
      show 3 < p by omega]
  rw [eq]
  linarith

/-- Induct on the cutoff, keeping estimates at all interval lengths. -/
theorem fg_induction (h : LargeCutoff) (r : Nat) : Paid r ∧ Gained r := by
  induction r with
  | zero =>
    constructor
    · intro s N hn _
      simp [bill, below, F_empty s N hn]
    · intro s N hn
      simp [below, gain, G_empty s N hn]
  | succ p ih =>
    by_cases pp : Nat.Prime p
    · exact ⟨f_induction p pp ih.1 ih.2, g_induction p pp ih.1 ih.2
        (fun s N => nonnegative_F h s N p ih.1)⟩
    have eq : below (p+1) = below p := by simp [below, pp]
    have h2 : p ≠ 2 := fun e => pp (e.symm ▸ Nat.prime_two)
    have h3 : p ≠ 3 := fun e => pp (e.symm ▸ Nat.prime_three)
    constructor
    · intro s N hn fit
      simp only [bill,eq]
      exact ih.1 s N hn (by omega)
    · intro s N hn
      have same : gain (p+1) N = gain p N := by
        simp only [gain, show 2 < p+1 ↔ 2 < p by omega, show 3 < p+1 ↔ 3 < p by omega]
      rw [same,eq]
      exact ih.2 s N hn

theorem cutoff_of_large (h : LargeCutoff) : Cutoff := by
  intro s N r ps nd full
  have perm := (List.perm_ext_iff_of_nodup nd (below_nd r)).mpr
    (fun p => by rw [mem_below, full])
  have eq : prob ps = prob (below r) := by
    funext i
    exact (perm.map (fun p => (1/2:ℚ)^(i.factorization p))).prod_eq
  rw [eq,source_eq _ r N (fun p => mem_below p r)]
  have pf := nonnegative_F h s N r (fg_induction h r).1
  unfold F at pf
  change _ ≤ W (below r) s N
  linarith

theorem capped_of_large (h : LargeCutoff) : CappedGap :=
  capped_of_cutoff (cutoff_of_large h)

#print axioms fg_induction
#print axioms capped_of_large
end Erdos708.IntegralBound.CapShift
