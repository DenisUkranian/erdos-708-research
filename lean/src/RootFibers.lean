import RootCharge
import RootGap

namespace Erdos708.IntegralBound.Root
open Finset
noncomputable section

def cofactors (M : ℕ) := (Ioc 0 M).filter fun d => d*d ≤ M
def fiber (P : Finset ℕ) (M d : ℕ) :=
  (P.filter fun q => M < q*q ∧ q*d ≤ M).image fun q => q*d

private theorem restrict_cap (P : Finset ℕ) (z : ℕ → ℝ) (M d : ℕ)
    (h : ∀ q ∈ P, q ∣ d → q*q ≤ M) :
    hotCapped (small P M) z d = hotCapped P z d := by
  apply sum_subset (filter_subset _ _)
  intro q m out
  have nd : ¬ q ∣ d := fun e => out (mem_filter.mpr ⟨m,h q m e⟩)
  simp [Nat.factorization_eq_zero_of_not_dvd nd]

theorem fiber_bound (P : Finset ℕ) (z : ℕ → ℝ) (M : ℕ)
    (pr : ∀ p ∈ P, p.Prime) (nn : ∀ p ∈ P, 0 ≤ z p) :
    excess P z M - excess (small P M) z M ≤
      ∑ d ∈ cofactors M, ((fiber P M d).card : ℝ) * layer (hotCapped P z d) := by
  let f (d a : ℕ) := if a ∈ fiber P M d then layer (hotCapped P z d) else 0
  have pos (d a) : 0 ≤ f d a := by
    unfold f layer
    split
    · exact le_min zero_le_one (le_max_right _ _)
    · exact le_rfl
  unfold excess
  rw [← sum_sub_distrib]
  apply le_trans (b := ∑ a ∈ Ioc 0 M, ∑ d ∈ cofactors M, f d a)
  · apply sum_le_sum
    intro a ha
    obtain ⟨ap,am⟩ := mem_Ioc.mp ha
    by_cases all : ∀ q ∈ P, q ∣ a → q*q ≤ M
    · rw [restrict_cap P z M a all,sub_self]
      exact sum_nonneg fun d _ => pos d a
    push Not at all
    obtain ⟨q,m,dv,large⟩ := all
    obtain ⟨d,rfl⟩ := dv
    have dp := Nat.pos_of_mul_pos_left ap
    have dq : d ≤ q := by
      by_contra! l
      exact large.not_ge ((Nat.mul_le_mul_left q l.le).trans am)
    have dm := (Nat.mul_le_mul_right d dq).trans am
    have mem : d ∈ cofactors M := mem_filter.mpr
      ⟨mem_Ioc.mpr ⟨dp,(Nat.le_mul_of_pos_left d (pr q m).pos).trans am⟩,dm⟩
    have hit : q*d ∈ fiber P M d := mem_image.mpr ⟨q,mem_filter.mpr ⟨m,large,am⟩,rfl⟩
    apply le_trans _ (single_le_sum (f := fun i => f i (q*d)) (fun i _ => pos i _) mem)
    simp only [f,if_pos hit]
    have eq := restrict_cap P z M d (fun p _ hp =>
      Nat.mul_self_le_mul_self (Nat.le_of_dvd dp hp) |>.trans dm)
    have lo := hotCapped_mono (small P M) z (fun p h => nn p (mem_filter.mp h).1)
      d (q*d) dp ap (dvd_mul_left _ _)
    rw [eq] at lo
    have hi : hotCapped P z (q*d) ≤ hotCapped P z d + 1 := by
      unfold hotCapped
      rw [← sum_erase_add _ _ m, ← sum_erase_add P (fun p => min 1 (z p * (d.factorization p:ℝ))) m]
      rw [add_assoc]
      apply add_le_add
      · apply sum_le_sum
        intro p hp
        simp [Nat.factorization_mul (pr q m).ne_zero dp.ne', (pr q m).factorization,
          Ne.symm (mem_erase.mp hp).1]
      · exact (min_le_left _ _).trans (le_add_of_nonneg_left
          (le_min zero_le_one (mul_nonneg (nn q m) (by positivity))))
    unfold layer
    apply le_min
    · apply sub_le_iff_le_add.mpr
      apply max_le <;> linarith [le_max_left (hotCapped (small P M) z (q*d)-2) 0,
        le_max_right (hotCapped (small P M) z (q*d)-2) 0]
    · apply sub_le_iff_le_add.mpr
      apply max_le <;> linarith [le_max_right (hotCapped (small P M) z (q*d)-2) 0,
        le_max_left (hotCapped P z d-1) 0,le_max_right (hotCapped P z d-1) 0]
  · rw [sum_comm]
    apply sum_le_sum
    intro d _
    unfold f
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card
      (fun _ h => (mem_filter.mp h).2))) (le_min zero_le_one (le_max_right _ _))


/-- The sieve only has to supply lists for cofactors of positive weight. -/
structure Lists (P : Finset ℕ) (z : ℕ → ℝ) (M s L : ℕ) (B : ℕ → Finset ℕ) : Prop where
  sites : ∀ d ∈ cofactors M, ∀ x ∈ B d, x ∈ Ioc s (s+M) ∧ d ∣ x
  many : ∀ d ∈ cofactors M, 1 < hotCapped P z d → (fiber P M d).card ≤ L * (B d).card
  overlap : ∀ x ∈ Ioc s (s+M), ((cofactors M).filter fun d => x ∈ B d).card ≤ L

theorem sieve_bound (P : Finset ℕ) (z : ℕ → ℝ) (M s L : ℕ) (B : ℕ → Finset ℕ)
    (pr : ∀ p ∈ P, p.Prime) (nn : ∀ p ∈ P, 0 ≤ z p) (ls : Lists P z M s L B) :
    excess P z M - excess (small P M) z M ≤ (L:ℝ)^2 * cost P z M s := by
  let w (a : ℕ) := layer (hotCapped P z a)
  have wp (a) : 0 ≤ w a := le_min zero_le_one (le_max_right _ _)
  let I := Ioc s (s+M)
  let D := cofactors M
  apply (fiber_bound P z M pr nn).trans
  apply le_trans (b := (L:ℝ) * ∑ d ∈ D, ∑ x ∈ I, if x ∈ B d then w x else 0)
  · rw [mul_sum]
    apply sum_le_sum
    intro d hd
    rw [← sum_filter,show I.filter (fun x => x ∈ B d) = B d from by
      ext x
      exact mem_filter.trans ⟨And.right,fun h => ⟨(ls.sites d hd x h).1,h⟩⟩]
    by_cases high : 1 < hotCapped P z d
    · have cnt : ((fiber P M d).card:ℝ) ≤ (L:ℝ) * (B d).card := by
        exact_mod_cast ls.many d hd high
      apply (mul_le_mul_of_nonneg_right cnt (wp d)).trans
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      rw [← nsmul_eq_mul,← sum_const]
      apply sum_le_sum
      intro x hx
      obtain ⟨i,v⟩ := ls.sites d hd x hx
      have h := hotCapped_mono P z nn d x (mem_Ioc.mp (mem_filter.mp hd).1).1
        ((Nat.zero_le s).trans_lt (mem_Ioc.mp i).1) v
      exact min_le_min le_rfl (max_le_max (sub_le_sub h le_rfl) le_rfl)
    · have e : layer (hotCapped P z d) = 0 := by
        rw [layer,max_eq_right (sub_nonpos.mpr (le_of_not_gt high)),min_eq_right zero_le_one]
      rw [e,mul_zero]
      exact mul_nonneg (Nat.cast_nonneg _) (sum_nonneg fun x _ => wp x)
  · rw [sum_comm,sq,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    unfold cost
    rw [mul_sum]
    apply sum_le_sum
    intro x hx
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (ls.overlap x hx)) (wp x)

end
end Erdos708.IntegralBound.Root
