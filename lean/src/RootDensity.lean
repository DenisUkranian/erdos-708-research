import RootMoments

namespace Erdos708.IntegralBound.Root
open Finset Filter
open scoped Classical
noncomputable section

theorem freq_cost (P : Finset ℕ) (z : ℕ → ℝ) (M s p j t : ℕ)
    (pr : ∀ q ∈ P, Nat.Prime q) (unit : ∀ q ∈ P, 0 ≤ z q ∧ z q ≤ 1)
    (m : p ∈ P) (high : 1001/1000 < z p * j) (fit : t*t ≤ M/p^j)
    (big : 1/10000 ≤ freq ((P.erase p).filter (· ≤ t)) z) :
    ((M/p^j:ℕ):ℝ) ≤ 30000 * cost P z M s := by
  let U := (P.erase p).filter (· ≤ t)
  have sub : U ⊆ P.erase p := filter_subset _ _
  have po := pr p m
  have pp := pow_pos po.pos j
  have g (r) (hr : r ∈ U) : r.Prime ∧ r ≤ t :=
    ⟨pr _ (mem_erase.mp (sub hr)).2,(mem_filter.mp hr).2⟩
  let α := (1/10000) / freq U z
  have fp : 0 < freq U z := lt_of_lt_of_le (by norm_num) big
  have ap : 0 ≤ α := by unfold α; positivity
  have al : α ≤ 1 := (div_le_one fp).mpr big
  let w := fun r => α*z r
  have u (r) (hr : r ∈ U) : 0 ≤ w r ∧ w r ≤ z r := by
    have h := (unit r (mem_erase.mp (sub hr)).2).1
    exact ⟨mul_nonneg ap h,mul_le_of_le_one_left h al⟩
  have f : freq U w = 1/10000 := by
    have e : freq U w = α * freq U z := by simp [freq,w,mul_sum,mul_div_assoc]
    exact e.trans (div_mul_cancel₀ _ fp.ne')
  have l := collision_bound M s _ t U w pp fit g
    (fun r hr => ⟨(u r hr).1,(u r hr).2.trans (unit r (mem_erase.mp (sub hr)).2).2⟩)
  rw [f] at l
  have b : (∑ x ∈ Ioc s (s+M), min 1 (∑ r ∈ U, term (p^j) w x r)) ≤ cost P z M s := by
    apply sum_le_sum
    intro x hx
    apply min_le_min le_rfl
    by_cases dv : p^j ∣ x
    · have xp := (Nat.zero_le s).trans_lt (mem_Ioc.mp hx).1
      have vp := (po.pow_dvd_iff_le_factorization xp.ne').mp dv
      have sat := high.trans_le (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr vp) (unit p m).1)
      unfold hotCapped
      rw [← sum_erase_add _ _ m,min_eq_left (by linarith : (1:ℝ) ≤ z p * (x.factorization p:ℝ)),
        add_sub_cancel_right]
      apply le_trans _ (le_max_left _ _)
      apply le_trans _ (sum_le_sum_of_subset_of_nonneg sub (fun r h _ =>
        le_min zero_le_one (mul_nonneg (unit r (mem_erase.mp h).2).1 (by positivity))))
      apply sum_le_sum
      intro r hr
      obtain ⟨rn,rl⟩ := unit r (mem_erase.mp (sub hr)).2
      unfold term
      split
      · rename_i d
        have a : 1 ≤ x.factorization r := ((g r hr).1.pow_dvd_iff_le_factorization xp.ne').mp
          (by simpa using (dvd_mul_left r (p^j)).trans d : r^1 ∣ x)
        exact (u r hr).2.trans (le_min rl (le_mul_of_one_le_right rn (by exact_mod_cast a)))
      · exact le_min zero_le_one (mul_nonneg rn (by positivity))
    · have a : ∀ r, ¬ p^j*r ∣ x := fun r h => dv ((dvd_mul_right _ _).trans h)
      simpa only [term,if_neg (a _),sum_const_zero] using
        (le_max_right (hotCapped P z x-1) (0:ℝ))
  linarith [Nat.cast_nonneg (α := ℝ) (M/p^j)]

theorem freq_quiet (P : Finset ℕ) (z : ℕ → ℝ) (M p j t : ℕ)
    (pr : ∀ q ∈ P, Nat.Prime q) (unit : ∀ q ∈ P, 0 ≤ z q ∧ z q ≤ 1)
    (ht : 3 ≤ t) (fit : 9*(t*t) ≤ M/p^j)
    (sz : (t:ℝ)*t ≤ 100 * ((smooth t).card:ℝ))
    (sm : freq ((P.erase p).filter (· ≤ t)) z ≤ 1/10000) :
    (t:ℝ)*t ≤ 200 * ((quiet P z M p j).card:ℝ) := by
  let V := P.erase p
  have nn := fun r h => (unit r (mem_erase.mp (show r ∈ V from h)).2).1
  obtain ⟨q,qp,ne,q3⟩ : ∃ q : ℕ, q.Prime ∧ p ≠ q ∧ q ≤ 3 := by
    by_cases h : p = 2
    · exact ⟨3,by decide,by omega,le_rfl⟩
    · exact ⟨2,by decide,h,by decide⟩
  have small : mass V z q ≤ 1/8 := by
    rw [prime_mass V z qp]
    split
    · rename_i h
      have l : z q / q ≤ freq (V.filter (· ≤ t)) z :=
        single_le_sum (f := fun r => z r / r) (fun r m =>
          div_nonneg (nn r (mem_filter.mp m).1) (by positivity)) (mem_filter.mpr ⟨h,q3.trans ht⟩)
      have a := (div_le_iff₀ (by exact_mod_cast qp.pos : 0 < (q:ℝ))).mp (l.trans sm)
      linarith [show (q:ℝ) ≤ 3 by exact_mod_cast q3]
    · norm_num
  let Y := (smooth t).filter fun v => mass V z v ≤ 1/4
  have inc : Y.image (fun v => q^2*v) ⊆ quiet P z M p j := by
    intro x h
    obtain ⟨v,hv,rfl⟩ := mem_image.mp h
    obtain ⟨i,w⟩ := mem_filter.mp hv
    obtain ⟨pos,le⟩ := mem_Ioc.mp (mem_filter.mp i).1
    have q2 : q^2 ≤ 9 := Nat.pow_le_pow_left q3 2
    have pp := pow_pos qp.pos 2
    refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨Nat.mul_pos pp pos,(Nat.mul_le_mul q2 le).trans fit⟩,
      ?_,q,qp,ne,dvd_mul_right _ _⟩
    rw [mass_mul _ _ pp.ne' pos.ne',sq,mass_mul _ _ qp.ne_zero qp.ne_zero]
    change mass V z q + mass V z q + mass V z v ≤ _
    linarith
  have cnt := card_le_card inc
  rw [card_image_of_injective _ (fun _ _ h => Nat.eq_of_mul_eq_mul_left (pow_pos qp.pos 2) h)] at cnt
  have b := smooth_mass t V z (fun r h => pr r (mem_erase.mp h).2) nn
  have a : (∑ _v ∈ smooth t, (1:ℝ)) ≤ ∑ v ∈ smooth t,
      ((if mass V z v ≤ 1/4 then (1:ℝ) else 0) + 4*mass V z v) := by
    apply sum_le_sum
    intro v _
    have l : 0 ≤ mass V z v := sum_nonneg fun r hr => mul_nonneg (nn r hr) (by positivity)
    split <;> linarith
  rw [sum_const,nsmul_eq_mul,mul_one,sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul,
    mul_one,← mul_sum] at a
  have c := b.trans (mul_le_mul_of_nonneg_left sm (by positivity))
  have y := Nat.cast_le (α := ℝ) |>.mpr cnt
  unfold Y at y
  linarith

end
end Erdos708.IntegralBound.Root
