import RootBalance

namespace Erdos708.IntegralBound.Root
open Finset Filter
open scoped Classical
noncomputable section

/-- The cofactor contains a second squared prime. Prices at the first
prime are ignored when measuring the cofactor. -/
def quiet (P : Finset ℕ) (z : ℕ → ℝ) (M p j : ℕ) :=
  (Ioc 0 (M/p^j)).filter fun d => mass (P.erase p) z d ≤ 1/2 ∧
    ∃ q : ℕ, q.Prime ∧ p ≠ q ∧ q^2 ∣ d

private theorem twice {q x : ℕ} (pr : q.Prime) (pos : 0 < x) (dv : q^2 ∣ x) :
    2 ≤ x.factorization q := by
  have h := (Nat.factorization_le_iff_dvd (pow_ne_zero 2 pr.ne_zero) pos.ne').mpr dv q
  simpa [pr.factorization_pow] using h

theorem quiet_scaled (P : Finset ℕ) (z : ℕ → ℝ) (M p j : ℕ)
    (m : p ∈ P) (pr : p.Prime) (unit : ∀ q ∈ P, 0 ≤ z q ∧ z q ≤ 1)
    (ε : ℝ) (he : 0 < ε) (le : ε ≤ 1/2) (high : 1+ε < z p * j) :
    ε * ((quiet P z M p j).card:ℝ) ≤ extraLoss P z M := by
  let U := quiet P z M p j
  let f := fun d => p^j*d
  have pp := pow_pos pr.pos j
  have j2 : 2 ≤ j := by
    have hi := (unit p m).2
    by_contra! lo
    rcases (show j = 0 ∨ j = 1 by omega) with rfl|rfl <;> norm_num at high <;> linarith
  have sub : U.image f ⊆ twiceRepeated M := by
    intro x hx
    obtain ⟨d,md,rfl⟩ := mem_image.mp hx
    obtain ⟨i,_,q,pq,ne,dv⟩ := mem_filter.mp md
    obtain ⟨dp,fit⟩ := mem_Ioc.mp i
    have pos : 0 < f d := Nat.mul_pos pp dp
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨pos,by
      unfold f
      rw [mul_comm]
      exact (Nat.le_div_iff_mul_le pp).mp fit⟩,
      p,q,ne,twice pr pos ((pow_dvd_pow p j2).trans (dvd_mul_right _ _)),
      twice pq pos (dv.trans (dvd_mul_left _ _))⟩
  have lower (d) (hd : d ∈ U) : ε ≤ loss P z (f d) := by
    obtain ⟨i,light,_⟩ := mem_filter.mp hd
    have dp := (mem_Ioc.mp i).1
    have away : mass (P.erase p) z (f d) = mass (P.erase p) z d := by
      unfold mass
      apply sum_congr rfl
      intro q hq
      simp [f,Nat.factorization_mul pp.ne' dp.ne',pr.factorization_pow,
        Ne.symm (mem_erase.mp hq).1]
    have cap : hotCapped P z (f d) ≤ 1/2 + 1 := by
      unfold hotCapped
      rw [← sum_erase_add _ _ m]
      exact add_le_add ((capped_le (P.erase p) z (f d)).trans (away.le.trans light)) (min_le_left _ _)
    have raw : 1+ε < mass P z (f d) := by
      have a := mass_mono P z (fun q h => (unit q h).1) (Nat.mul_pos pp dp) (dvd_mul_right (p^j) d)
      apply high.trans_le
      apply le_trans _ a
      unfold mass
      rw [← sum_erase_add _ _ m,pr.factorization_pow]
      simp only [Finsupp.single_eq_same]
      exact le_add_of_nonneg_left (sum_nonneg fun q h =>
        mul_nonneg (unit q (mem_erase.mp h).2).1 (by positivity))
    unfold loss layer
    have vp := (Nat.factorization_le_iff_dvd pp.ne' (Nat.mul_pos pp dp).ne').mpr
      (dvd_mul_right _ _) p
    rw [pr.factorization_pow,Finsupp.single_eq_same] at vp
    have pow := high.trans_le (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr vp) (unit p m).1)
    have diff : hotCapped P z (f d) + ε ≤ mass P z (f d) := by
      have t := capped_le (P.erase p) z (f d)
      unfold hotCapped mass at t ⊢
      rw [← sum_erase_add _ _ m,← sum_erase_add _ _ m]
      unfold f at *
      linarith [min_le_left (1:ℝ) (z p * ((p^j*d).factorization p:ℝ))]
    rw [le_sub_iff_add_le]
    apply le_min
    · linarith [min_le_right (1:ℝ) (max (hotCapped P z (f d)-1) 0),
        max_le (show hotCapped P z (f d)-1 ≤ 1/2 by linarith) (by norm_num : (0:ℝ) ≤ 1/2)]
    · apply le_trans _ (le_max_left _ _)
      have le := min_le_right (1:ℝ) (max (hotCapped P z (f d)-1) 0)
      rcases le_total (hotCapped P z (f d)-1) 0 with h|h
      · rw [max_eq_right h] at le ⊢
        linarith
      · rw [max_eq_left h] at le ⊢
        linarith
  have h := sum_le_sum_of_subset_of_nonneg (f := loss P z) sub (fun i _ _ => loss_nonneg P z i)
  rw [sum_image (show Set.InjOn f U from fun _ _ _ _ e => Nat.eq_of_mul_eq_mul_left pp e)] at h
  have cnt := (sum_le_sum lower).trans h
  rw [sum_const,nsmul_eq_mul] at cnt
  unfold extraLoss
  change ε * (U.card:ℝ) ≤ _
  linarith

theorem quiet_count (P : Finset ℕ) (z : ℕ → ℝ) (M p j : ℕ)
    (m : p ∈ P) (pr : p.Prime) (unit : ∀ q ∈ P, 0 ≤ z q ∧ z q ≤ 1)
    (high : 33/20 < z p * j) :
    ((quiet P z M p j).card:ℝ) ≤ 2 * extraLoss P z M := by
  have h := quiet_scaled P z M p j m pr unit (1/2) (by norm_num) le_rfl (by linarith)
  linarith

theorem Data.localize {C n M s T : ℕ} {A : Finset ℕ} {b : ℕ → ℕ}
    {z : ℕ → ℝ} {D : ℤ} {u : ℕ → ℕ} (a : Data n A M s T b z D u)
    (r : Record C n A M s) (hm : 2401 ≤ M)
    (p j K : ℕ) (m : p ∈ T.primeFactors) (high : 33/20 < z p * j)
    (density : M / p^j ≤ K * (quiet T.primeFactors z M p j).card) :
    ((M / p^j : ℕ):ℝ) ≤ 2 * K *
      (allowance n M T D u - shortfall A T.primeFactors z b) := by
  have pr : ∀ q ∈ T.primeFactors, Nat.Prime q := fun _ h => (Nat.mem_primeFactors.mp h).1
  have cnt := quiet_count _ z M p j m (pr p m) a.prices.unit high
  have cp := comparison _ z M s hm pr (a.demand.bound r.bound)
    (fun q h => (a.prices.unit q h).2) a.prices.scaled
  have cost0 : 0 ≤ cost T.primeFactors z M s :=
    sum_nonneg fun _ _ => le_min zero_le_one (le_max_right _ _)
  have rem0 : 0 ≤ remainder T.primeFactors z M :=
    sum_nonneg fun _ _ => le_max_right _ _
  have l : ((quiet T.primeFactors z M p j).card:ℝ) ≤ 2 *
      (allowance n M T D u - shortfall A T.primeFactors z b) := by
    linarith [a.balance r hm]
  have d := Nat.cast_le (α := ℝ) |>.mpr density
  rw [Nat.cast_mul] at d
  apply d.trans
  rw [mul_comm (2:ℝ) (K:ℝ),mul_assoc]
  exact mul_le_mul_of_nonneg_left l (Nat.cast_nonneg K)

end
end Erdos708.IntegralBound.Root
