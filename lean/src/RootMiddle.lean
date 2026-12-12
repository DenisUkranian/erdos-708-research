import RootShares

namespace Erdos708.IntegralBound.Root
open Finset
set_option exponentiation.threshold 512
noncomputable section

variable {C n M s T : ℕ} {A : Finset ℕ} {b : ℕ → ℕ} {z : ℕ → ℝ} {D : ℤ} {u : ℕ → ℕ}

private theorem tail_size (M K p q d : ℕ) (p1 : M < K*p^2) (q1 : M < K*q^2)
    (fit : p*(q*d) ≤ M) (mp : 0 < M) : d < K := by
  by_contra! ge
  have lo := Nat.mul_lt_mul_of_lt_of_le p1 q1.le (mp.trans q1)
  apply lo.not_ge
  calc
    _ = (p*(q*K))*(p*(q*K)) := by ring
    _ ≤ M*M := Nat.mul_self_le_mul_self
      ((Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ge)).trans fit)

theorem Data.middle_row (a : Data n A M s T b z D u) (B : ℕ)
    (lower : ∀ p ∈ middle T B, M < B^40*p^2)
    (size : (B^40)^200 * (B^40)^200 ≤ M) (hb : 2 ≤ B)
    (tiny : ∀ x : ℕ, 0 < x → x ≤ B^40 → mass T.primeFactors z x ≤ 1/100)
    (x : ℕ) (xp : 0 < x) (fit : x ≤ M) (dx : x ∣ T) :
    2 * mass (middle T B) (share M T D u) x ≤ max (2 - mass T.primeFactors z x) 0 + 1/100 := by
  let U := middle T B
  let w := share M T D u
  have mp := xp.trans_le fit
  have zero (d : ℕ) (nd : ¬ ∃ p ∈ U, p ∣ d) : mass U w d = 0 := by
    apply sum_eq_zero
    intro p m
    simp [Nat.factorization_eq_zero_of_not_dvd (show ¬ p ∣ d from fun h => nd ⟨p,m,h⟩)]
  have pr (p) (m : p ∈ U) := (Nat.mem_primeFactors.mp (mem_filter.mp m).1).1
  change 2 * mass U w x ≤ _
  by_cases ex : ∃ p ∈ U, p ∣ x
  case neg =>
    rw [zero x ex]
    linarith [le_max_right (2 - mass T.primeFactors z x) 0]
  obtain ⟨p,hp,d,rfl⟩ := ex
  have dp := Nat.pos_of_mul_pos_left xp
  rw [mass_mul U w (pr p hp).ne_zero dp.ne',prime_mass _ _ (pr p hp),if_pos hp]
  by_cases ex : ∃ q ∈ U, q ∣ d
  case neg =>
    rw [zero d ex,add_zero]
    have l := (a.half hp).trans (a.charge_row p _ (mem_filter.mp hp).1 (dvd_mul_right _ _) xp fit dx)
    exact l.trans (le_add_of_nonneg_right (by norm_num))
  obtain ⟨q,hq,y,rfl⟩ := ex
  have yp := Nat.pos_of_mul_pos_left dp
  have small := tail_size _ _ _ _ _ (lower _ hp) (lower _ hq) fit mp
  have empty : ¬ ∃ v ∈ U, v ∣ y := by
    rintro ⟨v,hv,dv⟩
    have vl := (Nat.le_of_dvd yp dv).trans small.le
    have up := Nat.pow_le_pow_right (by positivity : 0 < B^40) (show 3 ≤ 200+200 by decide)
    rw [pow_add] at up
    exact (lower _ hv).not_ge ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left vl 2)).trans
      ((show B^40*(B^40)^2 = (B^40)^3 by ring).le.trans (up.trans size)))
  have pl := (a.half hp).trans (a.charge_le p (mem_filter.mp hp).1)
  have ql := (a.half hq).trans (a.charge_le q (mem_filter.mp hq).1)
  rw [mass_mul U w (pr q hq).ne_zero yp.ne',prime_mass _ _ (pr q hq),if_pos hq,zero y empty,
      mass_mul _ z (pr p hp).ne_zero dp.ne',mass_mul _ z (pr q hq).ne_zero yp.ne',
      prime_mass _ _ (pr p hp),prime_mass _ _ (pr q hq),if_pos (mem_filter.mp hp).1,
      if_pos (mem_filter.mp hq).1]
  apply le_trans _ (add_le_add (le_max_left _ _) le_rfl)
  unfold w
  linarith [tiny y yp small.le]

theorem Data.middle_total (a : Data n A M s T b z D u) (r : Record C n A M s)
    (hc : 600 ≤ C) (B : ℕ) (size : (B^40)^200 * (B^40)^200 ≤ M) (hb : 2 ≤ B)
    (tiny : ∀ x : ℕ, 0 < x → x ≤ B^40 → mass T.primeFactors z x ≤ 1/100) :
    2 * (∑ p ∈ middle T B, charge M T D u p) ≤ shortfall A T.primeFactors z b + n/100 := by
  have lower (p) (hp : p ∈ middle T B) : M < B^40*p^2 := by
    obtain ⟨m,l,h⟩ := mem_filter.mp hp
    have v := a.demand.exponent r hc p m (Or.inl l)
    by_contra! ge
    have h1 : T.factorization p ^ 40 ≤ (B^40)^19 := by
      apply (Nat.pow_le_pow_left h.le 40).trans
      simpa using (Nat.pow_le_pow_right (by positivity : 0 < B^40) (show 1 ≤ 19 by decide))
    apply v.not_ge
    apply le_trans _ (Nat.pow_le_pow_left ge 19)
    rw [mul_pow,← pow_mul p]
    exact Nat.mul_le_mul_right _ h1
  have bp (x) (m : x ∈ A) := Nat.pos_of_dvd_of_pos (a.alloc.divides x m)
    ((show 0 < 2 by decide).trans_le (r.bound x m).1)
  have rows (x) (m : x ∈ A) := a.middle_row B lower size hb tiny (b x) (bp x m)
    ((Nat.le_of_dvd ((show 0 < 2 by decide).trans_le (r.bound x m).1)
      (a.alloc.divides x m)).trans (r.bound x m).2)
    (by rw [← a.alloc.total];exact dvd_prod_of_mem b m)
  have h := sum_le_sum rows
  rw [← mul_sum,← mass_product _ _ _ _ bp,a.alloc.total,sum_add_distrib,sum_const,
    nsmul_eq_mul,r.size] at h
  have e : mass (middle T B) (share M T D u) T = ∑ p ∈ middle T B, charge M T D u p := by
    apply sum_congr rfl
    intro p hp
    have l := (mem_filter.mp hp).2.1
    exact div_mul_cancel₀ _ (by exact_mod_cast (show T.factorization p ≠ 0 by omega))
  rw [e,mul_one_div] at h
  exact h

end
end Erdos708.IntegralBound.Root
