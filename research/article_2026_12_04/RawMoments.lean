import IntervalLevelCover
import Mathlib.Data.Nat.Cast.Order.Field
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Erdos708.Article.RawMoments

open Finset IntervalLevelCover

noncomputable def hit (p x : ℕ) : ℝ := if p ∣ x then 1 else 0
noncomputable def firstLoad (Q : Finset ℕ) (w : ℕ → ℝ) (x : ℕ) : ℝ :=
  ∑ p ∈ Q, w p * hit p x
noncomputable def load (P : Finset ℕ) (w : ℕ → ℝ) (x : ℕ) : ℝ :=
  ∑ p ∈ P, w p * x.factorization p
noncomputable def mean (Q : Finset ℕ) (w : ℕ → ℝ) : ℝ := ∑ p ∈ Q, w p / p
noncomputable def weightSum (Q : Finset ℕ) (w : ℕ → ℝ) : ℝ := ∑ p ∈ Q, w p
noncomputable def diagonal (Q : Finset ℕ) (w : ℕ → ℝ) : ℝ :=
  ∑ p ∈ Q, (w p)^2 * ((p : ℝ)⁻¹ - ((p : ℝ)⁻¹)^2)
noncomputable def excess (d x : ℝ) : ℝ := max (x - d) 0

private theorem hit_count (M p : ℕ) (hp : 0 < p) :
    (∑ x ∈ Ioc 0 M, hit p x) = (M / p : ℕ) := by
  unfold hit
  rw [sum_boole]
  have count := countMultiples 0 M p hp
  simpa using congrArg (fun k : ℕ => (k : ℝ)) count

private theorem floor_loss (M p : ℕ) (hp : 0 < p) :
    (M : ℝ)/p - 1 ≤ ((M/p : ℕ) : ℝ) := by
  have hmod := Nat.mod_lt M hp
  have hdiv := Nat.div_add_mod M p
  have hlt : M < p * (M/p + 1) := by
    rw [Nat.mul_add, Nat.mul_one]
    omega
  have hc : (M : ℝ) < (p : ℝ) * (((M/p : ℕ) : ℝ) + 1) := by exact_mod_cast hlt
  have hr := (div_lt_iff₀ (show (0 : ℝ) < p by exact_mod_cast hp)).2 (by
    rwa [mul_comm] at hc)
  linarith

/-- The first-moment loss is bounded by total weight, without rounding it to a cardinality. -/
theorem first_moment (Q : Finset ℕ) (w : ℕ → ℝ) (M : ℕ)
    (hp : ∀ p ∈ Q, 0 < p) (hw : ∀ p ∈ Q, 0 ≤ w p) :
    M * mean Q w - weightSum Q w ≤ ∑ x ∈ Ioc 0 M, firstLoad Q w x := by
  unfold firstLoad mean weightSum
  rw [sum_comm (s:=Ioc 0 M), mul_sum, ← sum_sub_distrib]
  apply sum_le_sum
  intro p hm
  rw [← mul_sum, hit_count M p (hp p hm)]
  have h := mul_le_mul_of_nonneg_left (floor_loss M p (hp p hm)) (hw p hm)
  convert h using 1
  ring

private theorem joint_hit (p q x : ℕ) (hp : p.Prime) (hq : q.Prime) (h : p ≠ q) :
    hit p x * hit q x = hit (p*q) x := by
  have coprime := (Nat.coprime_primes hp hq).mpr h
  by_cases a : p ∣ x <;> by_cases b : q ∣ x
  · simp [hit, a, b, coprime.mul_dvd_of_dvd_of_dvd a b]
  · simp [hit, a, b, show ¬p*q ∣ x from fun hx => b ((dvd_mul_left q p).trans hx)]
  · simp [hit, a, b, show ¬p*q ∣ x from fun hx => a ((dvd_mul_right p q).trans hx)]
  · simp [hit, a, b, show ¬p*q ∣ x from fun hx => a ((dvd_mul_right p q).trans hx)]

/-- The exact Bernoulli diagonal is retained in the raw second-moment estimate. -/
theorem second_moment (Q : Finset ℕ) (w : ℕ → ℝ) (M : ℕ)
    (hp : ∀ p ∈ Q, p.Prime) (hw : ∀ p ∈ Q, 0 ≤ w p) :
    (∑ x ∈ Ioc 0 M, (firstLoad Q w x)^2) ≤ M * ((mean Q w)^2 + diagonal Q w) := by
  classical
  let a := fun p : ℕ => w p / (p:ℝ)
  let d := fun p : ℕ => (w p)^2*((p:ℝ)⁻¹-((p:ℝ)⁻¹)^2)
  have bound (p : ℕ) (hm : p ∈ Q) (q : ℕ) (hn : q ∈ Q) :
      (∑ x ∈ Ioc 0 M, (w p*w q)*(hit p x*hit q x)) ≤
        M * a p * a q + if p=q then M*d p else 0 := by
    rw [← mul_sum]
    by_cases hh : p=q
    · subst q
      have bin (x : ℕ) : hit p x * hit p x = hit p x := by unfold hit; split <;> simp
      simp_rw [bin]
      rw [hit_count M p (hp p hm).pos, if_true]
      have up := mul_le_mul_of_nonneg_left (Nat.cast_div_le (α := ℝ) (m:=M) (n:=p))
        (mul_nonneg (hw p hm) (hw p hm))
      apply up.trans_eq
      change w p * w p * ((M : ℝ)/p) =
        M * (w p/p) * (w p/p) + M * ((w p)^2 * ((p : ℝ)⁻¹ - ((p : ℝ)⁻¹)^2))
      simp only [div_eq_mul_inv]
      ring
    · simp_rw [joint_hit p q _ (hp p hm) (hp q hn) hh]
      rw [hit_count M _ (Nat.mul_pos (hp p hm).pos (hp q hn).pos), if_neg hh, add_zero]
      have up := mul_le_mul_of_nonneg_left (Nat.cast_div_le (α := ℝ) (m:=M) (n:=p*q))
        (mul_nonneg (hw p hm) (hw q hn))
      apply up.trans_eq
      change w p * w q * ((M : ℝ)/((p*q : ℕ) : ℝ)) = M * (w p/p) * (w q/q)
      simp only [Nat.cast_mul,div_eq_mul_inv,mul_inv_rev]
      ring
  have sq_sum (x : ℕ) : (firstLoad Q w x)^2 =
      ∑ p ∈ Q, ∑ q ∈ Q, (w p*w q)*(hit p x*hit q x) := by
    unfold firstLoad
    rw [sq, sum_mul]
    apply sum_congr rfl
    intro p _
    rw [mul_sum]
    apply sum_congr rfl
    intro q _
    ring
  simp_rw [sq_sum]
  have swap :
    (∑ x ∈ Ioc 0 M, ∑ p ∈ Q, ∑ q ∈ Q, (w p*w q)*(hit p x*hit q x)) =
      ∑ p ∈ Q, ∑ q ∈ Q, ∑ x ∈ Ioc 0 M, (w p*w q)*(hit p x*hit q x) := by
    rw [sum_comm]
    apply sum_congr rfl
    intro p _
    exact sum_comm
  rw [swap]
  refine (sum_le_sum (fun p hp' => sum_le_sum (fun q hq' => bound p hp' q hq'))).trans_eq ?_
  have diagonal_sum (p : ℕ) (hm : p ∈ Q) : (∑ q ∈ Q, if p=q then M*d p else 0) = M*d p := by
    simp [hm]
  simp_rw [sum_add_distrib, ← mul_sum]
  rw [sum_congr rfl diagonal_sum, ← sum_mul, ← mul_sum, ← mul_sum]
  change M * mean Q w * mean Q w + M * diagonal Q w = _
  ring

private theorem valuation_sum_le (P : Finset ℕ) (w : ℕ → ℝ) (s M : ℕ)
    (hp : ∀ p ∈ P, p.Prime) (hw : ∀ p ∈ P, 0 ≤ w p) :
    (∑ x ∈ Ioc 0 M, load P w x) ≤ ∑ x ∈ Ioc s (s+M), load P w x := by
  unfold load
  rw [sum_comm (s:=Ioc 0 M), sum_comm (s:=Ioc s (s+M))]
  apply sum_le_sum
  intro p hm
  rw [← mul_sum, ← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (hw p hm)
  push_cast [← Nat.cast_sum]
  exact_mod_cast (show (∑ x ∈ Ioc 0 M, x.factorization p) ≤
    ∑ x ∈ Ioc s (s+M), x.factorization p from by
      let L := max ((Ioc 0 M).sup (fun x => x.factorization p))
        ((Ioc s (s+M)).sup (fun x => x.factorization p))
      rw [← sum_levels _ p L (fun x h => (le_sup (f:=fun x => x.factorization p) h).trans (le_max_left _ _)),
        ← sum_levels _ p L (fun x h => (le_sup (f:=fun x => x.factorization p) h).trans (le_max_right _ _))]
      exact sum_le_sum (fun j _ => intervalCapacity s M p (hp p hm) (j+1)))

private theorem first_le_load (P Q : Finset ℕ) (w : ℕ → ℝ) (x : ℕ)
    (hx : x ≠ 0) (hQ : Q ⊆ P) (hp : ∀ p ∈ P, p.Prime)
    (hw : ∀ p ∈ P, 0 ≤ w p) : firstLoad Q w x ≤ load P w x := by
  unfold firstLoad load
  calc
    _ ≤ ∑ p ∈ Q, w p * (x.factorization p : ℝ) := by
      apply sum_le_sum
      intro p hm
      apply mul_le_mul_of_nonneg_left _ (hw p (hQ hm))
      unfold hit
      split
      · rename_i hx'
        exact_mod_cast ((hp p (hQ hm)).pow_dvd_iff_le_factorization hx).1
          (by simpa only [pow_one] using hx' : p^1 ∣ x)
      · positivity
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hQ (fun p hm _ => mul_nonneg (hw p hm) (by positivity))

private theorem cap_loss (b x : ℝ) : (2-min 2 x)*(4*(b-2)) ≤ (x-b)^2 := by
  by_cases hh : 2 ≤ x
  · rw [min_eq_left hh, sub_self, zero_mul]
    exact sq_nonneg _
  · rw [min_eq_right (le_of_not_ge hh)]
    nlinarith only [sq_nonneg (x+b-4)]

/-- Exact excess comparison under a sharp raw-moment budget, for any positive shift. -/
theorem zero_error (P Q : Finset ℕ) (w : ℕ → ℝ) (s M : ℕ)
    (hQ : Q ⊆ P) (hp : ∀ p ∈ P, p.Prime) (hw : ∀ p ∈ P, 0 ≤ w p)
    (positive : 0 < mean Q w)
    (budget : (M : ℝ) * (4 + diagonal Q w) + 2 * (mean Q w + 2) * weightSum Q w ≤
      4 * M * mean Q w) :
    (∑ x ∈ Ioc 0 M, excess 2 (load P w x)) ≤
      ∑ x ∈ Ioc s (s+M), excess 1 (load P w x) := by
  let μ := mean Q w
  let b := μ+2
  have bpos : 0 ≤ b := by dsimp [b,μ]; linarith
  have hn : ((Ioc 0 M).card : ℝ) = M := by simp
  have first := first_moment Q w M (fun p h => (hp p (hQ h)).pos) (fun p h => hw p (hQ h))
  have second := second_moment Q w M (fun p h => hp p (hQ h)) (fun p h => hw p (hQ h))
  have centered : (∑ x ∈ Ioc 0 M, (firstLoad Q w x-b)^2) ≤ 4*M*μ := by
    simp_rw [show ∀ u : ℝ, (u-b)^2 = u^2 - (2*b)*u + b^2 by intro u; ring]
    rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul, hn]
    change M*μ-weightSum Q w ≤ _ at first
    change _ ≤ M*(μ^2+diagonal Q w) at second
    have scaled := mul_le_mul_of_nonneg_left first (show 0 ≤ 2*b by positivity)
    dsimp [b] at scaled ⊢
    change M*(4+diagonal Q w)+2*(μ+2)*weightSum Q w ≤ 4*M*μ at budget
    nlinarith only [second,scaled,budget]
  have caps : (M : ℝ) ≤ ∑ x ∈ Ioc 0 M, min 2 (firstLoad Q w x) := by
    have loss := sum_le_sum (s:=Ioc 0 M) (fun x _ => cap_loss b (firstLoad Q w x))
    simp only [← sum_mul,sum_sub_distrib,sum_const,nsmul_eq_mul,hn] at loss
    have h : ((2:ℝ)*M - ∑ x ∈ Ioc 0 M, min 2 (firstLoad Q w x))*(4*μ) ≤ M*(4*μ) := by
      dsimp [b] at loss
      have k := loss.trans centered
      ring_nf at k ⊢
      exact k
    linarith only [le_of_mul_le_mul_right h (show 0 < 4*μ by positivity)]
  have hsource := sum_le_sum (s:=Ioc 0 M) (fun x hx => min_le_min_left 2
    (first_le_load P Q w x (mem_Ioc.mp hx).1.ne' hQ hp hw))
  have htarget : (∑ x ∈ Ioc s (s+M), min 1 (load P w x)) ≤ M := by
    simpa using sum_le_sum (s:=Ioc s (s+M)) (fun x _ => min_le_left 1 (load P w x))
  have identity (d x : ℝ) : excess d x = x-min d x := by
    unfold excess
    by_cases h : d ≤ x
    · simp [h, sub_nonneg.mpr h]
    · have hh := le_of_not_ge h
      simp [min_eq_right hh, max_eq_right (sub_nonpos.mpr hh)]
  simp only [identity, sum_sub_distrib]
  linarith only [caps,hsource,htarget,valuation_sum_le P w s M hp hw]

#print axioms first_moment
#print axioms second_moment
#print axioms zero_error

end Erdos708.Article.RawMoments
