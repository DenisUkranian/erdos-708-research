import Fees17

/-! # Large multiplicities and their contribution to a divisor

The estimate `E log p ≥ 3 log r` follows by comparing powers. For
fixed p we check the smallest admissible multiplicity and then induct.
The prime ranges used in the induction are 2, 3, 5 and p ≥ 7.
-/

namespace Erdos708.Endgame17
open Finset IntegralBound
open scoped Real
noncomputable section

def rho (T x : ℕ) : ℝ := Root.mass T.primeFactors (fun p => 1 / (T.factorization p:ℝ)) x

private theorem power_growth {p i E : ℕ} (hp : 2 ≤ p)
    (hi : 6 ≤ i) (he : i ≤ E) (hb : ((25/24 : ℝ)*i)^3 ≤ (p:ℝ)^(i-3)) :
    ((25/24 : ℝ)*E)^3 ≤ (p:ℝ)^(E-3) := by
  induction E,he using Nat.le_induction with
  | base => exact hb
  | succ e he ih =>
    have he' : (6 : ℝ) ≤ e := by exact_mod_cast hi.trans he
    have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp
    rw [show e+1-3 = (e-3)+1 by omega,pow_succ (p:ℝ),Nat.cast_succ]
    calc
      _ ≤ ((25/24:ℝ)*e*(7/6))^3 := by apply pow_le_pow_left₀ (by positivity); linarith
      _ = ((25/24:ℝ)*e)^3 * (7/6)^3 := mul_pow _ _ _
      _ ≤ _ := mul_le_mul ih (by linarith) (by norm_num) (by positivity)

private theorem power_start {p E : ℕ} (hp : p.Prime) (h6 : 6 ≤ E)
    (hprod : 46 < p*E) :
    ((25/24 : ℝ)*E)^3 ≤ (p:ℝ)^(E-3) := by
  by_cases large : 7 ≤ p
  · apply power_growth hp.two_le le_rfl h6
    have hp' : (7 : ℝ) ≤ p := by exact_mod_cast large
    apply le_trans _ (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 7) hp' _)
    norm_num
  have cases : p = 2 ∨ p = 3 ∨ p = 5 := by
    have hn4 : p ≠ 4 := fun h => (by decide : ¬Nat.Prime 4) (h ▸ hp)
    have hn6 : p ≠ 6 := fun h => (by decide : ¬Nat.Prime 6) (h ▸ hp)
    have := hp.two_le
    omega
  rcases cases with rfl|rfl|rfl
  · exact power_growth hp.two_le (by decide : 6 ≤ 24) (by omega) (by norm_num)
  · exact power_growth hp.two_le (by decide : 6 ≤ 16) (by omega) (by norm_num)
  · exact power_growth hp.two_le (by decide : 6 ≤ 10) (by omega) (by norm_num)

theorem radius48 {M : ℕ} (hm : 2304 ≤ M) : (48 : ℝ) ≤ √(M:ℝ) := by
  apply Real.le_sqrt_of_sq_le
  norm_num
  exact_mod_cast hm

theorem large_exponent_log {M p E : ℕ} (hm : 2304 ≤ M) (hp : p.Prime) (h6 : 6 ≤ E)
    (hmult : (24/25:ℝ) * √(M:ℝ) < (p:ℝ)*E) :
    3 * Real.log (√(M:ℝ)) ≤ (E:ℝ) * Real.log p := by
  have hr := radius48 hm
  have hprod : 46 < p*E := by
    have h : (46 : ℝ) < (p:ℝ)*E := by linarith
    exact_mod_cast h
  have hpow : (√(M:ℝ))^3 ≤ (p:ℝ)^E := by
    calc
      _ ≤ ((25/24:ℝ)*E*p)^3 := by gcongr; linarith
      _ = ((25/24:ℝ)*E)^3*(p:ℝ)^3 := mul_pow _ _ _
      _ ≤ (p:ℝ)^(E-3)*(p:ℝ)^3 :=
        mul_le_mul_of_nonneg_right (power_start hp h6 hprod) (by positivity)
      _ = _ := by rw [← pow_add, Nat.sub_add_cancel (by omega : 3 ≤ E)]
  have hl := Real.log_le_log (pow_pos (by linarith : (0:ℝ) < √(M:ℝ)) 3) hpow
  rw [Real.log_pow, Real.log_pow] at hl
  norm_num at hl
  exact hl

private theorem log_factors {x : ℕ} (hx : 0 < x) :
    (∑ p ∈ x.primeFactors, Real.log p * (x.factorization p : ℝ)) = Real.log x := by
  have h : (∏ p ∈ x.primeFactors, p^(x.factorization p)) = x :=
    Nat.prod_factorization_pow_eq_self hx.ne'
  have h' := congrArg (fun n : ℕ => Real.log (n:ℝ)) h
  simp only [Nat.cast_prod,Nat.cast_pow] at h'
  rw [Real.log_prod (by
    intro p hp
    have : 0 < p := (Nat.prime_of_mem_primeFactors hp).pos
    positivity)] at h'
  rw [← h']
  exact sum_congr rfl fun p _ => by rw [Real.log_pow,mul_comm]

theorem rho_large {T M x : ℕ} (hm : 2304 ≤ M)
    (hmult : ∀ p ∈ T.primeFactors, (24/25:ℝ) * √(M:ℝ) < (p:ℝ)*T.factorization p)
    (hx : 0 < x) (hl : ∀ p ∈ T.primeFactors, p ∣ x → 6 ≤ T.factorization p) :
    3 * Real.log (√(M:ℝ)) * rho T x ≤ Real.log x := by
  let S := T.primeFactors.filter (fun p => p ∣ x)
  have hsub : S ⊆ x.primeFactors := by
    intro p hp
    obtain ⟨h,d⟩ := mem_filter.mp hp
    exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors h,d,hx.ne'⟩
  unfold rho Root.mass
  rw [mul_sum,← log_factors hx]
  rw [← sum_subset (show S ⊆ T.primeFactors from filter_subset _ _) (by
    intro p hp hn
    have nd : ¬ p ∣ x := fun d => hn (mem_filter.mpr ⟨hp,d⟩)
    simp [Nat.factorization_eq_zero_of_not_dvd nd])]
  refine le_trans (sum_le_sum ?_) (sum_le_sum_of_subset_of_nonneg hsub
    (fun p _ _ => mul_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _)))
  intro p hp
  obtain ⟨ht,hd⟩ := mem_filter.mp hp
  have h6 := hl p ht hd
  have h := large_exponent_log hm (Nat.prime_of_mem_primeFactors ht) h6 (hmult _ ht)
  have he : (0:ℝ) < T.factorization p := by exact_mod_cast (show 0 < T.factorization p by omega)
  rw [← mul_assoc,mul_one_div]
  exact mul_le_mul_of_nonneg_right ((div_le_iff₀ he).mpr (by linarith)) (by positivity)

theorem rho_small {T M x : ℕ} (hm : 2304 ≤ M)
    (hmult : ∀ p ∈ T.primeFactors, (24/25:ℝ) * √(M:ℝ) < (p:ℝ)*T.factorization p)
    (hx : 0 < x) (hl : ∀ p ∈ T.primeFactors, p ∣ x → 6 ≤ T.factorization p)
    (h : (x:ℝ) ≤ √(M:ℝ)) : rho T x ≤ 1/3 := by
  have hr := Real.log_pos (show (1:ℝ) < √(M:ℝ) by linarith [radius48 hm])
  apply le_of_mul_le_mul_left _ hr
  linarith [rho_large hm hmult hx hl,Real.log_le_log (by positivity) h]

theorem rho_none {T M x : ℕ} (hm : 2304 ≤ M)
    (hmult : ∀ p ∈ T.primeFactors, (24/25:ℝ) * √(M:ℝ) < (p:ℝ)*T.factorization p)
    (hx : 0 < x) (hl : ∀ p ∈ T.primeFactors, p ∣ x → 6 ≤ T.factorization p)
    (h : x ≤ M) : rho T x ≤ 9/10 := by
  have hr := Real.log_pos (show (1:ℝ) < √(M:ℝ) by linarith [radius48 hm])
  have hl' := rho_large hm hmult hx hl
  have hm' : (x:ℝ) ≤ M := by exact_mod_cast h
  have hh := Real.log_le_log (by positivity) hm'
  apply le_of_mul_le_mul_left _ hr
  linarith [Real.log_sqrt (Nat.cast_nonneg (α := ℝ) M)]

theorem rho_mul (T : ℕ) {x y : ℕ} (hx : 0 < x) (hy : 0 < y) :
    rho T (x*y) = rho T x + rho T y := by
  unfold rho Root.mass
  rw [Nat.factorization_mul hx.ne' hy.ne',← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by rw [Finsupp.add_apply,Nat.cast_add,mul_add]

theorem rho_prime {T p : ℕ} (hp : p ∈ T.primeFactors) :
    rho T p = 1/(T.factorization p:ℝ) := by
  unfold rho Root.mass
  rw [(Nat.prime_of_mem_primeFactors hp).factorization,sum_eq_single_of_mem _ hp]
  · simp
  · intro x _ h
    simp [Finsupp.single_eq_of_ne h]

theorem rho_one {T M x p : ℕ} (hm : 2304 ≤ M)
    (hmult : ∀ p ∈ T.primeFactors, (24/25:ℝ) * √(M:ℝ) < (p:ℝ)*T.factorization p)
    (hp : p ∈ T.primeFactors) (hi : 2 ≤ T.factorization p) (hj : T.factorization p ≤ 5)
    (hx : 0 < x) (hl : ∀ p ∈ T.primeFactors, p ∣ x → 6 ≤ T.factorization p)
    (h : p*x ≤ M) : 1/(T.factorization p:ℝ) + rho T x ≤ 9/10 := by
  let r := √(M:ℝ)
  have hr : 48 ≤ r := radius48 hm
  have hrpos : 0 < r := by linarith
  have hrl := Real.log_pos (show 1 < r by linarith)
  have hm' : (p:ℝ)*x ≤ r*r := by
    unfold r
    rw [← sq, Real.sq_sqrt (by positivity)]
    exact_mod_cast h
  have hp' : (24/25:ℝ)*r < (p:ℝ)*T.factorization p := hmult _ hp
  have hxu : (x:ℝ) ≤ 25/24*(T.factorization p:ℝ)*r := by
    apply le_of_mul_le_mul_left _ hrpos
    linarith only [mul_le_mul_of_nonneg_right hp'.le (Nat.cast_nonneg (α:=ℝ) x),
      mul_le_mul_of_nonneg_right hm' (Nat.cast_nonneg (α:=ℝ) (T.factorization p))]
  have hbig : 3 * Real.log r * rho T x ≤ Real.log x := rho_large hm hmult hx hl
  by_cases h₂ : T.factorization p = 2
  · have hpow : (25/12:ℝ)^5 ≤ r := by linarith
    have hlog := Real.log_le_log (by norm_num) hpow
    rw [Real.log_pow] at hlog
    norm_num at hlog
    rw [h₂,Nat.cast_ofNat] at hxu ⊢
    have hx' := Real.log_le_log (by positivity) (show (x:ℝ) ≤ 25/12*r by linarith)
    rw [Real.log_mul (by norm_num) hrpos.ne'] at hx'
    apply le_of_mul_le_mul_left _ hrl
    linarith
  · have hpow : (6:ℝ)^2 ≤ r := by linarith
    have hlog := Real.log_le_log (by norm_num) hpow
    rw [Real.log_pow] at hlog
    norm_num at hlog
    have h5 : (T.factorization p:ℝ) ≤ 5 := by exact_mod_cast hj
    have h3 : (3:ℝ) ≤ T.factorization p := by exact_mod_cast (show 3 ≤ T.factorization p by omega)
    have h6 : (x:ℝ) ≤ 6*r := by linarith [mul_le_mul_of_nonneg_right h5 hrpos.le]
    have hx' := Real.log_le_log (by positivity) h6
    rw [Real.log_mul (by norm_num) hrpos.ne'] at hx'
    have hl' : 1 / (T.factorization p:ℝ) ≤ 1 / 3 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) h3
    have hb : rho T x ≤ 1 / 2 := by
      apply le_of_mul_le_mul_left _ hrl
      linarith
    linarith

end
end Erdos708.Endgame17
