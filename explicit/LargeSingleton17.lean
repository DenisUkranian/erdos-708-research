import ShareRho17

/-!
# Rows containing a singleton above the square root

The cofactor lies below the square root. For a small multiplicity j it
has the form q*y with y ≤ j. If 3 ≤ j ≤ 5, all prime factors of y have
large multiplicity. We reuse the logarithmic estimate with y² ≤ √M to
obtain ρ(y) ≤ 1/6. This avoids a finite table for these cofactors.
-/

namespace Erdos708.Endgame17
open Finset IntegralBound
open scoped Real

variable {T M x p q : ℕ} {z : ℕ → ℝ}

private theorem cheap_five (hm : 2304 ≤ M)
    (hmult : ∀ p ∈ T.primeFactors, (24/25:ℝ) * √(M:ℝ) < (p:ℝ)*T.factorization p)
    (hx : 0 < x) (small : x ≤ 5) : rho T x ≤ 1/6 := by
  have hr := radius48 hm
  have large : ∀ p ∈ T.primeFactors, p ∣ x → 6 ≤ T.factorization p := by
    intro p hp div
    by_contra! h
    have hprod : p*T.factorization p ≤ 25 :=
      Nat.mul_le_mul ((Nat.le_of_dvd hx div).trans small) (by omega : T.factorization p ≤ 5)
    have hprod' : (p:ℝ)*T.factorization p ≤ 25 := by exact_mod_cast hprod
    linarith only [hr,hprod',hmult p hp]
  have hsq : (x:ℝ)^2 ≤ √(M:ℝ) := by
    have : (x:ℝ)^2 ≤ 25 := by exact_mod_cast (show x^2 ≤ 25 by nlinarith)
    linarith only [hr,this]
  have log := Real.log_le_log (by positivity) hsq
  rw [Real.log_pow] at log
  push_cast at log
  apply le_of_mul_le_mul_left _ (Real.log_pos (show (1:ℝ) < √(M:ℝ) by linarith))
  linarith only [log,rho_large hm hmult hx large]

private theorem two_price (hm : 2304 ≤ M)
    (hmult : ∀ p ∈ T.primeFactors, (24/25:ℝ) * √(M:ℝ) < (p:ℝ)*T.factorization p)
    (hz : ∀ p ∈ T.primeFactors, 0 ≤ z p ∧ z p ≤ 1)
    (hp : 2 ∈ T.primeFactors) (paid : 0 < unpaid T.primeFactors M z 2) :
    z 2 + share T M z 2 ≤ 1/6 := by
  have hpow := unpaid_pow (fun _ h => Nat.prime_of_mem_primeFactors h) hz hp
    (show 2^11 ≤ M by omega) paid
  push_cast at hpow
  have mult := hmult 2 hp
  push_cast at mult
  have lo : (12:ℝ) ≤ T.factorization 2 := by linarith only [mult,radius48 hm]
  rw [share_prime M z hp]
  have hd : unpaid T.primeFactors M z 2 / T.factorization 2 ≤ unpaid T.primeFactors M z 2 / 12 :=
    div_le_div_of_nonneg_left paid.le (by norm_num) lo
  linarith only [hd,hpow]

private theorem double_prime (hm : 2304 ≤ M)
    (hmult : ∀ p ∈ T.primeFactors, (24/25:ℝ) * √(M:ℝ) < (p:ℝ)*T.factorization p)
    (hz : ∀ p ∈ T.primeFactors, 0 ≤ z p ∧ z p ≤ 1)
    (hq : q ∈ T.primeFactors) (eq : T.factorization q = 2)
    (fit : q*2*(q*2) ≤ M) :
    share T M z (q*2) ≤ max (1-Root.mass T.primeFactors z (q*2)) 0 := by
  have pr : ∀ p ∈ T.primeFactors, Nat.Prime p := fun _ h => Nat.prime_of_mem_primeFactors h
  have pp := pr q hq
  have two : 0 < (2:ℕ) := by decide
  have pos := Nat.mul_pos pp.pos two
  let v := max (1-Root.mass T.primeFactors z (q*2)) 0
  have nn : 0 ≤ v := le_max_right _ _
  have sqbound : unpaid T.primeFactors M z q ≤ 2*v :=
    unpaid_square pr hz hq (dvd_mul_right _ _) pos fit
  have sq' : share T M z q ≤ v := by
    rw [share_prime M z hq,eq,Nat.cast_ofNat]
    linarith only [sqbound]
  rw [share_mul _ _ _ pp.pos two]
  by_cases h2 : 2 ∈ T.primeFactors
  · rcases le_or_gt (unpaid T.primeFactors M z 2) 0 with h0|h0
    · have hs : share T M z 2 ≤ 0 := by
        rw [share_prime M z h2]
        exact div_nonpos_of_nonpos_of_nonneg h0 (by positivity)
      exact (add_le_of_nonpos_right hs).trans sq'
    rcases le_or_gt (unpaid T.primeFactors M z q) 0 with h|h
    · have h2sq : unpaid T.primeFactors M z 2 ≤ 2*v :=
        unpaid_square pr hz h2 (dvd_mul_left _ _) pos fit
      have h2m := hmult 2 h2
      push_cast at h2m
      have lo : (2:ℝ) ≤ T.factorization 2 := by linarith only [h2m,radius48 hm]
      have hs : share T M z 2 ≤ v := by
        rw [share_prime M z h2]
        exact (div_le_iff₀ (by linarith : (0:ℝ) < T.factorization 2)).mpr
          (h2sq.trans (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left lo nn))
      rw [share_prime M z hq,eq,Nat.cast_ofNat]
      exact (add_le_of_nonpos_left (div_nonpos_of_nonpos_of_nonneg h (by norm_num))).trans hs
    have qq : q^2 ≤ M := by
      rw [sq]
      exact (Nat.mul_le_mul (show q ≤ q*2 by omega) (show q ≤ q*2 by omega)).trans fit
    have price := unpaid_pow pr hz hq qq h
    push_cast at price
    apply le_max_of_le_left
    rw [Root.mass_mul _ _ pp.ne_zero two.ne',price_prime hq pp,price_prime h2 (by decide),
      share_prime M z hq,eq,Nat.cast_ofNat]
    linarith only [h,price,unpaid_base (M:=M) pr hz hq,two_price hm hmult hz h2 h0]
  · have free : share T M z 2 = 0 := by
      unfold share
      rw [Root.prime_mass _ _ (by decide : Nat.Prime 2),if_neg h2]
    rw [free,add_zero]
    exact sq'

private theorem small_cofactor_share (hm : 2304 ≤ M)
    (hmult : ∀ p ∈ T.primeFactors, (24/25:ℝ) * √(M:ℝ) < (p:ℝ)*T.factorization p)
    (hz : ∀ p ∈ T.primeFactors, 0 ≤ z p ∧ z p ≤ 1) (hx : 0 < x)
    (fit : x*x ≤ M) :
    share T M z x ≤ max (1-Root.mass T.primeFactors z x) 0 := by
  have xr : (x:ℝ) ≤ √(M:ℝ) := Real.le_sqrt_of_sq_le (by
    rw [sq]
    exact_mod_cast fit)
  have half : rho T x ≤ 1/2 → share T M z x ≤ max (1-Root.mass T.primeFactors z x) 0 := by
    intro h
    refine (square_share hz hx fit).trans ?_
    exact (mul_le_mul_of_nonneg_right h (mul_nonneg (by norm_num) (le_max_right _ _))).trans
      (by linarith)
  by_cases large : ∀ p ∈ T.primeFactors, p ∣ x → 6 ≤ T.factorization p
  · exact half ((rho_small hm hmult hx large xr).trans (by norm_num))
  push Not at large
  obtain ⟨q,hq,⟨y,rfl⟩,small⟩ := large
  have pq := Nat.prime_of_mem_primeFactors hq
  have yp := Nat.pos_of_mul_pos_left hx
  have eq : 0 < T.factorization q := by
    rw [Nat.pos_iff_ne_zero,← Finsupp.mem_support_iff,Nat.support_factorization]
    exact hq
  have yb : y ≤ T.factorization q := by
    push_cast at xr
    have yp' : (24/25:ℝ) * y < T.factorization q := by
      apply lt_of_mul_lt_mul_left _ (Nat.cast_nonneg (α:=ℝ) q)
      linarith only [xr,hmult q hq]
    have : 24*y < 25*T.factorization q := by
      exact_mod_cast (show 24*(y:ℝ) < 25*T.factorization q by linarith)
    omega
  by_cases one : T.factorization q = 1
  · rw [show y = 1 by omega,mul_one,share_prime M z hq,one,Nat.cast_one,div_one,price_prime hq pq]
    exact le_max_of_le_left (unpaid_base (fun _ h => Nat.prime_of_mem_primeFactors h) hz hq)
  by_cases two : T.factorization q = 2
  · rcases (show y = 1 ∨ y = 2 by omega) with rfl|rfl
    · apply half
      rw [mul_one,rho_prime hq,two,Nat.cast_ofNat]
    · exact double_prime hm hmult hz hq two fit
  apply half
  rw [rho_mul T pq.pos yp,rho_prime hq]
  have le : (3:ℝ) ≤ T.factorization q := by exact_mod_cast (show 3 ≤ T.factorization q by omega)
  have frac := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 3) le
  linarith only [frac,cheap_five hm hmult yp (show y ≤ 5 by omega)]

/-- A row containing a singleton above √M has no excess over its shortfall. -/
theorem large_singleton (hm : 2304 ≤ M)
    (hmult : ∀ p ∈ T.primeFactors, (24/25:ℝ) * Real.sqrt M < (p:ℝ)*T.factorization p)
    (hz : ∀ q ∈ T.primeFactors, 0 ≤ z q ∧ z q ≤ 1)
    (hp : p ∈ T.primeFactors) (ep : T.factorization p = 1) (big : M.sqrt < p)
    (dv : p ∣ x) (hx : 0 < x) (fit : x ≤ M) :
    share T M z x ≤ missing T.primeFactors z x := by
  obtain ⟨d,rfl⟩ := dv
  have hd := Nat.pos_of_mul_pos_left hx
  have pp := Nat.prime_of_mem_primeFactors hp
  have ds : d*d ≤ M := by
    have dp : d ≤ p := by
      by_contra! h
      exact (not_le.mpr (Nat.sqrt_lt.mp big)) ((Nat.mul_le_mul_left _ h.le).trans fit)
    exact (Nat.mul_le_mul_right _ dp).trans fit
  have pr : ∀ q ∈ T.primeFactors, Nat.Prime q := fun _ h => Nat.prime_of_mem_primeFactors h
  have cof := small_cofactor_share hm hmult hz hd ds
  rw [share_mul _ _ _ pp.pos hd,share_prime M z hp,ep,Nat.cast_one,div_one]
  rcases le_total (Root.mass T.primeFactors z d) 1 with h|h
  · rw [max_eq_left (sub_nonneg.mpr h)] at cof
    apply le_max_of_le_left
    rw [Root.mass_mul _ _ pp.ne_zero hd.ne',price_prime hp pp]
    linarith only [cof,unpaid_base (M:=M) pr hz hp]
  · rw [max_eq_right (sub_nonpos.mpr h)] at cof
    exact (add_le_of_nonpos_right cof).trans
      (unpaid_missing pr hz hp (dvd_mul_right _ _) hx fit)

end Erdos708.Endgame17
