import ShareRho17

/-! # Ordinary rows in the divisor-share inequality
We separate the first two prime occurrences of multiplicity at most five.
The product left after removing them is at most 27. A composite remainder
of size y contributes at most y/2+2 to the sum of its prime factors with
multiplicity. This reduces the numerical comparisons to a finite table.
-/

namespace Erdos708.Endgame17.Ordinary
open Finset IntegralBound Root
noncomputable section

variable {T M x y p q : ℕ} {z : ℕ → ℝ}


theorem prime_mass (P : Finset ℕ) (w : ℕ → ℝ) (pp : p.Prime) (hp : p ∈ P) :
    mass P w p = w p := by
  unfold mass
  rw [sum_eq_single_of_mem p hp]
  · simp [pp.factorization]
  intro q _ ne
  simp [pp.factorization,ne]

theorem prime_zero (P : Finset ℕ) (w : ℕ → ℝ) (pp : p.Prime) (hp : p ∉ P) :
    mass P w p = 0 := by
  apply sum_eq_zero
  intro q hq
  simp [pp.factorization,show q ≠ p by rintro rfl; contradiction]

theorem epos (hp : p ∈ T.primeFactors) : 0 < T.factorization p := by
  rw [Nat.pos_iff_ne_zero,← Finsupp.mem_support_iff,Nat.support_factorization]
  exact hp

theorem rmul (T : ℕ) (hp : 0 < p) (hx : 0 < x) :
    rho T (p*x) = rho T p + rho T x := mass_mul _ _ hp.ne' hx.ne'

theorem smul (T M : ℕ) (z : ℕ → ℝ) (hp : 0 < p) (hx : 0 < x) :
    share T M z (p*x) = share T M z p + share T M z x := mass_mul _ _ hp.ne' hx.ne'

structure Input (T M : ℕ) (z : ℕ → ℝ) : Prop where
  hm : 2304 ≤ M
  hz : ∀ p ∈ T.primeFactors, 0 ≤ z p ∧ z p ≤ 1
  mult : ∀ p ∈ T.primeFactors, (24/25:ℝ) * Real.sqrt M < (p:ℝ)*T.factorization p
  base : ∀ p ∈ T.primeFactors, unpaid T.primeFactors M z p ≤ 1 - z p
  linear : ∀ p ∈ T.primeFactors, ∀ x, 0 < x → p*x ≤ M → 0 < unpaid T.primeFactors M z p →
    unpaid T.primeFactors M z p ≤ 2 - z p - mass T.primeFactors z x
  powers : ∀ p ∈ T.primeFactors, ∀ j : ℕ, p^j ≤ M → 0 < unpaid T.primeFactors M z p →
    unpaid T.primeFactors M z p ≤ 2 - ((j:ℝ)+1)*z p
  bound : ∀ x b, x ∣ b → 0 < b → b ≤ M →
    share T M z x ≤ rho T x * missing T.primeFactors z b

variable (h : Input T M z)
include h

theorem low_mult (hp : p ∈ T.primeFactors) : 47 ≤ p * T.factorization p := by
  have r : (48:ℝ) ≤ Real.sqrt M := (Real.le_sqrt (by norm_num) (by positivity)).mpr
    (by norm_num; exact_mod_cast h.hm)
  have e : (46:ℝ) < (p:ℝ)*T.factorization p := by linarith only [r,h.mult p hp]
  exact Nat.succ_le_of_lt (by exact_mod_cast e : 46 < p * T.factorization p)

theorem rho_prime (pp : p.Prime) : 1152 * rho T p ≤ 25 * p := by
  by_cases hp : p ∈ T.primeFactors
  · rw [rho, prime_mass _ _ pp hp,← mul_div_assoc]
    have ep : 0 < (T.factorization p:ℝ) := by exact_mod_cast epos hp
    apply (div_le_iff₀ ep).mpr
    have e : (47:ℝ) ≤ (p:ℝ)*T.factorization p := by exact_mod_cast low_mult h hp
    linarith only [e]
  rw [rho,prime_zero _ _ pp hp]
  rw [mul_zero]; positivity

theorem rho_total (hpos : 0 < x) : 1152 * rho T x ≤ 25 * x ∧
    (¬ x.Prime → 2304 * rho T x ≤ 25 * (x+4:ℝ)) := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases h1 : x = 1
    · subst x
      norm_num [rho,mass]
    by_cases pr : x.Prime
    · exact ⟨rho_prime h pr, fun hn => False.elim (hn pr)⟩
    have lt := (Nat.not_prime_iff_minFac_lt (by omega : 2 ≤ x)).mp pr
    have pp := Nat.minFac_prime h1
    obtain ⟨b,hb⟩ := Nat.minFac_dvd x
    have hb2 : 2 ≤ b := by
      by_contra! hu
      interval_cases b <;> simp only [mul_zero,mul_one] at hb <;> omega
    have hb' : b < x := by nlinarith [pp.two_le]
    have ha : (2:ℝ) ≤ x.minFac := by exact_mod_cast pp.two_le
    have hbr : (2:ℝ) ≤ b := by exact_mod_cast hb2
    have hs : (x:ℝ) = (x.minFac:ℝ)*b := by exact_mod_cast hb
    have e : rho T x = rho T x.minFac + rho T b := by
      conv => lhs; rw [hb]
      exact rmul T pp.pos (by omega)
    have small := (ih b hb' (by omega)).1
    have hp := rho_prime h pp
    constructor
    · nlinarith only [hp,small,e,hs,ha,hbr]
    · intro _
      nlinarith only [hp,small,e,hs,ha,hbr]


private def twice (v : ℕ) : ℕ := if v.Prime then 2*v else v+4

omit h in
set_option maxHeartbeats 1400000 in
private theorem table :
    ∀ a b : Fin 6, ∀ v : Fin 28, 2 ≤ a.val → a.val ≤ b.val →
      (a.val ≠ 2 ∨ 4 ≤ b.val) → 576*v.val < 625*a.val*b.val →
      (a.val ≠ 2 ∨ b.val ≠ 4 ∨ v.val ≠ 7) →
      10*(2304*(a.val+b.val) + 25*twice v.val*a.val*b.val) ≤
        9*2304*a.val*b.val := by
  decide +kernel

theorem rho_pair {i j : ℕ} (hi : 2 ≤ i) (hij : i ≤ j) (hj : j ≤ 5)
    (hd : i ≠ 2 ∨ 4 ≤ j) (hy : 0 < y) (hn : 576*y < 625*i*j) :
    1/(i:ℝ) + 1/(j:ℝ) + rho T y ≤ 9/10 := by
  by_cases ex : i = 2 ∧ j = 4 ∧ y = 7
  · obtain ⟨rfl,rfl,rfl⟩ := ex
    by_cases h7 : 7 ∈ T.primeFactors
    · have hn : 7 ≤ T.factorization 7 := by have := low_mult h h7; omega
      rw [rho,prime_mass _ _ (by decide : Nat.Prime 7) h7]
      have hr : 1/(T.factorization 7:ℝ) ≤ 1/7 :=
        one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hn)
      linarith
    rw [rho,prime_zero _ _ (by decide : Nat.Prime 7) h7]
    norm_num
  have hyl : y < 28 := by nlinarith [Nat.mul_le_mul (hij.trans hj) hj]
  have e := table ⟨i,by omega⟩ ⟨j,by omega⟩ ⟨y,hyl⟩ hi hij hd hn (by simp; omega)
  have e' : 10*(2304*((i:ℝ)+j)+25*twice y*i*j) ≤ 9*2304*(i:ℝ)*j := by exact_mod_cast e
  have f : 2304 * rho T y ≤ 25 * (twice y:ℝ) := by
    unfold twice
    split
    · push_cast
      linarith only [(rho_total h hy).1]
    · next hs =>
      push_cast
      exact (rho_total h hy).2 hs
  have ip : (0:ℝ) < i := by exact_mod_cast (by omega : 0 < i)
  have jp : (0:ℝ) < j := by exact_mod_cast (by omega : 0 < j)
  field_simp
  linarith only [e',mul_le_mul_of_nonneg_right f (show (0:ℝ) ≤ i*j by positivity)]

theorem cofactor (hp : p ∈ T.primeFactors) (hq : q ∈ T.primeFactors)
    (_hy : 0 < y) (hm : p*q*y ≤ M) :
    576*y < 625*T.factorization p*T.factorization q := by
  have mp := h.mult p hp
  have mq := h.mult q hq
  have pp := (Nat.prime_of_mem_primeFactors hp).pos
  have pq := (Nat.prime_of_mem_primeFactors hq).pos
  have e := mul_lt_mul mp mq.le (by have := h.hm; positivity) (by positivity)
  have e' : (576:ℝ)*M < 625*p*q*T.factorization p*T.factorization q := by
    nlinarith only [e,Real.sq_sqrt (show (0:ℝ) ≤ M by positivity)]
  have hn : 576*M < 625*p*q*T.factorization p*T.factorization q := by exact_mod_cast e'
  apply Nat.lt_of_mul_lt_mul_left (a := p*q)
  nlinarith only [hn,Nat.mul_le_mul_left 576 hm]


theorem s_upper (_hy : 0 < y) : share T M z y ≤ rho T y := by
  unfold share rho mass
  apply sum_le_sum
  intro p hp
  exact mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (by linarith only [h.base p hp,(h.hz p hp).1])
      (by positivity)) (by positivity)

omit h in
theorem rprime (hp : p ∈ T.primeFactors) : rho T p = 1 / (T.factorization p:ℝ) :=
  prime_mass _ _ (Nat.prime_of_mem_primeFactors hp) hp

omit h in
theorem sprime (M : ℕ) (z : ℕ → ℝ) (hp : p ∈ T.primeFactors) :
    share T M z p = unpaid T.primeFactors M z p / T.factorization p :=
  prime_mass _ _ (Nat.prime_of_mem_primeFactors hp) hp

omit h in
theorem wprime (z : ℕ → ℝ) (hp : p ∈ T.primeFactors) :
    mass T.primeFactors z p = z p :=
  prime_mass _ _ (Nat.prime_of_mem_primeFactors hp) hp

def Room (T M : ℕ) (z : ℕ → ℝ) (p : ℕ) :=
  9/10*(1-z p) - share T M z p

def active (T M : ℕ) (z : ℕ → ℝ) (p : ℕ) := 0 < unpaid T.primeFactors M z p

theorem room0 (hp : p ∈ T.primeFactors) (hi : T.factorization p = 2 ∨ T.factorization p = 3) :
    0 ≤ Room T M z p := by
  rw [Room,sprime M z hp]
  rcases hi with e|e <;> rw [e] <;> push_cast <;>
    linarith only [h.base p hp,(h.hz p hp).2]

theorem room2 (hp : p ∈ T.primeFactors) (hi : T.factorization p = 2)
    (ha : active T M z p) (hs : p^2 ≤ M) : 1/5 ≤ Room T M z p := by
  rw [Room,sprime M z hp,hi]
  have g := h.powers p hp 2 hs ha
  push_cast at *
  linarith only [g,h.base p hp]

theorem room3 (hp : p ∈ T.primeFactors) (hi : T.factorization p = 3)
    (ha : active T M z p) (hs : p^2 ≤ M) : 17/60 ≤ Room T M z p := by
  rw [Room,sprime M z hp,hi]
  have g := h.powers p hp 2 hs ha
  push_cast at *
  linarith only [g,h.base p hp]

theorem small_square (hp : p ∈ T.primeFactors) (hq : q ∈ T.primeFactors)
    (hm : p*q*y ≤ M) (hy : 25*T.factorization q ≤ 24*y) : p^2 ≤ M := by
  have hq' := h.mult q hq
  have hp' : 0 < (p:ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos
  have hy' : 25 * (T.factorization q:ℝ) ≤ 24 * y := by exact_mod_cast hy
  have hq'': Real.sqrt M ≤ (q:ℝ)*y := by
    nlinarith only [hq',mul_le_mul_of_nonneg_left hy' (Nat.cast_nonneg (α:=ℝ) q)]
  have ha : (p:ℝ)*q*y ≤ M := by exact_mod_cast hm
  have mp : 0 < Real.sqrt M := by have := h.hm; positivity
  have hp'' : (p:ℝ) ≤ Real.sqrt M := by
    apply le_of_mul_le_mul_right _ mp
    nlinarith only [mul_le_mul_of_nonneg_left hq'' hp'.le,ha,
      Real.sq_sqrt (show (0:ℝ) ≤ M by positivity)]
  exact_mod_cast (Real.le_sqrt hp'.le (by positivity)).mp hp''

omit h in
theorem accept_room (hp : p ∈ T.primeFactors) (hq : q ∈ T.primeFactors) (hy : 0 < y)
    (hr : 9/10 * mass T.primeFactors z y + share T M z y ≤ Room T M z p + Room T M z q) :
    share T M z (p*q*y) ≤ 9/10 * missing T.primeFactors z (p*q*y) := by
  have pp := (Nat.prime_of_mem_primeFactors hp).pos
  have pq := (Nat.prime_of_mem_primeFactors hq).pos
  apply le_trans _ (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num : (0:ℝ) ≤ 9/10))
  rw [smul T M z (Nat.mul_pos pp pq) hy,smul T M z pp pq,
      mass_mul _ _ (Nat.mul_pos pp pq).ne' hy.ne',mass_mul _ _ pp.ne' pq.ne',
      wprime z hp,wprime z hq]
  unfold Room at hr
  linarith


theorem small_active {j : ℕ} (pp : p.Prime) (hs : 0 < share T M z p)
    (hle : p^j ≤ 2304) (hk : p*(j+1) ≤ 47) :
    9/10 * mass T.primeFactors z p + share T M z p ≤ 2 / ((j:ℝ)+1) := by
  have hp : p ∈ T.primeFactors := by
    by_contra hn
    unfold share at hs
    rw [prime_zero _ _ pp hn] at hs
    exact lt_irrefl _ hs
  have hl : (j:ℝ)+1 ≤ T.factorization p := by
    exact_mod_cast Nat.le_of_mul_le_mul_left (hk.trans (low_mult h hp)) pp.pos
  rw [sprime M z hp] at hs
  have ha : 0 < unpaid T.primeFactors M z p := by
    by_contra! he
    exact hs.not_ge (div_nonpos_of_nonpos_of_nonneg he (by positivity))
  have cost := h.powers p hp j (hle.trans h.hm) ha
  have hb := div_le_div_of_nonneg_left ha.le (by positivity) hl
  rw [wprime z hp,sprime M z hp]
  apply le_trans (add_le_add le_rfl hb)
  rw [← le_sub_iff_add_le,div_sub_div_same,le_div_iff₀ (by positivity)]
  nlinarith only [cost,(h.hz p hp).1,Nat.cast_nonneg (α:=ℝ) j]

theorem room_cube (hp : p ∈ T.primeFactors) (hq : q ∈ T.primeFactors)
    (hi : T.factorization p = 2) (hj : T.factorization q = 2)
    (ha : active T M z p) (hy : 3 ≤ y) (hy' : y ≤ 4) (hm : p*q*y ≤ M) :
    9/10 * mass T.primeFactors z y - 1/10 ≤ Room T M z p := by
  have hs := small_square h hp hq hm (by omega)
  have hq24 : 24 ≤ q := by have := low_mult h hq; rw [hj] at this; omega
  have h3 : p * y^3 ≤ M := by
    have e : y^2 ≤ q := (Nat.pow_le_pow_left hy' 2).trans (by omega)
    rw [pow_succ,← mul_assoc]
    exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ e)).trans hm
  have g := h.linear p hp (y^3) (by positivity) h3 ha
  have u := h.powers p hp 2 hs ha
  rw [mass_power _ _ _ _ (by omega)] at g
  rw [Room,sprime M z hp,hi]
  push_cast at g u ⊢
  linarith only [g,u]

theorem room_fifth (hp : p ∈ T.primeFactors) (hq : q ∈ T.primeFactors)
    (hi : T.factorization p = 2) (hj : T.factorization q = 2)
    (ha : active T M z p) (hm : p*q*2 ≤ M) :
    5/2 * mass T.primeFactors z 2 - 1/2 ≤ Room T M z p := by
  have hq24 : 24 ≤ q := by have := low_mult h hq; rw [hj] at this; omega
  have h5 : p * 2^5 ≤ M := by nlinarith
  have g := h.linear p hp (2^5) (by norm_num) h5 ha
  rw [mass_power _ _ _ _ (by norm_num)] at g
  rw [Room,sprime M z hp,hi]
  push_cast at g ⊢
  linarith only [g,(h.hz p hp).2]

theorem pair_twos (hp : p ∈ T.primeFactors) (hq : q ∈ T.primeFactors)
    (hi : T.factorization p = 2) (hj : T.factorization q = 2)
    (ha : active T M z p) (hb : active T M z q)
    (hy : 0 < y) (hy' : y ≤ 4) (hm : p*q*y ≤ M) :
    share T M z (p*q*y) ≤ 9/10 * missing T.primeFactors z (p*q*y) := by
  apply accept_room hp hq hy
  have hm' : q*p*y ≤ M := by rwa [mul_comm q p]
  have hp0 := room0 h hp (.inl hi)
  have hq0 := room0 h hq (.inl hj)
  by_cases h1 : y = 1
  · rw [h1,show share T M z 1 = 0 by simp [share,mass],
      show mass T.primeFactors z 1 = 0 by simp [mass]]
    linarith only [hp0,hq0]
  by_cases h2 : y = 2
  · subst y
    have hs : 1/5 ≤ Room T M z p ∨ 1/5 ≤ Room T M z q := by
      rcases le_total p q with l|l
      · exact .inl (room2 h hp hi ha (by nlinarith))
      · exact .inr (room2 h hq hj hb (by nlinarith))
    by_cases hu : 0 < share T M z 2
    · have hv := small_active h (j := 11) (by decide : Nat.Prime 2) hu (by decide) (by decide)
      push_cast at hv
      rcases hs with hs|hs <;> linarith only [hv,hs,hp0,hq0]
    · have hp5 := room_fifth h hp hq hi hj ha hm
      have hq5 := room_fifth h hq hp hj hi hb hm'
      rcases hs with hs|hs <;> linarith only [le_of_not_gt hu,hs,hp0,hq0,hp5,hq5]
  have hs := room2 h hp hi ha (small_square h hp hq hm (by omega))
  have ht := room2 h hq hj hb (small_square h hq hp hm' (by omega))
  have hp3 := room_cube h hp hq hi hj ha (by omega) hy' hm
  have hq3 := room_cube h hq hp hj hi hb (by omega) hy' hm'
  have hl : (y:ℝ) ≤ 4 := by exact_mod_cast hy'
  linarith only [hs,ht,hp3,hq3,s_upper h hy,(rho_total h hy).1,hl]


private def reduced (T M : ℕ) (z : ℕ → ℝ) (y : ℕ) :=
  ∃ v, 0 < v ∧ v ≤ 3 ∧ v ∣ y ∧ share T M z y ≤ share T M z v

private theorem reduce_small (hy : 0 < y) (hy' : y ≤ 6) :
    reduced T M z y ∨
    (4 ≤ y ∧ 9/10 * mass T.primeFactors z y + share T M z y ≤ 29/60) := by
  by_cases e : y ≤ 3
  · exact .inl ⟨y,hy,e,dvd_refl _,le_rfl⟩
  have e4 : y = 4 ∨ y = 5 ∨ y = 6 := by omega
  have s2 := small_active h (j := 11) (by decide : Nat.Prime 2)
  have s3 := small_active h (j := 7) (by decide : Nat.Prime 3)
  have s5 := small_active h (j := 4) (by decide : Nat.Prime 5)
  rcases e4 with rfl|rfl|rfl
  · rw [show 4 = 2*2 by rfl]
    by_cases hs : 0 < share T M z 2
    · right
      refine ⟨le_rfl,?_⟩
      rw [smul _ _ _ (by decide : 0 < 2) (by decide : 0 < 2),
          mass_mul _ _ (by decide : 2 ≠ 0) (by decide : 2 ≠ 0)]
      have u := s2 hs (by decide) (by decide)
      push_cast at u
      linarith only [u]
    left
    refine ⟨2,by decide,by decide,by decide,?_⟩
    rw [smul _ _ _ (by decide : 0 < 2) (by decide : 0 < 2)]
    linarith
  · by_cases hs : 0 < share T M z 5
    · right
      refine ⟨by decide,?_⟩
      have u := s5 hs (by decide) (by decide)
      push_cast at u
      linarith only [u]
    left
    refine ⟨1,by decide,by decide,by decide,?_⟩
    rw [show share T M z 1 = 0 by simp [share,mass]]
    linarith
  · rw [show 6 = 2*3 by rfl]
    by_cases ha : 0 < share T M z 2
    · by_cases hb : 0 < share T M z 3
      · right
        refine ⟨by decide,?_⟩
        rw [smul _ _ _ (by decide : 0 < 2) (by decide : 0 < 3),
            mass_mul _ _ (by decide : 2 ≠ 0) (by decide : 3 ≠ 0)]
        have u := s2 ha (by decide) (by decide)
        have v := s3 hb (by decide) (by decide)
        push_cast at u v
        linarith only [u,v]
      left
      refine ⟨2,by decide,by decide,by decide,?_⟩
      rw [smul _ _ _ (by decide : 0 < 2) (by decide : 0 < 3)]
      linarith
    left
    refine ⟨3,by decide,by decide,by decide,?_⟩
    rw [smul _ _ _ (by decide : 0 < 2) (by decide : 0 < 3)]
    linarith

theorem pair_two_three (hp : p ∈ T.primeFactors) (hq : q ∈ T.primeFactors)
    (hi : T.factorization p = 2) (hj : T.factorization q = 3)
    (ha : active T M z p) (hb : active T M z q)
    (hy : 0 < y) (hy' : y ≤ 6) (hm : p*q*y ≤ M) :
    share T M z (p*q*y) ≤ 9/10 * missing T.primeFactors z (p*q*y) := by
  have pp := (Nat.prime_of_mem_primeFactors hp).pos
  have pq := (Nat.prime_of_mem_primeFactors hq).pos
  rcases reduce_small h hy hy' with ⟨v,hv,hle,hdiv,hu⟩|⟨e,hv⟩
  · have v3 : (v:ℝ) ≤ 3 := by exact_mod_cast hle
    have hv' : rho T (p*q*v) ≤ 9/10 := by
      rw [rmul _ (Nat.mul_pos pp pq) hv,rmul _ pp pq,rprime hp,rprime hq,hi,hj]
      push_cast
      linarith only [(rho_total h hv).1,v3]
    have h' := h.bound _ _ (mul_dvd_mul_left (p*q) hdiv) (by positivity) hm
    apply le_trans _ (le_trans h' (mul_le_mul_of_nonneg_right hv' (le_max_right _ _)))
    rw [smul _ _ _ (Nat.mul_pos pp pq) hy,smul _ _ _ (Nat.mul_pos pp pq) hv]
    exact add_le_add le_rfl hu
  apply accept_room hp hq hy
  have hs := room2 h hp hi ha (small_square h hp hq hm (by omega))
  have hm' : q*p*y ≤ M := by rwa [mul_comm q p]
  have ht := room3 h hq hj hb (small_square h hq hp hm' (by omega))
  linarith only [hs,ht,hv]


theorem inactive_pair (hp : p ∈ T.primeFactors) (hq : q ∈ T.primeFactors)
    (hi : 2 ≤ T.factorization p) (hb : ¬ active T M z q)
    (hy : 0 < y) (hy' : y ≤ 6) (hm : p*q*y ≤ M) :
    share T M z (p*q*y) ≤ 9/10 * missing T.primeFactors z (p*q*y) := by
  have pp := (Nat.prime_of_mem_primeFactors hp).pos
  have pq := (Nat.prime_of_mem_primeFactors hq).pos
  rw [mul_right_comm p q y] at hm ⊢
  apply share_le_active h.hz (Nat.mul_pos pp hy) pq hm
  · have e : unpaid T.primeFactors M z q = 0 :=
      le_antisymm (le_of_not_gt hb) (le_max_right _ _)
    rw [sprime M z hq,e,zero_div]
  rw [rmul T pp hy,rprime hp]
  have h2 := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 2)
    (show (2:ℝ) ≤ T.factorization p by exact_mod_cast hi)
  have h6 : (y:ℝ) ≤ 6 := by exact_mod_cast hy'
  linarith only [h2,h6,(rho_total h hy).1]

theorem ordered_pair (hp : p ∈ T.primeFactors) (hq : q ∈ T.primeFactors)
    (hi : 2 ≤ T.factorization p) (hij : T.factorization p ≤ T.factorization q)
    (hj : T.factorization q ≤ 5) (hy : 0 < y) (hm : p*q*y ≤ M) :
    share T M z (p*q*y) ≤ 9/10 * missing T.primeFactors z (p*q*y) := by
  have pp := (Nat.prime_of_mem_primeFactors hp).pos
  have pq := (Nat.prime_of_mem_primeFactors hq).pos
  have hn := cofactor h hp hq hy hm
  by_cases hd : T.factorization p ≠ 2 ∨ 4 ≤ T.factorization q
  · apply share_le_nine_tenths h.hz (by positivity) hm
    rw [rmul T (Nat.mul_pos pp pq) hy,rmul T pp pq,rprime hp,rprime hq]
    exact rho_pair h hi hij hj hd hy hn
  have ip : T.factorization p = 2 := by omega
  have jq : T.factorization q = 2 ∨ T.factorization q = 3 := by omega
  rw [ip] at hn
  have hy' : y ≤ 6 := by omega
  by_cases hb : active T M z q
  · by_cases ha : active T M z p
    · rcases jq with jq|jq
      · exact pair_twos h hp hq ip jq ha hb hy (by omega) hm
      · exact pair_two_three h hp hq ip jq ha hb hy hy' hm
    rw [mul_comm p q] at hm ⊢
    exact inactive_pair h hq hp (hi.trans hij) ha hy hy' hm
  exact inactive_pair h hp hq hi hb hy hy' hm

/-- Divisor-share bound for a positive input without a singleton. -/
theorem ordinary (hx : 0 < x) (hm : x ≤ M)
    (ordinary : ∀ t ∈ T.primeFactors, t ∣ x → T.factorization t ≠ 1) :
    share T M z x ≤ 9/10 * missing T.primeFactors z x := by
  by_cases hl : ∀ p ∈ T.primeFactors, p ∣ x → 6 ≤ T.factorization p
  · exact share_le_nine_tenths h.hz hx hm (rho_none h.hm h.mult hx hl hm)
  push Not at hl
  obtain ⟨p,hp,dv,hi⟩ := hl
  have hi' : 2 ≤ T.factorization p := by have := ordinary p hp dv; have := epos hp; omega
  obtain ⟨v,rfl⟩ := dv
  have pp := (Nat.prime_of_mem_primeFactors hp).pos
  have hv := Nat.pos_of_mul_pos_left hx
  by_cases hl : ∀ q ∈ T.primeFactors, q ∣ v → 6 ≤ T.factorization q
  · apply share_le_nine_tenths h.hz hx hm
    rw [rmul T pp hv,rprime hp]
    exact rho_one h.hm h.mult hp hi' (by omega) hv hl hm
  push Not at hl
  obtain ⟨q,hq,dv,hj⟩ := hl
  have hj' : 2 ≤ T.factorization q := by
    have := ordinary q hq (dvd_mul_of_dvd_right dv p)
    have := epos hq
    omega
  obtain ⟨y,rfl⟩ := dv
  have hy := Nat.pos_of_mul_pos_left hv
  rw [← mul_assoc] at hm ⊢
  rcases le_total (T.factorization p) (T.factorization q) with h₀|h₀
  · exact ordered_pair h hp hq hi' h₀ (by omega) hy hm
  rw [mul_comm p q] at hm ⊢
  exact ordered_pair h hq hp hj' h₀ (by omega) hy hm

end
end Erdos708.Endgame17.Ordinary

namespace Erdos708.IntegralBound.Explicit
open Finset Root Erdos708.Endgame17

theorem ordinary_shares {n M s T : ℕ} {A : Finset ℕ} {b : ℕ → ℕ} {z : ℕ → ℝ}
    {D : ℤ} {u : ℕ → ℕ} (r : Obstruction n A M s) (a : Data n A M s T b z D u)
    (hm : 2304 ≤ M)
    (hmult : ∀ p ∈ T.primeFactors, (24/25:ℝ) * Real.sqrt M < (p:ℝ)*T.factorization p) :
    ∀ i ∈ nonSingleton A T b, share T M z (b i) ≤ 9/10 * missing T.primeFactors z (b i) := by
  have hp (p : ℕ) (h : p ∈ T.primeFactors) := Nat.prime_of_mem_primeFactors h
  have hz := a.prices.unit
  have h : Ordinary.Input T M z := ⟨hm,hz,hmult,fun _ h => unpaid_base hp hz h,
    fun _ h _ => unpaid_lin hp hz h,fun _ h _ => unpaid_pow hp hz h,
    fun _ _ => share_le_rho hz⟩
  intro i hi
  obtain ⟨hi,ord⟩ := mem_filter.mp hi
  have ip : 0 < i := (show 0 < 2 by decide).trans_le (r.bound i hi).1
  have dv := a.alloc.divides i hi
  exact Ordinary.ordinary h (Nat.pos_of_dvd_of_pos dv ip)
    ((Nat.le_of_dvd ip dv).trans (r.bound i hi).2) ord

end Erdos708.IntegralBound.Explicit
