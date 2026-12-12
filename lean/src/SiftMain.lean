import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-!
# Reciprocal prime sums and a uniform elementary sieve
-/

/-! ## Root Harmonic -/

namespace Erdos708.IntegralBound.Root
open Finset Filter Real
noncomputable section

private theorem step_log (x : ℝ) (hx : 1 < x) :
    1 / ((x+1)*log (x+1)) ≤ log (log (x+1)) - log (log x) := by
  have xp : 0 < x := by linarith
  have a := Real.log_pos hx
  have b := Real.log_pos (by linarith : 1 < x+1)
  have l := log_le_sub_one_of_pos (div_pos xp (by linarith : 0 < x+1))
  rw [log_div xp.ne' (by linarith)] at l
  have m := log_le_sub_one_of_pos (div_pos a b)
  rw [log_div a.ne' b.ne'] at m
  have u : 1/(x+1) ≤ log (x+1) - log x := by
    have eq : 1/(x+1) = 1-x/(x+1) := by field_simp;ring
    linarith
  rw [← div_div]
  apply le_trans (div_le_div_of_nonneg_right u b.le)
  rw [sub_div,div_self b.ne']
  linarith

theorem cheb :
    ∀ᶠ k : ℕ in atTop, ((Nat.primesLE k).card:ℝ) ≤ 1.41 * k / log ((k:ℝ)+1) := by
  have a : 0 < 1.4 - log 4 := by
    rw [show (4:ℝ) = 2*2 by norm_num,log_mul (by norm_num) (by norm_num)]
    linarith [Real.log_two_lt_d9]
  have b := Chebyshev.eventually_primeCounting_le a
  have t : Tendsto (fun k : ℕ => (k:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (f := fun k : ℕ => (k:ℝ)) (fun k => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  filter_upwards [t.eventually b,eventually_ge_atTop 140] with k hk big
  simp only [add_sub_cancel,← Nat.cast_add_one,Nat.floor_natCast] at hk
  rw [Nat.primesLE_card_eq_primeCounting]
  have kl : (140:ℝ) ≤ k := by exact_mod_cast big
  apply le_trans (Nat.cast_le (α := ℝ) |>.mpr (Nat.monotone_primeCounting (Nat.le_succ k)))
  push_cast at hk
  apply hk.trans
  apply div_le_div_of_nonneg_right _ (Real.log_nonneg (by linarith))
  nlinarith

theorem harmonic_aux (t m : ℕ) (ht : 1 < t) (hm : t ≤ m)
    (h : ∀ k ≥ t, ((Nat.primesLE k).card:ℝ) ≤ 1.41 * k / log ((k:ℝ)+1)) :
    (∑ p ∈ Nat.primesLE m \ Nat.primesLE t, (1:ℝ)/p) ≤
      ((Nat.primesLE m).card:ℝ)/m + 1.41*(log (log m) - log (log t)) := by
  induction m,hm using Nat.le_induction with
  | base => simp; positivity
  | succ k hk ih =>
    have kp : (1:ℝ) < k := by exact_mod_cast ht.trans_le hk
    have lk := log_pos (by linarith : 1 < (k:ℝ)+1)
    have a : ((Nat.primesLE k).card:ℝ)/k - ((Nat.primesLE k).card:ℝ)/((k:ℝ)+1)
        ≤ 1.41 * (log (log ((k:ℝ)+1)) - log (log k)) := by
      apply le_trans _ (mul_le_mul_of_nonneg_left (step_log _ kp) (by norm_num))
      have c := (le_div_iff₀ lk).mp (h k hk)
      have kpos : 0 < (k:ℝ) := by linarith
      field_simp
      nlinarith
    rw [Nat.primesLE_succ]
    split
    · have out : k+1 ∉ Nat.primesLE t := by simp [Nat.mem_primesLE];omega
      rw [card_insert_of_notMem (Nat.notMem_primesLE k),insert_sdiff_of_notMem _ out,
        sum_insert (by simp [Nat.notMem_primesLE])]
      push_cast
      rw [add_div]
      linarith
    · push_cast
      linarith

theorem harmonic_tail :
    ∀ᶠ t : ℕ in atTop, (∑ p ∈ Nat.primesLE (t*t) \ Nat.primesLE t, (1:ℝ)/p) ≤ 99/100 := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp cheb
  have tl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop N,eventually_ge_atTop 2,tl.eventually (eventually_ge_atTop 200)] with t hn ht l
  change 200 ≤ log (t:ℝ) at l
  have tt := Nat.le_mul_of_pos_left t (by omega : 0 < t)
  apply (harmonic_aux t (t*t) (by omega) tt (fun k hk => hN _ (hn.trans hk))).trans
  have h := hN (t*t) (hn.trans tt)
  have tp : 0 < (t:ℝ) := by positivity
  have lp := Real.log_le_log (by positivity : (0:ℝ) < ↑(t*t:ℕ)) (le_add_of_nonneg_right zero_le_one)
  push_cast at lp h ⊢
  rw [log_mul tp.ne' tp.ne'] at lp ⊢
  have sm : ((Nat.primesLE (t*t)).card:ℝ) / ((t:ℝ)*t) ≤ 1/100 := by
    apply le_trans (div_le_div_of_nonneg_right h (by positivity))
    have pos : 0 < log ((t:ℝ)*t+1) := by linarith
    field_simp
    rw [sq,div_le_iff₀ pos]; linarith
  rw [← two_mul, log_mul (by norm_num) (by linarith : log (t:ℝ) ≠ 0)]
  linarith [Real.log_two_lt_d9]

end
end Erdos708.IntegralBound.Root

/-! ## Sift Count -/

namespace Erdos708.IntegralBound.Root
open Finset
noncomputable section
open scoped Classical

def avoids (z x : ℕ) := ∀ p ∈ Nat.primesLE z, ¬ p ∣ x

def sift (z s N : ℕ) := (Ioc s (s+N)).filter (avoids z)

def volume (z : ℕ) := ∏ p ∈ Nat.primesLE z, (1 - 1/(p:ℝ))

def lengthQ (s N p : ℕ) := (s+N)/p - s/p

theorem lengthQ_bounds (s N p : ℕ) (hp : 0 < p) :
    N / p ≤ lengthQ s N p ∧ lengthQ s N p ≤ N/p + 1 := by
  have l : s/p + N/p ≤ (s+N)/p := Nat.div_add_div_le_add_div
  have h : (s+N)/p < s/p+N/p+2 := by
    rw [Nat.div_lt_iff_lt_mul hp,add_mul,add_mul,two_mul]
    have a := Nat.mod_add_div s p
    have b := Nat.mod_add_div N p
    rw [mul_comm (s/_),mul_comm (N/_)]
    have := Nat.mod_lt s hp
    have := Nat.mod_lt N hp
    omega
  unfold lengthQ
  have : 0 ≤ N/p := Nat.zero_le _
  omega

theorem lengthQ_real (s N p : ℕ) (hp : 0 < p) :
    |(lengthQ s N p:ℝ) - N/(p:ℝ)| ≤ 1 := by
  have pp : 0 < (p:ℝ) := by exact_mod_cast hp
  obtain ⟨a,b⟩ := lengthQ_bounds s N p hp
  have l : (N:ℝ)/p ≤ (lengthQ s N p:ℝ)+1 := by
    rw [div_le_iff₀ pp]
    exact_mod_cast ((Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_of_le a)).le
  have h : ((N/p:ℕ):ℝ) ≤ (N:ℝ)/p := (le_div_iff₀ pp).mpr (by exact_mod_cast Nat.div_mul_le_self N p)
  have v := Nat.cast_le (α := ℝ) |>.mpr b
  push_cast at v
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem sift_mul (s N p z : ℕ) (prime : p.Prime) (large : z < p) :
    (sift z s N).filter (fun x => p ∣ x) =
      (sift z (s/p) (lengthQ s N p)).image (fun y => y*p) := by
  have endpt : s/p + lengthQ s N p = (s+N)/p :=
    Nat.add_sub_of_le (Nat.div_le_div_right (by omega : s ≤ s+N))
  have eq (y) : avoids z (y*p) ↔ avoids z y := by
    constructor
    · exact fun a q m d => a q m (d.trans (dvd_mul_right _ _))
    · intro a q m d
      obtain ⟨l,h⟩ := Nat.mem_primesLE.mp m
      exact a q m ((h.dvd_mul.mp d).resolve_right (fun v => (by omega : q ≠ p)
        (((Nat.dvd_prime prime).mp v).resolve_left h.ne_one)))
  ext x
  constructor
  · intro h
    obtain ⟨m,d⟩ := mem_filter.mp h
    obtain ⟨i,a⟩ := mem_filter.mp m
    obtain ⟨y,rfl⟩ := d
    rw [mul_comm] at i a ⊢
    rw [mem_Ioc] at i
    refine mem_image.mpr ⟨y,mem_filter.mpr ⟨?_,(eq y).mp a⟩,rfl⟩
    rw [endpt,mem_Ioc,Nat.div_lt_iff_lt_mul prime.pos,Nat.le_div_iff_mul_le prime.pos]
    exact i
  · intro h
    obtain ⟨y,m,rfl⟩ := mem_image.mp h
    obtain ⟨i,a⟩ := mem_filter.mp m
    rw [endpt,mem_Ioc,Nat.div_lt_iff_lt_mul prime.pos,Nat.le_div_iff_mul_le prime.pos] at i
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ioc.mpr i,(eq y).mpr a⟩,dvd_mul_left _ _⟩

theorem sift_step (z s N : ℕ) (hp : (z+1).Prime) :
    (sift (z+1) s N).card + (sift z (s/(z+1)) (lengthQ s N (z+1))).card =
      (sift z s N).card := by
  have eq : sift (z+1) s N = (sift z s N).filter fun x => ¬ (z+1) ∣ x := by
    ext x
    simp [sift,avoids,Nat.primesLE_succ,hp,and_comm,and_left_comm]
  have a := card_filter_add_card_filter_not (s := sift z s N) (fun x => z+1 ∣ x)
  rw [sift_mul s N _ _ hp (by omega),card_image_of_injective _
    (fun _ _ h => Nat.eq_of_mul_eq_mul_right hp.pos h)] at a
  rw [eq,add_comm]
  exact a

theorem vol_step (z : ℕ) (hp : (z+1).Prime) :
    volume (z+1) = volume z * (1 - 1/((z+1:ℕ):ℝ)) := by
  rw [volume,Nat.primesLE_succ,if_pos hp,prod_insert (Nat.notMem_primesLE z),mul_comm]
  rfl

theorem vol_pos (z : ℕ) : 0 < volume z := by
  apply prod_pos
  intro p hp
  have pr := (Nat.mem_primesLE.mp hp).2
  exact sub_pos.mpr ((div_lt_one (by exact_mod_cast pr.pos : 0 < (p:ℝ))).mpr (by exact_mod_cast pr.one_lt))

theorem vol_anti : Antitone volume := by
  apply antitone_nat_of_succ_le
  intro n
  by_cases h : (n+1).Prime
  · rw [vol_step n h]
    exact mul_le_of_le_one_right (vol_pos _).le (sub_le_self _ (by positivity))
  · simp [volume,Nat.primesLE_succ,h]

theorem vol_one (z : ℕ) : volume z ≤ 1 := by
  simpa [volume] using vol_anti (Nat.zero_le z)

def err (z s N : ℕ) := |((sift z s N).card:ℝ) - N * volume z|

theorem err_step (z s N : ℕ) (hp : (z+1).Prime) :
    err (z+1) s N ≤ err z s N + err z (s/(z+1)) (lengthQ s N (z+1)) + volume z := by
  have a := congrArg (fun k : ℕ => (k:ℝ)) (sift_step z s N hp)
  simp only [Nat.cast_add] at a
  have b := abs_le.mp (lengthQ_real s N (z+1) hp.pos)
  have k := mul_le_mul_of_nonneg_right b.1 (vol_pos z).le
  have l := mul_le_mul_of_nonneg_right b.2 (vol_pos z).le
  unfold err
  rw [vol_step z hp]
  simp only [div_eq_mul_inv] at *
  apply abs_le.mpr
  constructor <;> linarith [le_abs_self (((sift z s N).card:ℝ)-N*volume z),
    neg_le_abs (((sift z s N).card:ℝ)-N*volume z),
    le_abs_self (((sift z (s/(z+1)) (lengthQ s N (z+1))).card:ℝ)-lengthQ s N (z+1)*volume z),
    neg_le_abs (((sift z (s/(z+1)) (lengthQ s N (z+1))).card:ℝ)-lengthQ s N (z+1)*volume z)]

end
end Erdos708.IntegralBound.Root

/-! ## Sift Blocks -/

namespace Erdos708.IntegralBound.Root
open Finset Filter Real
noncomputable section

theorem vol_diff (t z : ℕ) (h : t ≤ z) :
    volume t - volume z ≤ volume t * ∑ p ∈ Nat.primesLE z \ Nat.primesLE t, (1:ℝ)/p := by
  induction z,h using Nat.le_induction with
  | base => simp
  | succ z h ih =>
    by_cases p : (z+1).Prime
    · have out : z+1 ∉ Nat.primesLE t := by simp [Nat.mem_primesLE];omega
      rw [vol_step z p,Nat.primesLE_succ,if_pos p,insert_sdiff_of_notMem _ out,
        sum_insert (by simp [Nat.notMem_primesLE])]
      have a := mul_le_mul_of_nonneg_right (vol_anti h) (by positivity : 0 ≤ 1/((z+1:ℕ):ℝ))
      linarith
    · simpa [volume,Nat.primesLE_succ,p] using ih

theorem err_add (t z s N : ℕ) (h : t ≤ z) (A : ℝ)
    (step : ∀ p, t < p → p ≤ z → Nat.Prime p →
      err (p-1) (s/p) (lengthQ s N p) + volume (p-1) ≤ A * (1/(p:ℝ))) :
    err z s N ≤ err t s N + A * ∑ p ∈ Nat.primesLE z \ Nat.primesLE t, (1:ℝ)/p := by
  induction z,h using Nat.le_induction with
  | base => simp
  | succ z h ih =>
    have prev := ih (fun p l u => step p l (by omega))
    by_cases p : (z+1).Prime
    · have out : z+1 ∉ Nat.primesLE t := by simp [Nat.mem_primesLE];omega
      rw [Nat.primesLE_succ,if_pos p,insert_sdiff_of_notMem _ out,
        sum_insert (by simp [Nat.notMem_primesLE])]
      have a := step (z+1) (by omega) le_rfl p
      rw [Nat.add_sub_cancel] at a
      linarith [err_step z s N p]
    · simpa [err,sift,avoids,volume,Nat.primesLE_succ,p] using prev

theorem err_fixed (z s N : ℕ) : err z s N ≤ 3^z := by
  induction z generalizing s N with
  | zero =>
    have e : sift 0 s N = Ioc s (s+N) := by simp [sift,avoids]
    simp [err,e,volume]
  | succ z ih =>
    have a := ih s N
    rw [pow_succ]
    have b : (1:ℝ) ≤ 3^z := one_le_pow₀ (by norm_num)
    by_cases p : (z+1).Prime
    · linarith [err_step z s N p,ih (s/(z+1)) (lengthQ s N (z+1)),vol_one z]
    · have e : err (z+1) s N = err z s N := by simp [err,sift,avoids,volume,Nat.primesLE_succ,p]
      rw [e]
      linarith

theorem short_block :
    ∀ᶠ z : ℕ in atTop, ∃ t : ℕ, 2 ≤ t ∧ t < z ∧ t^10 ≤ z^9 ∧
      (∑ p ∈ Nat.primesLE z \ Nat.primesLE t, (1:ℝ)/p) ≤ 1/5 := by
  obtain ⟨B,b⟩ := eventually_atTop.mp cheb
  have tl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop (B^10),eventually_ge_atTop (2^80),
    tl.eventually (eventually_ge_atTop 400)] with z zb big high
  change 400 ≤ log (z:ℝ) at high
  have zp : 1 < z := by omega
  have zp' : (1:ℝ) < z := by exact_mod_cast zp
  let t := Nat.findGreatest (fun n => n^10 ≤ z^9) z
  have up : t^10 ≤ z^9 := Nat.findGreatest_spec (P := fun n => n^10 ≤ z^9) (m := 0) (Nat.zero_le _) (by simp)
  have lt : t < z := by
    by_contra! no
    exact (Nat.pow_lt_pow_right zp (by decide : 9 < 10)).not_ge
      ((Nat.pow_le_pow_left no 10).trans up)
  have nxt : z^9 < (t+1)^10 := by
    by_contra! neg
    have e : t+1 ≤ t := Nat.le_findGreatest (by omega) neg
    omega
  have low : B ≤ t := Nat.le_findGreatest
    ((Nat.le_self_pow (by decide : 10 ≠ 0) B).trans zb) (zb.trans (Nat.le_self_pow (by decide) z))
  have two : 2 ≤ t := Nat.le_findGreatest (by omega) (by
    apply le_trans _ (Nat.le_self_pow (by decide) z)
    omega)
  have tv : (1:ℝ) < t := by exact_mod_cast two
  have sl : 8 * log (t:ℝ) ≥ 7 * log (z:ℝ) := by
    have h : (z:ℝ)^9 ≤ (2*(t:ℝ))^10 := by
      exact_mod_cast nxt.le.trans (Nat.pow_le_pow_left (by omega : t+1 ≤ 2*t) 10)
    have a := log_le_log (by positivity) h
    rw [log_pow,log_pow,log_mul (by norm_num) (by positivity)] at a
    push_cast at a
    linarith [Real.log_two_lt_d9]
  refine ⟨t,two,lt,up,?_⟩
  apply (harmonic_aux t z two lt.le (fun n m => b n (low.trans m))).trans
  have l := log_le_log (by positivity : 0 < (z:ℝ)) (le_add_of_nonneg_right zero_le_one)
  have c : ((Nat.primesLE z).card:ℝ)/z ≤ 1/250 := by
    apply le_trans (div_le_div_of_nonneg_right (b z (low.trans lt.le)) (by positivity))
    have pos : 0 < log ((z:ℝ)+1) := by linarith
    field_simp
    linarith
  have r := log_le_log (log_pos zp') (by linarith : log (z:ℝ) ≤ 8/7 * log (t:ℝ))
  rw [log_mul (by norm_num) (log_pos tv).ne'] at r
  have a := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 8/7)
  have a' : log (8/7) ≤ 1/8 + 14/1000 := by
    have v := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 16/15)
    have w := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 15/14)
    rw [show (8/7:ℝ) = (16/15)*(15/14) by norm_num,log_mul (by norm_num) (by norm_num)]
    linarith
  linarith

end
end Erdos708.IntegralBound.Root

/-! ## Sift Base -/

namespace Erdos708.IntegralBound.Root
open Finset Filter Real
noncomputable section

theorem vol_sqrt : ∀ᶠ z : ℕ in atTop, 2 ≤ z.sqrt ∧ z.sqrt < z ∧ volume z.sqrt ≤ 200 * volume z := by
  obtain ⟨B,h⟩ := eventually_atTop.mp harmonic_tail
  filter_upwards [eventually_ge_atTop (B*B),eventually_ge_atTop 40000] with z zb big
  let t := z.sqrt
  have two : 200 ≤ t := Nat.le_sqrt.mpr big
  have b : B ≤ t := Nat.le_sqrt.mpr zb
  have e := Nat.sqrt_le z
  change t*t ≤ z at e
  have gt : t < z := by nlinarith
  refine ⟨by exact (show 2 ≤ 200 by decide).trans two,gt,?_⟩
  let S := Nat.primesLE ((t+1)*(t+1)) \ Nat.primesLE (t+1)
  have sub : Nat.primesLE z \ Nat.primesLE t ⊆ insert (t+1) S := by
    intro p m
    obtain ⟨l,u⟩ := mem_sdiff.mp m
    obtain ⟨pz,pr⟩ := Nat.mem_primesLE.mp l
    have q : ¬ p ≤ t := fun a => u (Nat.mem_primesLE.mpr ⟨a,pr⟩)
    have tt : z < (t+1)*(t+1) := Nat.lt_succ_sqrt z
    by_cases a : p = t+1
    · exact mem_insert.mpr (Or.inl a)
    exact mem_insert.mpr (Or.inr (mem_sdiff.mpr ⟨Nat.mem_primesLE.mpr ⟨by omega,pr⟩,
      fun m => (by omega : ¬ p ≤ t+1) (Nat.mem_primesLE.mp m).1⟩))
  have out : t+1 ∉ S := fun m => (mem_sdiff.mp m).2
    (Nat.mem_primesLE.mpr ⟨le_rfl,(Nat.mem_primesLE.mp (mem_sdiff.mp m).1).2⟩)
  have l := sum_le_sum_of_subset_of_nonneg (f := fun p : ℕ => 1/(p:ℝ))
    sub (fun _ _ _ => by positivity)
  rw [sum_insert out] at l
  have a : (1:ℝ)/↑(t+1:ℕ) ≤ 1/200 :=
    one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast (show 200 ≤ t+1 by omega))
  have v := (vol_diff t z gt.le).trans
    (mul_le_mul_of_nonneg_left (l.trans (add_le_add a (h _ (b.trans (Nat.le_succ t))))) (vol_pos t).le)
  change volume t ≤ _
  linarith

theorem sift_anti (t z s N : ℕ) (h : t ≤ z) :
    (sift z s N).card ≤ (sift t s N).card := by
  classical
  apply card_le_card
  intro x m
  obtain ⟨i,l⟩ := mem_filter.mp m
  exact mem_filter.mpr ⟨i,fun p hp => l p (Nat.mem_primesLE.mpr
    ⟨(Nat.mem_primesLE.mp hp).1.trans h,(Nat.mem_primesLE.mp hp).2⟩)⟩

def errorCap (A : ℝ) (k z N : ℕ) := A / (k:ℝ)^10 * N * volume z

theorem small_k (A : ℝ) (k z s N : ℕ) (kp : 1 ≤ k) (b : 400 * (k:ℝ)^10 ≤ A)
    (vol : volume z.sqrt ≤ 200 * volume z)
    (ih : err z.sqrt s N ≤ errorCap A (2*k) z.sqrt N) :
    err z s N ≤ errorCap A k z N := by
  have y : 400 ≤ A/(k:ℝ)^10 := (le_div_iff₀ (by positivity)).mpr b
  have eq : A / ((2*k:ℕ):ℝ)^10 = (A / (k:ℝ)^10)/1024 := by
    push_cast
    rw [mul_pow]
    ring
  unfold err errorCap at *
  rw [eq] at ih
  have l := (abs_le.mp ih).2
  have u := mul_le_mul_of_nonneg_left vol (Nat.cast_nonneg (α := ℝ) N)
  have v := mul_le_mul_of_nonneg_left u (show 0 ≤ A / (k:ℝ)^10 by linarith)
  have w := mul_le_mul_of_nonneg_right y (mul_nonneg (Nat.cast_nonneg (α := ℝ) N) (vol_pos z).le)
  have a := Nat.cast_le (α := ℝ) |>.mpr (sift_anti _ _ s N (Nat.sqrt_le_self z))
  have c := Nat.cast_nonneg (α := ℝ) (sift z s N).card
  have d := mul_nonneg (Nat.cast_nonneg (α := ℝ) N) (vol_pos z).le
  apply abs_le.mpr
  constructor <;> linarith

theorem growth_constants :
    ∃ K : ℕ, 200 ≤ K ∧ ∀ k ≥ K, 10 * (k:ℝ)^10 ≤ (2:ℝ)^k := by
  have t := tendsto_pow_const_div_const_pow_of_one_lt 10 (by norm_num : (1:ℝ) < 2)
  obtain ⟨B,h⟩ := eventually_atTop.mp (t.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/10)))
  refine ⟨max B 200,by omega,?_⟩
  intro k hk
  have l : (k:ℝ)^10/2^k < 1/10 := h k (by omega)
  linarith [(div_lt_iff₀ (by positivity : (0:ℝ) < 2^k)).mp l]

end
end Erdos708.IntegralBound.Root

/-! ## Sift Step -/

namespace Erdos708.IntegralBound.Root
open Finset Filter Real
noncomputable section
open scoped Classical

theorem cap_ratio (A c r : ℝ) (k j : ℕ) (a : 1 ≤ A) (cp : 0 ≤ c)
    (h : 1 ≤ c*r^10) (b : r*k ≤ j) (rp : 0 ≤ r) (kp : 1 ≤ k) (jp : 1 ≤ j) :
    A/(j:ℝ)^10 ≤ c*(A/(k:ℝ)^10) := by
  have l := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) b 10) cp
  rw [mul_pow] at l
  have u := mul_le_mul_of_nonneg_right h (pow_nonneg (Nat.cast_nonneg (α := ℝ) k) 10)
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  have v : (k:ℝ)^10 ≤ c*(j:ℝ)^10 := by linarith
  linarith [mul_le_mul_of_nonneg_left v (by linarith : 0 ≤ A)]

def Valid (A : ℝ) (z : ℕ) := ∀ k s N : ℕ, 1 ≤ k → z^k ≤ N → err z s N ≤ errorCap A k z N

theorem step_aux (A : ℝ) (k z t s N p : ℕ) (a : 1 ≤ A) (hk : 200 ≤ k)
    (growth : 10 * (k:ℝ)^10 ≤ (2:ℝ)^k) (n : z^k ≤ N)
    (ht : 2 ≤ t) (tp : t < p) (pz : p ≤ z) (ih : Valid A (p-1)) :
    err (p-1) (s/p) (lengthQ s N p) + volume (p-1) ≤ 2*errorCap A k t N * (1/(p:ℝ)) := by
  have hp : 0 < p := by omega
  have e : k-1+1=k := by omega
  have f : z^(k-1) ≤ N/p := by
    apply (Nat.le_div_iff_mul_le hp).mpr
    exact (Nat.mul_le_mul_left _ pz).trans (by rw [← pow_succ,e]; exact n)
  have g := ih (k-1) (s/p) _ (by omega)
    ((Nat.pow_le_pow_left (show p-1 ≤ z by omega) _).trans (f.trans (lengthQ_bounds s N p hp).1))
  let x := (N:ℝ)/p
  let y := A/(k:ℝ)^10
  have b : (2:ℝ)^k ≤ (z:ℝ)^(k-1)*2 := by
    calc
      _ = (2:ℝ)^(k-1)*2 := by rw [← pow_succ,e]
      _ ≤ _ := by gcongr; exact_mod_cast (show 2 ≤ z by omega)
  have u : (z:ℝ)^(k-1) ≤ x := by
    apply (le_div_iff₀ (by positivity)).mpr
    exact_mod_cast (Nat.le_div_iff_mul_le hp).mp f
  have w : 5*(k:ℝ)^10 ≤ x := by linarith
  have xx : 5 ≤ x := by linarith [one_le_pow₀ (show (1:ℝ) ≤ k by exact_mod_cast (show 1 ≤ k by omega)) (n := 10)]
  have yy : 5 ≤ y*x := by
    unfold y
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    nlinarith
  have r : A/((k-1:ℕ):ℝ)^10 ≤ 6/5*y := by
    apply cap_ratio A _ (99/100) k _ a (by norm_num) (by norm_num) _ (by norm_num) (by omega) (by omega)
    rw [Nat.cast_sub (by omega : 1 ≤ k),Nat.cast_one]
    linarith [(show (200:ℝ) ≤ k by exact_mod_cast hk)]
  have l : (lengthQ s N p:ℝ) ≤ 6/5*x := by
    have v := (abs_le.mp (lengthQ_real s N p hp)).2
    change _ - x ≤ _ at v
    linarith
  have o := mul_le_mul r l (Nat.cast_nonneg _) (by unfold y; positivity)
  have q : A/((k-1:ℕ):ℝ)^10 * lengthQ s N p + 1 ≤ 2*y*x := by linarith
  unfold errorCap at *
  refine (add_le_add g (le_refl _)).trans ?_
  rw [← add_one_mul]
  calc
    _ ≤ 2*y*x*volume t := mul_le_mul q (vol_anti (by omega)) (vol_pos _).le (by linarith)
    _ = _ := by unfold y x; ring

end
end Erdos708.IntegralBound.Root

/-! ## Sift Main -/

namespace Erdos708.IntegralBound.Root
open Finset Filter Real
noncomputable section
open scoped Classical

theorem large_k (A : ℝ) (k z t s N : ℕ) (a : 1 ≤ A) (hk : 200 ≤ k)
    (growth : 10 * (k:ℝ)^10 ≤ (2:ℝ)^k) (n : z^k ≤ N)
    (ht : 2 ≤ t) (tz : t < z) (b : t^10 ≤ z^9)
    (sum : (∑ p ∈ Nat.primesLE z \ Nat.primesLE t, (1:ℝ)/p) ≤ 1/5)
    (ih : ∀ u < z, 2 ≤ u → Valid A u) : err z s N ≤ errorCap A k z N := by
  let j := k+k/10+1
  have jj : 11*k ≤ 10*j := by unfold j; omega
  have h : t^j ≤ z^k := by
    apply le_of_pow_le_pow_left₀ (by omega : 10 ≠ 0) (Nat.zero_le _)
    rw [← pow_mul,mul_comm, pow_mul]
    refine (Nat.pow_le_pow_left b _).trans ?_
    rw [← pow_mul,← pow_mul]
    exact Nat.pow_le_pow_right (by omega) (by unfold j; omega)
  have l := ih t tz ht j s N (by omega) (h.trans n)
  have v := vol_pos t
  have r : A/(j:ℝ)^10 ≤ 2/5*(A/(k:ℝ)^10) := by
    apply cap_ratio A _ (11/10) k _ a (by norm_num) (by norm_num) _ (by norm_num) (by omega) (by omega)
    linarith [(show (11:ℝ)*k ≤ 10*j by exact_mod_cast jj)]
  have q := err_add t z s N tz.le (2*errorCap A k t N) (fun p tp pz _ =>
    step_aux A k z t s N p a hk growth n ht tp pz (ih _ (by omega) (by omega)))
  have u := (vol_diff t z tz.le).trans (mul_le_mul_of_nonneg_left sum v.le)
  have f := mul_le_mul_of_nonneg_left u (show 0 ≤ A/(k:ℝ)^10*N by positivity)
  have o := mul_le_mul_of_nonneg_left sum (show 0 ≤ 2*errorCap A k t N by unfold errorCap; positivity)
  have i := mul_le_mul_of_nonneg_right r (show 0 ≤ (N:ℝ)*volume t by positivity)
  unfold errorCap at *
  linarith

theorem uniform_error : ∃ A : ℝ, 1 ≤ A ∧ ∀ z : ℕ, 2 ≤ z → Valid A z := by
  obtain ⟨K,hK,g⟩ := growth_constants
  obtain ⟨Z,hZ⟩ := eventually_atTop.mp (vol_sqrt.and short_block)
  let A := max (400*(K:ℝ)^10) ((K:ℝ)^10*3^Z/volume Z)
  have ak : 400*(K:ℝ)^10 ≤ A := le_max_left _ _
  have a : 1 ≤ A := by
    have l : (1:ℝ) ≤ K := by exact_mod_cast (show 1 ≤ K by omega)
    linarith [one_le_pow₀ l (n := 10)]
  refine ⟨A,a,?_⟩
  intro z
  induction z using Nat.strongRecOn with
  | ind z ih =>
    intro hz k s N kp n
    by_cases big : Z ≤ z
    · obtain ⟨⟨two,lt,vol⟩,t,ht,tz,b,sum⟩ := hZ z big
      by_cases h : K ≤ k
      · exact large_k A k z t s N a (by omega) (g k h) n ht tz b sum ih
      have e : z.sqrt^(2*k) ≤ N := by
        rw [pow_mul,sq]
        exact (Nat.pow_le_pow_left (Nat.sqrt_le z) _).trans n
      exact small_k A k z s N kp (le_trans (by gcongr; omega) ak) vol
        (ih _ lt two _ _ _ (by omega) e)
    have l : (k:ℝ)^10 ≤ (K:ℝ)^10 * N := by
      by_cases h : K ≤ k
      · have w : (2:ℝ)^k ≤ N := by exact_mod_cast (Nat.pow_le_pow_left hz k).trans n
        have r := one_le_pow₀ (show (1:ℝ) ≤ K by exact_mod_cast (show 1 ≤ K by omega)) (n := 10)
        linarith [g k h,mul_le_mul_of_nonneg_right r (Nat.cast_nonneg (α := ℝ) N)]
      have p : 1 ≤ N := (Nat.one_le_pow k z (by omega)).trans n
      exact le_trans (by gcongr; omega : (k:ℝ)^10 ≤ (K:ℝ)^10)
        (le_mul_of_one_le_right (by positivity) (by exact_mod_cast p))
    have u := (div_le_iff₀ (vol_pos Z)).mp (show (K:ℝ)^10*3^Z/volume Z ≤ A from le_max_right _ _)
    have v := u.trans (mul_le_mul_of_nonneg_left (vol_anti (by omega : z ≤ Z)) (by linarith))
    refine (err_fixed z s N).trans (le_trans (show (3:ℝ)^z ≤ 3^Z by gcongr; norm_num; omega) ?_)
    unfold errorCap
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_right l (by positivity : (0:ℝ) ≤ 3^Z),
      mul_le_mul_of_nonneg_right v (Nat.cast_nonneg (α := ℝ) N)]

end
end Erdos708.IntegralBound.Root

/-! ## Sift Volume -/

namespace Erdos708.IntegralBound.Root
open Finset Filter Real
noncomputable section
open scoped Classical

def SieveRange (L : ℕ) := ∀ z s N : ℕ, 1 ≤ z → z^L ≤ N →
  (N:ℝ)*volume z/2 ≤ (sift z s N).card ∧ ((sift z s N).card:ℝ) ≤ 2*N*volume z

theorem sieve_range : ∃ L : ℕ, 1 ≤ L ∧ SieveRange L := by
  obtain ⟨A,a,h⟩ := uniform_error
  obtain ⟨L,l⟩ := exists_nat_gt (2*A)
  have b : (1:ℝ) ≤ L := by linarith
  refine ⟨L,by exact_mod_cast b,?_⟩
  intro z s N hz n
  by_cases e : z = 1
  · subst z
    have eq : Nat.primesLE 1 = ∅ := by
      ext p
      simp only [Nat.mem_primesLE,notMem_empty,iff_false]
      exact fun ⟨m,hp⟩ => (by have := hp.two_le; omega)
    simp [sift,avoids,eq,volume]
    linarith
  have r := abs_le.mp (h z (by omega) L s N (by exact_mod_cast b) n)
  have u : A/(L:ℝ)^10 ≤ 1/2 := by
    rw [div_le_iff₀ (by positivity)]
    linarith [le_self_pow₀ b (by decide : (10:ℕ) ≠ 0)]
  have v := mul_le_mul_of_nonneg_right u (mul_nonneg (Nat.cast_nonneg (α := ℝ) N) (vol_pos z).le)
  unfold errorCap at r
  constructor <;> linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) N) (vol_pos z).le]

def recSum (t z : ℕ) := ∑ x ∈ sift t 0 z, 1/(x:ℝ)

theorem rec_lower (t z : ℕ) : volume t * recSum 0 z ≤ recSum t z := by
  induction t with
  | zero => simp [volume]
  | succ t ih =>
    by_cases pr : (t+1).Prime
    · have split : sift (t+1) 0 z = (sift t 0 z).filter fun x => ¬ (t+1) ∣ x := by
        ext x
        simp [sift,avoids,Nat.primesLE_succ,pr,and_comm,and_left_comm]
      have eq := sum_filter_add_sum_filter_not (sift t 0 z) (fun x => (t+1) ∣ x) (fun x => 1/(x:ℝ))
      rw [← split,sift_mul _ _ _ _ pr (by omega),sum_image (by
        intro i _ j _ e
        exact Nat.eq_of_mul_eq_mul_right pr.pos e)] at eq
      simp only [Nat.zero_div,zero_add,lengthQ,tsub_zero,Nat.cast_mul] at eq
      have sub : sift t 0 (z/(t+1)) ⊆ sift t 0 z := by
        intro x m
        simp only [sift,mem_filter,mem_Ioc,zero_add] at *
        exact ⟨⟨m.1.1,m.1.2.trans (Nat.div_le_self _ _)⟩,m.2⟩
      have l := sum_le_sum_of_subset_of_nonneg (f := fun x : ℕ => 1/(x:ℝ)) sub (fun _ _ _ => by positivity)
      have o : (1:ℝ)/↑(t+1:ℕ) ≤ 1 := div_le_self (by norm_num) (by exact_mod_cast (Nat.succ_pos t))
      have u := mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr o)
      rw [vol_step t pr]
      unfold recSum at *
      simp only [one_div,mul_inv_rev,← Finset.mul_sum] at eq l u ⊢
      linarith [mul_le_mul_of_nonneg_left l (by positivity : 0 ≤ (↑(t+1:ℕ):ℝ)⁻¹)]
    · simpa [volume,recSum,sift,avoids,Nat.primesLE_succ,pr] using ih



theorem rec_log (z : ℕ) : log ((z:ℝ)+1) ≤ recSum 0 z := by
  have eq (n : ℕ) : sift 0 0 n = Ioc 0 n := by simp [sift,avoids]
  unfold recSum
  simp only [eq]
  induction z with
  | zero => simp
  | succ z ih =>
    rw [sum_Ioc_succ_top (Nat.zero_le z),Nat.cast_succ]
    have a : 0 < (z:ℝ)+1 := by positivity
    have b := log_le_sub_one_of_pos (show 0 < ((z:ℝ)+1+1)/(z+1) by positivity)
    rw [log_div (by positivity) a.ne',add_div,div_self a.ne'] at b
    linarith

theorem vol_log (z : ℕ) (hz : 1 ≤ z) : volume z * log z ≤ 1 := by
  have sub : sift z 0 z ⊆ {1} := by
    intro x h
    obtain ⟨l,u⟩ := mem_filter.mp h
    obtain ⟨a,b⟩ := mem_Ioc.mp l
    rw [zero_add] at b
    rw [mem_singleton]
    by_contra ne
    obtain ⟨p,hp,d⟩ := Nat.exists_prime_and_dvd ne
    exact u p (Nat.mem_primesLE.mpr ⟨(Nat.le_of_dvd a d).trans b,hp⟩) d
  have t := sum_le_sum_of_subset_of_nonneg (f := fun x : ℕ => 1/(x:ℝ)) sub (fun _ _ _ => by positivity)
  refine (mul_le_mul_of_nonneg_left ((log_le_log (by positivity) (by linarith : (z:ℝ) ≤ z+1)).trans
    (rec_log z)) (vol_pos z).le).trans ((rec_lower z z).trans ?_)
  simpa [recSum] using t

end
end Erdos708.IntegralBound.Root
