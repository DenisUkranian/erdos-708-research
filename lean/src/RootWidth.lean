import SiftMain
import RootBalance
import Mathlib.Data.Nat.Choose.Factorization

/-!
# Localizing prime powers and bounding low-weight rows
-/

/-! ## Root Smooth -/

namespace Erdos708.IntegralBound.Root
open Finset Filter
noncomputable section

def smooth (t : ℕ) :=
  (Ioc 0 (t*t)).filter fun v => ∀ p ∈ v.primeFactors, p ≤ t

def freq (P : Finset ℕ) (z : ℕ → ℝ) := ∑ p ∈ P, z p / p

theorem smooth_size : ∀ᶠ t : ℕ in atTop, (t:ℝ)*t ≤ 100 * ((smooth t).card:ℝ) := by
  filter_upwards [harmonic_tail] with t h
  let U := Nat.primesLE (t*t) \ Nat.primesLE t
  let I := Ioc 0 (t*t)
  let B := fun p : ℕ => I.filter (fun v => p ∣ v)
  have sub : I ⊆ smooth t ∪ U.biUnion B := by
    intro v hv
    by_cases a : ∀ p ∈ v.primeFactors, p ≤ t
    · exact mem_union_left _ (mem_filter.mpr ⟨hv,a⟩)
    push Not at a
    obtain ⟨p,m,l⟩ := a
    obtain ⟨pr,dv,_⟩ := Nat.mem_primeFactors.mp m
    have hi := (Nat.le_of_dvd (mem_Ioc.mp hv).1 dv).trans (mem_Ioc.mp hv).2
    exact mem_union_right _ (mem_biUnion.mpr ⟨p,by simp [U,Nat.mem_primesLE,pr,hi,l.not_ge],
      mem_filter.mpr ⟨hv,dv⟩⟩)
  have a := (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left (card_biUnion_le) _))
  have cnt : (t:ℝ)*t ≤ (smooth t).card + ∑ p ∈ U, ((B p).card:ℝ) := by
    simp only [I,Nat.card_Ioc,Nat.sub_zero] at a
    exact_mod_cast a
  have bound : (∑ p ∈ U, ((B p).card:ℝ)) ≤ ((t:ℝ)*t) * (99/100) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left h (by positivity))
    rw [mul_sum]
    apply sum_le_sum
    intro p hp
    have pr := (Nat.mem_primesLE.mp (mem_sdiff.mp hp).1).2
    have e := Erdos708.IntervalLevelCover.countMultiples 0 (t*t) p pr.pos
    simp only [zero_add,Nat.zero_div,Nat.sub_zero] at e
    rw [show (B p).card = _ from e,mul_one_div]
    exact (le_div_iff₀ (by exact_mod_cast pr.pos : 0 < (p:ℝ))).mpr
      (by exact_mod_cast Nat.div_mul_le_self (t*t) p)
  linarith

theorem smooth_mass (t : ℕ) (P : Finset ℕ) (z : ℕ → ℝ)
    (pr : ∀ p ∈ P, Nat.Prime p) (nn : ∀ p ∈ P, 0 ≤ z p) :
    ∑ v ∈ smooth t, mass P z v ≤ 2 * ((t:ℝ)*t) * freq (P.filter (· ≤ t)) z := by
  let U := P.filter (· ≤ t)
  have sub : U ⊆ P := filter_subset _ _
  have restrict (v) (m : v ∈ smooth t) : mass P z v = mass U z v := by
    symm
    apply sum_subset sub
    intro p hp out
    have h := mem_filter.mp m
    have nd : ¬ p ∣ v := fun dv => out (mem_filter.mpr ⟨hp,h.2 p
      (Nat.mem_primeFactors.mpr ⟨pr p hp,dv,(mem_Ioc.mp h.1).1.ne'⟩)⟩)
    rw [Nat.factorization_eq_zero_of_not_dvd nd,Nat.cast_zero,mul_zero]
  have fact (n : ℕ) : ∏ v ∈ Ioc 0 n, v = n.factorial := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [show Ioc 0 (n+1) = insert (n+1) (Ioc 0 n) by ext; simp; omega,
        prod_insert (by simp),ih,Nat.factorial_succ]
  rw [sum_congr rfl restrict]
  have subI : smooth t ⊆ Ioc 0 (t*t) := filter_subset _ _
  apply le_trans (sum_le_sum_of_subset_of_nonneg (f := mass U z) subI (fun v _ _ => sum_nonneg fun p hp =>
    mul_nonneg (nn p (sub hp)) (by positivity)))
  rw [← mass_product _ U z (fun x => x) (fun _ h => (mem_Ioc.mp h).1),fact,freq,mul_sum]
  apply sum_le_sum
  intro p hp
  have q := pr p (sub hp)
  have l := (Nat.mul_le_mul_right (p-1) (Nat.factorization_factorial_le_div_pred q (t*t))).trans
    (Nat.div_mul_le_self _ _)
  have u : ((t*t).factorial.factorization p:ℝ)*p ≤ 2*((t:ℝ)*t) := by
    have a := Nat.mul_le_mul_left ((t*t).factorial.factorization p)
      (show p ≤ 2*(p-1) by have := q.two_le; omega)
    exact_mod_cast a.trans (by rw [← mul_assoc,mul_comm _ 2,mul_assoc];exact Nat.mul_le_mul_left 2 l)
  rw [← mul_div_assoc,le_div_iff₀ (by exact_mod_cast q.pos : 0 < (p:ℝ)),mul_assoc,mul_comm _ (z p)]
  exact mul_le_mul_of_nonneg_left u (nn p (sub hp))

end
end Erdos708.IntegralBound.Root

/-! ## Root Moments -/

namespace Erdos708.IntegralBound.Root
open Finset Erdos708.IntervalLevelCover
noncomputable section

def hits (M s a r : ℕ) := (Ioc s (s+M)).filter fun x => a*r ∣ x

theorem hit_bounds (M s a r : ℕ) (ap : 0 < a) (rp : 0 < r) (fit : r ≤ M/a) :
    ((M/a:ℕ):ℝ) / r / 2 ≤ (hits M s a r).card ∧
    ((hits M s a r).card:ℝ) ≤ 2 * ((M/a:ℕ):ℝ) / r := by
  have dp := Nat.mul_pos ap rp
  have cnt := countMultiples s M (a*r) dp
  have lo : M/(a*r) ≤ (hits M s a r).card := by
    rw [hits,cnt]
    have : s/(a*r) + M/(a*r) ≤ (s+M)/(a*r) := Nat.div_add_div_le_add_div
    omega
  have up : (hits M s a r).card ≤ M/(a*r)+1 := by
    rw [hits,cnt]
    have h : (s+M)/(a*r) < s/(a*r) + M/(a*r) + 2 := by
      rw [Nat.div_lt_iff_lt_mul dp,add_mul,add_mul,two_mul]
      have b := Nat.mod_add_div s (a*r)
      have c := Nat.mod_add_div M (a*r)
      rw [mul_comm (s/_),mul_comm (M/_)]
      have := Nat.mod_lt s dp
      have := Nat.mod_lt M dp
      omega
    have h0 : 0 ≤ M/(a*r) := Nat.zero_le _
    omega
  rw [← Nat.div_div_eq_div_mul] at lo up
  have one := Nat.div_pos fit rp
  have l : M/a ≤ (hits M s a r).card*r*2 := by
    have h := (Nat.div_lt_iff_lt_mul rp).mp (Nat.lt_succ_self (M/a/r))
    exact h.le.trans (by rw [mul_right_comm]; exact Nat.mul_le_mul_right r (by omega))
  have u : (hits M s a r).card*r ≤ 2*(M/a) :=
    (Nat.mul_le_mul_right r (show (hits M s a r).card ≤ 2*(M/a/r) by omega)).trans
      (by rw [mul_assoc]; exact Nat.mul_le_mul_left 2 (Nat.div_mul_le_self _ _))
  have pr : 0 < (r:ℝ) := by exact_mod_cast rp
  rw [div_le_iff₀ (by norm_num : (0:ℝ) < 2),div_le_iff₀ pr,le_div_iff₀ pr,mul_right_comm _ 2]
  exact_mod_cast And.intro l u

def term (a : ℕ) (w : ℕ → ℝ) (x r : ℕ) := if a*r ∣ x then w r else 0

private theorem truncated (U : Finset ℕ) (f : ℕ → ℝ) (h : ∀ r ∈ U, 0 ≤ f r ∧ f r ≤ 1) :
    (∑ r ∈ U, f r) - (∑ r ∈ U, ∑ q ∈ U.erase r, f r * f q) ≤
      min 1 (∑ r ∈ U, f r) := by
  let y := ∑ r ∈ U, f r
  have nn : 0 ≤ ∑ r ∈ U, ∑ q ∈ U.erase r, f r*f q :=
    sum_nonneg fun r hr => sum_nonneg fun q hq =>
      mul_nonneg (h r hr).1 (h q (mem_erase.mp hq).2).1
  refine le_min ?_ (sub_le_self _ nn)
  by_cases l : y ≤ 1
  · exact (sub_le_self _ nn).trans l
  have bound : y * (y-1) ≤ ∑ r ∈ U, ∑ q ∈ U.erase r, f r*f q := by
    conv_lhs => lhs; unfold y
    rw [sum_mul]
    apply sum_le_sum
    intro r hr
    rw [← mul_sum]
    apply mul_le_mul_of_nonneg_left _ (h r hr).1
    unfold y
    linarith [sum_erase_add U f hr,(h r hr).2]
  change y - _ ≤ 1
  nlinarith [sq_nonneg (y-1)]

theorem collision_bound (M s a t : ℕ) (U : Finset ℕ) (w : ℕ → ℝ)
    (ap : 0 < a) (fit : t*t ≤ M/a)
    (pr : ∀ r ∈ U, r.Prime ∧ r ≤ t) (unit : ∀ r ∈ U, 0 ≤ w r ∧ w r ≤ 1) :
    ((M/a:ℕ):ℝ) * freq U w / 2 - 2*((M/a:ℕ):ℝ)*freq U w*freq U w ≤
      ∑ x ∈ Ioc s (s+M), min 1 (∑ r ∈ U, term a w x r) := by
  let I := Ioc s (s+M)
  let N : ℝ := (M/a:ℕ)
  have low : N * freq U w / 2 ≤ ∑ x ∈ I, ∑ r ∈ U, term a w x r := by
    rw [sum_comm,freq,mul_sum,sum_div]
    apply sum_le_sum
    intro r hr
    obtain ⟨p,b⟩ := pr r hr
    have f := b.trans ((Nat.le_mul_of_pos_left _ (p.pos.trans_le b)).trans fit)
    have v := mul_le_mul_of_nonneg_right (hit_bounds M s a r ap p.pos f).1 (unit r hr).1
    unfold term
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    exact le_trans (by unfold N;apply le_of_eq;ring) v
  have high (r q) (hr : r ∈ U) (hq : q ∈ U.erase r) :
      ∑ x ∈ I, term a w x r * term a w x q ≤ 2*N*(w r / r)*(w q / q) := by
    obtain ⟨ne,m⟩ := mem_erase.mp hq
    obtain ⟨p,b⟩ := pr r hr
    obtain ⟨p',b'⟩ := pr q m
    have cnt := (hit_bounds M s a (r*q) ap (Nat.mul_pos p.pos p'.pos)
      ((Nat.mul_le_mul b b').trans fit)).2
    have nn := mul_nonneg (unit _ hr).1 (unit _ m).1
    have l (x) (_ : x ∈ I) : term a w x r * term a w x q ≤
        if a*(r*q) ∣ x then w r*w q else 0 := by
      unfold term
      by_cases both : a*r ∣ x ∧ a*q ∣ x
      · have v := (Nat.coprime_primes p p').mpr ne.symm
        obtain ⟨k,e⟩ := (dvd_mul_right a r).trans both.1
        rw [e] at both ⊢
        have d := v.mul_dvd_of_dvd_of_dvd (Nat.dvd_of_mul_dvd_mul_left ap both.1)
          (Nat.dvd_of_mul_dvd_mul_left ap both.2)
        rw [if_pos both.1,if_pos both.2,if_pos (Nat.mul_dvd_mul_left a d)]
      · split_ifs <;> simp_all only [zero_mul,mul_zero,le_refl,and_self,not_true_eq_false]
    apply (sum_le_sum l).trans
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    apply (mul_le_mul_of_nonneg_right cnt nn).trans
    unfold N
    push_cast
    exact le_of_eq (by ring)
  have pairs : (∑ x ∈ I, ∑ r ∈ U, ∑ q ∈ U.erase r, term a w x r * term a w x q) ≤
      2*N*freq U w*freq U w := by
    rw [sum_comm,freq,mul_sum (s := U) (a := 2*N),sum_mul]
    apply sum_le_sum
    intro r hr
    rw [sum_comm,mul_sum]
    apply (sum_le_sum (high r · hr ·)).trans
    exact sum_le_sum_of_subset_of_nonneg (erase_subset _ _)
      (fun q h _ => mul_nonneg (mul_nonneg (by unfold N;positivity)
        (div_nonneg (unit _ hr).1 (by positivity))) (div_nonneg (unit _ h).1 (by positivity)))
  apply (sub_le_sub low pairs).trans
  rw [← sum_sub_distrib]
  apply sum_le_sum
  intro x _
  apply truncated
  intro r hr
  unfold term
  split
  · exact unit r hr
  · exact ⟨le_rfl,zero_le_one⟩
end
end Erdos708.IntegralBound.Root

/-! ## Root Density -/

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

/-! ## Root Width -/

namespace Erdos708.IntegralBound.Root
open Finset Filter
noncomputable section

/-- No density hypothesis remains. The constants apply to all shifts. -/
theorem uniform_width :
    ∃ H : ℕ, ∀ (P : Finset ℕ) (z : ℕ → ℝ) (M s p j : ℕ),
      (∀ q ∈ P, Nat.Prime q) → (∀ q ∈ P, 0 ≤ z q ∧ z q ≤ 1) →
      p ∈ P → 1001/1000 < z p * j →
      ((M/p^j:ℕ):ℝ) ≤ H + 30000 * cost P z M s + 7200000 * extraLoss P z M := by
  obtain ⟨t0,h⟩ := eventually_atTop.mp (smooth_size.and (eventually_ge_atTop 3))
  refine ⟨9*(t0*t0),?_⟩
  intro P z M s p j pr unit m high
  let N := M/p^j
  let t := (N/9).sqrt
  have c : 0 ≤ cost P z M s := sum_nonneg fun _ _ => le_min zero_le_one (le_max_right _ _)
  have e := extra_nonneg P z M
  have pos : (0:ℝ) ≤ ↑(9*(t0*t0):ℕ) := by positivity
  by_cases small : N ≤ 9*(t0*t0)
  · exact (Nat.cast_le.mpr small).trans (by linarith)
  have lt : t0 ≤ t := Nat.le_sqrt.mpr ((Nat.le_div_iff_mul_le (by decide : 0 < 9)).mpr
    (by rw [mul_comm];omega))
  obtain ⟨sz,ht⟩ := h t lt
  have fit : 9*(t*t) ≤ N := by
    rw [mul_comm]
    exact (Nat.le_div_iff_mul_le (by decide : 0 < 9)).mp (Nat.sqrt_le _)
  rcases le_total (1/10000) (freq ((P.erase p).filter (· ≤ t)) z) with b|b
  · have a := freq_cost P z M s p j t pr unit m high (by change _ ≤ N;omega) b
    linarith
  have q := quiet_scaled P z M p j m (pr p m) unit (1/1000) (by norm_num)
    (by norm_num) (by linarith)
  have l := freq_quiet P z M p j t pr unit ht fit sz b
  have bound : N ≤ 36*(t*t) := by
    have ub : N/9 < (t+1)*(t+1) := Nat.lt_succ_sqrt _
    have a := Nat.mul_self_le_mul_self (show t+1 ≤ 2*t by omega)
    have b : (2*t)*(2*t) = 4*(t*t) := by ring
    omega
  have realBound : (N:ℝ) ≤ 36*((t:ℝ)*t) := by exact_mod_cast bound
  change (N:ℝ) ≤ _
  linarith

def errorSize (n M T : ℕ) := (deficit n:ℝ) + 2 + 3 * ((fringe T M).card:ℝ)

variable {C n M s T : ℕ} {A : Finset ℕ} {b : ℕ → ℕ} {z : ℕ → ℝ} {D : ℤ} {u : ℕ → ℕ}

theorem Data.remainders (a : Data n A M s T b z D u) (r : Record C n A M s)
    (hc : 600 ≤ C) (hm : 2401 ≤ M) :
    cost T.primeFactors z M s ≤ 6 * errorSize n M T ∧
    gap T.primeFactors z M s ≤ 3 * errorSize n M T ∧
    remainder T.primeFactors z M ≤ errorSize n M T ∧
    extraLoss T.primeFactors z M ≤ errorSize n M T := by
  have v := a.residual_bound r hc hm
  have h := a.balance r hm
  have cp := comparison _ z M s hm (fun _ m => (Nat.mem_primeFactors.mp m).1)
    (a.demand.bound r.bound) (fun p m => (a.prices.unit p m).2) a.prices.scaled
  have c : 0 ≤ cost T.primeFactors z M s := sum_nonneg fun _ _ => le_min zero_le_one (le_max_right _ _)
  have rem0 : 0 ≤ remainder T.primeFactors z M := sum_nonneg fun _ _ => le_max_right _ _
  have e := extra_nonneg T.primeFactors z M
  unfold allowance at h
  unfold errorSize
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

end
end Erdos708.IntegralBound.Root

/-! ## Root Lists -/

namespace Erdos708.IntegralBound.Root
open Finset
open scoped Classical
noncomputable section

/-- For a fixed site, the ordinary divisor class has label 1.
A second class can use one selected prime divisor of the site. -/
structure Windows where
  label : ℕ → ℕ
  select : ℕ → ℕ
  cut : ℕ → ℕ
  top : ℕ → ℕ
  J : ℕ

def band (w : Windows) (k x : ℕ) :=
  x.primeFactors.filter fun q => w.cut k < q ∧ q ≤ w.top k

def eligible (w : Windows) (d x : ℕ) : Prop :=
  let k := w.label d
  (k = 1 ∨ k = w.select x) ∧
    (band w k x).card ≤ w.J ∧
    ∃ a y : ℕ, d = k*a ∧ x = d*y ∧ a < (w.cut k + 1)^(w.J+1) ∧
      (∀ p ∈ a.primeFactors, p ≤ w.top k) ∧
      (∀ p ∈ y.primeFactors, w.cut k < p)

def sites (w : Windows) (M s d : ℕ) := (Ioc s (s+M)).filter (eligible w d)

private theorem encode (w : Windows) (d x k : ℕ) (xp : 0 < x)
    (e : eligible w d x) (l : w.label d = k) :
    ∃ a, d = k*a ∧ 0 < a ∧
      (∀ p ∈ band w k x, a.factorization p ≤ w.J) ∧
      ∀ p ∉ band w k x, a.factorization p =
        if p ≤ w.cut k then x.factorization p - k.factorization p else 0 := by
  subst k
  obtain ⟨_,_,a,y,h,r,sm,hi,lo⟩ := e
  have dp : 0 < d := Nat.pos_of_mul_pos_right (r ▸ xp : 0 < d*y)
  have yp := Nat.pos_of_mul_pos_left (r ▸ xp : 0 < d*y)
  have ap := Nat.pos_of_mul_pos_left (h ▸ dp : 0 < w.label d*a)
  have kp := Nat.pos_of_mul_pos_right (h ▸ dp : 0 < w.label d*a)
  refine ⟨a,h,ap,?_,?_⟩
  · intro p hp
    have m := (mem_filter.mp hp).2.1
    have fit := Nat.le_of_dvd ap (Nat.ordProj_dvd a p)
    by_contra! bad
    exact sm.not_ge ((Nat.pow_le_pow_left m (w.J+1)).trans
      ((Nat.pow_le_pow_right (by omega : 0 < p) bad).trans fit))
  · intro p out
    split
    · rename_i le
      have z : y.factorization p = 0 := by
        by_contra ne
        have t : p ∈ y.primeFactors := by rwa [← Nat.support_factorization,Finsupp.mem_support_iff]
        exact le.not_gt (lo p t)
      rw [r,Nat.factorization_mul dp.ne' yp.ne',Finsupp.add_apply,z,
        show d.factorization = (w.label d).factorization + a.factorization from
          (congrArg Nat.factorization h).trans (Nat.factorization_mul kp.ne' ap.ne'),Finsupp.add_apply]
      omega
    · rename_i gt
      by_contra ne
      have t : p ∈ a.primeFactors := by rwa [← Nat.support_factorization,Finsupp.mem_support_iff]
      obtain ⟨pr,dv,_⟩ := Nat.mem_primeFactors.mp t
      have dx : a ∣ x := by rw [r]; exact (show a ∣ d from h.symm ▸ dvd_mul_left _ _).trans (dvd_mul_right _ _)
      exact out (mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨pr,dv.trans dx,xp.ne'⟩,lt_of_not_ge gt,hi p t⟩)

theorem class_bound (w : Windows) (x k : ℕ) (xp : 0 < x) (S : Finset ℕ)
    (ok : ∀ d ∈ S, eligible w d x ∧ w.label d = k) :
    S.card ≤ (w.J+1)^w.J := by
  by_cases empty : S.Nonempty
  case neg => simp [not_nonempty_iff_eq_empty.mp empty]
  obtain ⟨d,hd⟩ := empty
  have bound : (band w k x).card ≤ w.J := by
    rw [← (ok d hd).2]
    exact (ok d hd).1.2.1
  let B := band w k x
  choose a ha using fun i : S => encode w i x k xp (ok i i.2).1 (ok i i.2).2
  let f : S → B → Fin (w.J+1) := fun i p =>
    ⟨(a i).factorization p,Nat.lt_succ_of_le ((ha i).2.2.1 p p.2)⟩
  have inj : Function.Injective f := by
    intro i j h
    have eq : a i = a j := by
      apply Nat.eq_of_factorization_eq (ha i).2.1.ne' (ha j).2.1.ne'
      intro p
      by_cases hp : p ∈ B
      · exact congrArg Fin.val (congrFun h ⟨p,hp⟩)
      · rw [(ha i).2.2.2 p hp,(ha j).2.2.2 p hp]
    exact Subtype.ext ((ha i).1.trans ((congrArg (k * ·) eq).trans (ha j).1.symm))
  have cnt := Fintype.card_le_of_injective f inj
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_coe,Fintype.card_coe] at cnt
  exact cnt.trans (Nat.pow_le_pow_right (by omega) bound)

def width (w : Windows) := 2 * (w.J+1)^w.J

theorem overlap_bound (w : Windows) (M s x : ℕ) (hx : x ∈ Ioc s (s+M)) :
    ((cofactors M).filter fun d => x ∈ sites w M s d).card ≤ width w := by
  let S := (cofactors M).filter fun d => x ∈ sites w M s d
  let F := fun k => S.filter fun d => w.label d = k
  have ok (d) (m : d ∈ S) := (mem_filter.mp (mem_filter.mp m).2).2
  have b (k) := class_bound w x k ((Nat.zero_le s).trans_lt (mem_Ioc.mp hx).1) (F k)
    (fun d m => ⟨ok d (mem_filter.mp m).1,(mem_filter.mp m).2⟩)
  have sub : S ⊆ F 1 ∪ F (w.select x) := by
    intro d m
    rcases (ok d m).1 with h|h
    · exact mem_union_left _ (mem_filter.mpr ⟨m,h⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨m,h⟩)
  unfold width
  rw [two_mul]
  exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add (b _) (b _)))

def Abundant (w : Windows) (P : Finset ℕ) (z : ℕ → ℝ) (M s K : ℕ) :=
  ∀ d ∈ cofactors M, 1 < hotCapped P z d → (fiber P M d).card ≤ K * (sites w M s d).card

theorem build_lists {w : Windows} {P : Finset ℕ} {z : ℕ → ℝ} {M s K : ℕ}
    (many : Abundant w P z M s K) :
    Lists P z M s (max K (width w)) (sites w M s) := by
  constructor
  · intro d _ x hx
    obtain ⟨i,_,_,a,y,_,h,_⟩ := mem_filter.mp hx
    exact ⟨i,y,h⟩
  · intro d m l
    exact (many d m l).trans (Nat.mul_le_mul_right _ (le_max_left _ _))
  · intro x hx
    exact (overlap_bound w M s x hx).trans (le_max_right _ _)

end
end Erdos708.IntegralBound.Root

/-! ## Root Small -/

namespace Erdos708.IntegralBound.Root
open Finset Filter
noncomputable section

def Local (P : Finset ℕ) (z : ℕ → ℝ) (M k : ℕ) :=
  ∀ p ∈ P, ∀ j : ℕ, 1001/1000 < z p * j → M/p^j ≤ k

theorem cap_small (P : Finset ℕ) (z : ℕ → ℝ) (M s d : ℕ)
    (nn : ∀ p ∈ P, 0 ≤ z p) (dp : 0 < d) :
    ((M/d:ℕ):ℝ) * layer (hotCapped P z d) ≤ cost P z M s := by
  let I := Ioc s (s+M)
  let B := I.filter fun x => d ∣ x
  have h := Erdos708.ForcedMultiples.forced_divisor_count s M d dp B
    (fun x hx h => mem_filter.mpr ⟨hx,h⟩)
  apply (mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr h)
    (show 0 ≤ layer (hotCapped P z d) from le_min zero_le_one (le_max_right _ _))).trans
  rw [← nsmul_eq_mul,← sum_const]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (f := fun x => layer (hotCapped P z x))
    (show B ⊆ I from filter_subset _ _) (fun _ _ _ => le_min zero_le_one (le_max_right _ _)))
  apply sum_le_sum
  intro x m
  obtain ⟨i,v⟩ := mem_filter.mp m
  have a := hotCapped_mono P z nn d x dp ((Nat.zero_le s).trans_lt (mem_Ioc.mp i).1) v
  exact min_le_min le_rfl (max_le_max (sub_le_sub a le_rfl) le_rfl)

theorem small_mass_bound (P : Finset ℕ) (z : ℕ → ℝ) (M s k d : ℕ)
    (pr : ∀ p ∈ P, Nat.Prime p) (nn : ∀ p ∈ P, 0 ≤ z p) (loc : Local P z M k) (dp : 0 < d) (sm : d*d ≤ M)
    (le : k < M.sqrt) (cheap : 1000 * cost P z M s ≤ (M.sqrt:ℝ)) :
    mass P z d ≤ 1.01 := by
  have h : M.sqrt ≤ M/d := by
    apply (Nat.le_div_iff_mul_le dp).mpr
    exact (Nat.mul_le_mul_left _ (Nat.le_sqrt.mpr sm)).trans (Nat.sqrt_le M)
  have bound : mass P z d ≤ 1.001 * hotCapped P z d := by
    unfold mass hotCapped
    rw [mul_sum]
    apply sum_le_sum
    intro p m
    have up : z p * (d.factorization p:ℝ) ≤ 1001/1000 := by
      by_contra! high
      have b := loc p m _ high
      have f := Nat.le_of_dvd dp (Nat.ordProj_dvd d p)
      have := (Nat.div_le_div_left f (pow_pos (pr p m).pos _ : 0 < p^d.factorization p) : M/d ≤ M/p^d.factorization p)
      omega
    rw [mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 1.001)]
    have zero := mul_nonneg (nn p m) (Nat.cast_nonneg (α := ℝ) (d.factorization p))
    exact le_min (by linarith) (by linarith)
  have w := cap_small P z M s d nn dp
  have c := Nat.cast_le (α := ℝ) |>.mpr h
  have pos : (0:ℝ) < ((M/d:ℕ):ℝ) := by exact_mod_cast (show 0 < M/d by omega)
  have a : layer (hotCapped P z d) ≤ 1/1000 :=
    le_of_mul_le_mul_left (by linarith) pos
  rcases min_le_iff.mp a with a|a
  · norm_num at a
  · linarith [le_trans (le_max_left _ _) a]

theorem mass_power (P : Finset ℕ) (z : ℕ → ℝ) (d j : ℕ) (dp : 0 < d) :
    mass P z (d^j) = j * mass P z d := by
  induction j with
  | zero => simp [mass]
  | succ j ih =>
    rw [pow_succ,mass_mul P z (pow_pos dp j).ne' dp.ne',ih]
    push_cast
    ring
end
end Erdos708.IntegralBound.Root

/-! ## Root Shares -/

namespace Erdos708.IntegralBound.Root
open Finset
noncomputable section

def charge (M T : ℕ) (D : ℤ) (u : ℕ → ℕ) (p : ℕ) :=
  (residual D (ledgerEntry M D (primesOf T) u p):ℝ) / D

def middle (T B : ℕ) := T.primeFactors.filter fun p => 2 ≤ T.factorization p ∧ T.factorization p < B

def share (M T : ℕ) (D : ℤ) (u : ℕ → ℕ) (p : ℕ) :=
  charge M T D u p / T.factorization p

variable {C n M s T : ℕ} {A : Finset ℕ} {b : ℕ → ℕ} {z : ℕ → ℝ} {D : ℤ} {u : ℕ → ℕ}

theorem Data.up (a : Data n A M s T b z D u) (p : ℕ) (m : p ∈ primesOf T) : (u p:ℤ) ≤ D := by
  have h := mem_toList.mp m
  have l : (u p:ℝ) ≤ D := by
    rw [← a.scale p h]
    exact mul_le_of_le_one_right (by exact_mod_cast a.pos.le) (a.prices.unit p h).2
  exact_mod_cast l

theorem Data.charge_le (a : Data n A M s T b z D u) (p : ℕ) (m : p ∈ T.primeFactors) :
    charge M T D u p ≤ 1 - z p := by
  let e := ledgerEntry M D (primesOf T) u p
  have g : good D e := actual_good a.up e (List.mem_map_of_mem (mem_toList.mpr m))
  have l : residual D e ≤ D - (u p:ℤ) := by
    change _ ≤ D - e.z
    unfold good at g
    unfold residual fee
    omega
  apply (div_le_iff₀ (by exact_mod_cast a.pos : 0 < (D:ℝ))).mpr
  rw [mul_comm,mul_sub,mul_one,a.scale p m]
  exact_mod_cast l

theorem Data.charge_row (a : Data n A M s T b z D u) (p x : ℕ)
    (m : p ∈ T.primeFactors) (dv : p ∣ x) (xp : 0 < x) (fit : x ≤ M) (dx : x ∣ T) :
    charge M T D u p ≤ max (2 - mass T.primeFactors z x) 0 := by
  let e := ledgerEntry M D (primesOf T) u p
  let c := fun q => (residual D (ledgerEntry M D (primesOf T) u q)).toNat
  have h : LedgerBounds M D (entries M D (primesOf T) u) u c (fun _ => 1) :=
    actual_ledger c _ T.primeFactors.nodup_toList
      (fun q l => (Nat.mem_primeFactors.mp (mem_toList.mp l)).1) a.up (by
        intro q _
        rw [one_mul]
        exact Int.toNat_of_nonneg (le_max_right _ _))
  have mem : e ∈ entries M D (primesOf T) u := List.mem_map_of_mem (mem_toList.mpr m)
  have g := actual_good a.up e mem
  obtain ⟨y,rfl⟩ := dv
  have yp := Nat.pos_of_mul_pos_left xp
  have sub : y.primeFactorsList ⊆ primesOf T := by
    intro q hq
    obtain ⟨pr,d⟩ := (Nat.mem_primeFactorsList yp.ne').mp hq
    exact mem_toList.mpr (Nat.mem_primeFactors.mpr ⟨pr,d.trans ((dvd_mul_left _ _).trans dx),a.demand.pos.ne'⟩)
  obtain ⟨V,h1,h2⟩ := h.cofactor e mem y.primeFactorsList (by rw [entry_labels];exact sub)
    (by rw [factor_prod y yp]; exact fit)
  have q := residual_test D _ V e g h1 h2
  have t := (Int.cast_le (R := ℝ)).mpr q
  have dp : 0 < (D:ℝ) := by exact_mod_cast a.pos
  have pr := (Nat.mem_primeFactors.mp m).1
  apply (div_le_iff₀ dp).mpr
  rw [mass_mul _ _ pr.ne_zero yp.ne',prime_mass _ _ pr,if_pos m,mul_comm,
    mul_max_of_nonneg _ _ dp.le,mul_sub,mul_add,mul_zero,a.scale p m,mul_comm (D:ℝ) 2]
  simp only [Int.cast_max,Int.cast_mul,Int.cast_ofNat,Int.cast_zero,Int.cast_sub,
    Int.cast_natCast, factor_price T.primeFactors y sub u z D a.scale] at t
  change (residual D e:ℝ) ≤ max (2*D - (e.z:ℝ) - _) 0 at t
  rw [← sub_sub]
  exact t

theorem Data.half (a : Data n A M s T b z D u) {B p : ℕ} (m : p ∈ middle T B) :
    2 * share M T D u p ≤ charge M T D u p := by
  have l : (2:ℝ) ≤ T.factorization p := by exact_mod_cast (mem_filter.mp m).2.1
  have nn : 0 ≤ charge M T D u p := by
    have dp : 0 < (D:ℝ) := by exact_mod_cast a.pos
    unfold charge
    apply div_nonneg _ dp.le
    exact_mod_cast (show 0 ≤ residual D (ledgerEntry M D (primesOf T) u p) from le_max_right _ _)
  rw [share,← mul_div_assoc,div_le_iff₀ (by linarith : (0:ℝ) < T.factorization p),mul_comm 2]
  exact mul_le_mul_of_nonneg_left l nn

end
end Erdos708.IntegralBound.Root

/-! ## Root Middle -/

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

/-! ## Root Ends -/

namespace Erdos708.IntegralBound.Root
open Finset Filter
noncomputable section

variable {C n M s T : ℕ} {A : Finset ℕ} {b : ℕ → ℕ} {z : ℕ → ℝ} {D : ℤ} {u : ℕ → ℕ}

theorem Data.private_le (a : Data n A M s T b z D u) (r : Record C n A M s)
    (hc : 1 ≤ C) (p : ℕ) (hp : p ∈ T.primeFactors) (e : T.factorization p = 1) :
    p ≤ 2*n := by
  obtain ⟨pr,dv,_⟩ := Nat.mem_primeFactors.mp hp
  have pos (x) (m : x ∈ A) := Nat.pos_of_dvd_of_pos (a.alloc.divides x m)
    ((show 0 < 2 by decide).trans_le (r.bound x m).1)
  have ex : ∃ x ∈ A, p ∣ b x := by
    by_contra! no
    have eq := e
    rw [← a.alloc.total,Nat.factorization_prod (fun x h => (pos x h).ne'),
      Finsupp.finsetSum_apply,sum_eq_zero (fun x m => Nat.factorization_eq_zero_of_not_dvd (no x m))] at eq
    omega
  obtain ⟨x,m,dd⟩ := ex
  obtain ⟨d,eq⟩ := dd
  let R := ∏ i ∈ A.erase x, b i
  have prod : p*d*R = T := by rw [← eq]; exact (mul_prod_erase A b m).trans a.alloc.total
  have rest : R ∣ ∏ i ∈ A.erase x, i :=
    Finset.prod_dvd_prod_of_dvd _ _ (fun i hi => a.alloc.divides i (mem_erase.mp hi).2)
  have rp : 0 < R := prod_pos fun i hi => pos i (mem_erase.mp hi).2
  have priv : ¬ p ∣ R := by
    intro v
    have pd : 0 < p*d := eq ▸ pos x m
    have l : 1 ≤ R.factorization p := (pr.pow_dvd_iff_le_factorization rp.ne').mp
      (by simpa using v : p^1 ∣ R)
    have l' : 1 ≤ (p*d).factorization p := (pr.pow_dvd_iff_le_factorization pd.ne').mp
      (by simp : p^1 ∣ p*d)
    rw [← prod,Nat.factorization_mul pd.ne' rp.ne',Finsupp.add_apply] at e
    omega
  apply r.private_bound hc x p d R m pr (by rw [← eq];exact a.alloc.divides x m) rest priv
  intro X i l h
  rw [prod] at h
  exact l.not_ge (a.demand.lower _ i h)

theorem rare_private : ∀ᶠ n : ℕ in atTop, 1000 * (Nat.primesLE (2*n)).card ≤ n := by
  have tl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have h := Chebyshev.eventually_primeCounting_le (show (0:ℝ) < 1 by norm_num)
  have t : Tendsto (fun n : ℕ => ((2*n:ℕ):ℝ)) atTop atTop :=
    tendsto_atTop_mono (f := fun n : ℕ => (n:ℝ)) (fun n => Nat.cast_le.mpr (by omega))
      tendsto_natCast_atTop_atTop
  filter_upwards [t.eventually h,tl.eventually (eventually_ge_atTop 10000),
    eventually_ge_atTop 1] with n a l npos
  change 10000 ≤ Real.log (n:ℝ) at l
  rw [Nat.floor_natCast] at a
  have ll := Real.log_le_log (by positivity : 0 < (n:ℝ))
    (Nat.cast_le.mpr (by omega : n ≤ 2*n))
  have high := l.trans ll
  have b := (le_div_iff₀ (by linarith : 0 < Real.log ((2*n:ℕ):ℝ))).mp a
  have low := mul_le_mul_of_nonneg_left high
    (Nat.cast_nonneg (α := ℝ) (Nat.primeCounting (2*n)))
  have u := mul_le_mul_of_nonneg_right (Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4))
    (Nat.cast_nonneg (α := ℝ) (2*n))
  push_cast at b low u
  rw [Nat.primesLE_card_eq_primeCounting]
  have e : 1000 * ((Nat.primeCounting (2*n)):ℝ) ≤ n := by linarith
  exact_mod_cast e

def frequent (T B : ℕ) := T.primeFactors.filter fun p => B ≤ T.factorization p

set_option exponentiation.threshold 5000 in
theorem frequent_threshold : ∃ B : ℕ, 2 ≤ B ∧ ∀ E p M : ℕ,
    B ≤ E → 2 ≤ p → 1 < M → M^19 < E^40 * p^38 → M^1000 ≤ p^E := by
  have t := tendsto_pow_const_div_const_pow_of_one_lt 4240 (by norm_num : (1:ℝ) < 2)
  obtain ⟨B,h⟩ := eventually_atTop.mp (t.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1)))
  refine ⟨max B 4028,by omega,?_⟩
  intro E p M l hp hm pow
  have a : (E:ℝ)^4240 / 2^E < 1 := h E (by omega)
  have b : E^4240 ≤ 2^E := by exact_mod_cast ((div_lt_one (by positivity)).mp a).le
  have c := b.trans (Nat.pow_le_pow_left hp E)
  by_contra! bad
  have v := Nat.pow_lt_pow_left bad (show 2 ≠ 0 by decide)
  apply v.not_ge
  calc
    _ ≤ (M^19)^106 := by rw [← pow_mul,← pow_mul]; exact Nat.pow_le_pow_right (by exact Nat.zero_lt_of_lt hm) (by decide)
    _ ≤ (E^40*p^38)^106 := Nat.pow_le_pow_left pow.le _
    _ ≤ p^E*p^E := by
      rw [mul_pow,← pow_mul,← pow_mul]
      exact Nat.mul_le_mul c (Nat.pow_le_pow_right (by omega) (by omega))
    _ = _ := (sq _).symm

theorem Data.frequent_le (a : Data n A M s T b z D u) (r : Record C n A M s)
    (hc : 600 ≤ C) {B : ℕ} (hb : 2 ≤ B)
    (power : ∀ E p M : ℕ, B ≤ E → 2 ≤ p → 1 < M → M^19 < E^40 * p^38 → M^1000 ≤ p^E) :
    1000 * (frequent T B).card ≤ n := by
  have mp : 1 < M := (r.bound M r.top).1
  have prod : (∏ p ∈ T.primeFactors, p^T.factorization p) = T :=
    Nat.prod_factorization_pow_eq_self a.demand.pos.ne'
  apply (Nat.pow_le_pow_iff_right mp).mp
  rw [pow_mul,← prod_const]
  calc
    _ ≤ ∏ p ∈ frequent T B, p^T.factorization p := by
      apply prod_le_prod (fun _ _ => Nat.zero_le _)
      intro p hp
      obtain ⟨m,h⟩ := mem_filter.mp hp
      exact power _ _ _ h (Nat.prime_of_mem_primeFactors m).two_le mp
        (a.demand.exponent r hc p m (Or.inl (hb.trans h)))
    _ ≤ ∏ p ∈ T.primeFactors, p^T.factorization p := by
      apply Nat.le_of_dvd (by rw [prod]; exact a.demand.pos)
      exact prod_dvd_prod_of_subset _ _ _ (filter_subset _ _)
    _ ≤ ∏ x ∈ A, x := by
      rw [prod]
      exact Nat.le_of_dvd (prod_pos fun x m => (show 0 < 2 by decide).trans_le (r.bound x m).1)
        a.demand.divides
    _ ≤ _ := by
      rw [← r.size,← prod_const]
      exact prod_le_prod (fun _ _ => Nat.zero_le _) (fun x m => (r.bound x m).2)
end
end Erdos708.IntegralBound.Root

/-! ## Root Allowance -/

namespace Erdos708.IntegralBound.Root
open Finset Filter
noncomputable section

variable {C n M s T : ℕ} {A : Finset ℕ} {b : ℕ → ℕ} {z : ℕ → ℝ} {D : ℤ} {u : ℕ → ℕ}

theorem Data.split_ends (a : Data n A M s T b z D u) (r : Record C n A M s)
    (hc : 600 ≤ C) (B : ℕ) :
    (remaining T.primeFactors M D u:ℝ)/D ≤ (∑ p ∈ middle T B, charge M T D u p) +
      ((Nat.primesLE (2*n)).card:ℝ) + (frequent T B).card := by
  have eq : (remaining T.primeFactors M D u:ℝ)/D = ∑ p ∈ T.primeFactors, charge M T D u p := by
    unfold remaining entries
    rw [List.map_map,← List.sum_toFinset _ T.primeFactors.nodup_toList,
      toList_toFinset,Int.cast_sum,sum_div]
    rfl
  let U := T.primeFactors \ middle T B
  have sub : U ⊆ Nat.primesLE (2*n) ∪ frequent T B := by
    intro p m
    obtain ⟨hp,ne⟩ := mem_sdiff.mp m
    obtain ⟨pr,dv,_⟩ := Nat.mem_primeFactors.mp hp
    have l : 1 ≤ T.factorization p := (pr.pow_dvd_iff_le_factorization a.demand.pos.ne').mp
      (by simpa using dv : p^1 ∣ T)
    by_cases big : B ≤ T.factorization p
    · exact mem_union_right _ (mem_filter.mpr ⟨hp,big⟩)
    have e : T.factorization p = 1 := by
      by_contra no
      exact ne (mem_filter.mpr ⟨hp,by omega,by omega⟩)
    exact mem_union_left _ (Nat.mem_primesLE.mpr ⟨a.private_le r (by omega) p hp e,pr⟩)
  have h : (∑ p ∈ U, charge M T D u p) ≤ ∑ _p ∈ U, (1:ℝ) := by
    apply sum_le_sum
    intro p m
    have hp := (mem_sdiff.mp m).1
    exact (a.charge_le p hp).trans (sub_le_self _ (a.prices.unit p hp).1)
  have cnt := Nat.cast_le (α := ℝ) |>.mpr ((card_le_card sub).trans (card_union_le _ _))
  rw [Nat.cast_add] at cnt
  rw [sum_const,nsmul_eq_mul,mul_one] at h
  rw [eq,← sum_sdiff (show middle T B ⊆ T.primeFactors from filter_subset _ _)]
  unfold U at *
  linarith

theorem Record.deficit_small (r : Record C n A M s) (hc : 3000 ≤ C) :
    1000*((deficit n:ℝ)+2) ≤ n := by
  have l := Nat.le_sqrt.mpr (by rw [← sq]; exact r.fails.le : C * deficit n * (C * deficit n) ≤ n)
  have h := (Nat.mul_le_mul_right (deficit n) hc).trans (l.trans (Nat.sqrt_le_self n))
  have := deficit_pos n r.pos
  exact_mod_cast (show 1000*(deficit n + 2) ≤ n by omega)

theorem allowance_small :
    ∀ᶠ C : ℕ in atTop, ∀ n A M s T b z D u k,
      Record C n A M s → Data n A M s T b z D u →
      Local T.primeFactors z M k → k < M.sqrt →
      1000 * cost T.primeFactors z M s ≤ (M.sqrt:ℝ) →
      40 * allowance n M T D u ≤ (n:ℝ) := by
  obtain ⟨B,hb,pow⟩ := frequent_threshold
  obtain ⟨N,hN⟩ := eventually_atTop.mp rare_private
  filter_upwards [eventually_ge_atTop 3000,eventually_ge_atTop N,
    eventually_ge_atTop ((B^40)^200 * (B^40)^200)] with C hc cN cB
  intro n A M s T b z D u k r a loc le cheap
  have cn : C ≤ n := (Nat.le_self_pow (by decide : 2 ≠ 0) C).trans r.big.le
  have sub : A ⊆ Ioc 0 M := fun x m => mem_Ioc.mpr
    ⟨(show 0 < 2 by decide).trans_le (r.bound x m).1,(r.bound x m).2⟩
  have nm := card_le_card sub
  rw [r.size,Nat.card_Ioc,Nat.sub_zero] at nm
  have hm : 2401 ≤ M := by omega
  have size := cB.trans (cn.trans nm)
  have tiny (x : ℕ) (xp : 0 < x) (sm : x ≤ B^40) : mass T.primeFactors z x ≤ 1/100 := by
    have f := (Nat.mul_self_le_mul_self (Nat.pow_le_pow_left sm 200)).trans size
    have h := small_mass_bound _ z M s k (x^200) (fun _ h => (Nat.mem_primeFactors.mp h).1)
      (fun p h => (a.prices.unit p h).1) loc (pow_pos xp 200) f le cheap
    rw [mass_power _ _ _ _ xp] at h
    push_cast at h
    linarith
  have h := a.middle_total r (by omega) B size hb tiny
  have high := Nat.cast_le (α := ℝ) |>.mpr (a.frequent_le r (by omega) hb pow)
  have priv := Nat.cast_le (α := ℝ) |>.mpr (hN n (cN.trans cn))
  push_cast at high priv
  have bal := a.balance r hm
  have cp := comparison _ z M s hm (fun _ m => (Nat.mem_primeFactors.mp m).1)
    (a.demand.bound r.bound) (fun p m => (a.prices.unit p m).2) a.prices.scaled
  have c : 0 ≤ cost T.primeFactors z M s := sum_nonneg fun _ _ => le_min zero_le_one (le_max_right _ _)
  have rem0 : 0 ≤ remainder T.primeFactors z M := sum_nonneg fun _ _ => le_max_right _ _
  have e := extra_nonneg T.primeFactors z M
  have ends := a.split_ends r (by omega) B
  unfold allowance at bal ⊢
  linarith [r.deficit_small hc,Nat.cast_nonneg (α := ℝ) n]

end
end Erdos708.IntegralBound.Root
