import RootSmooth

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
