import RootMiddle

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
