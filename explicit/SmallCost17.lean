import Near17
import ShareRho17

/-! # Cost of a single row containing a small singleton -/
namespace Erdos708.IntegralBound.Explicit
open Finset Root Real Erdos708.Endgame17
noncomputable section

private theorem omega_five {k : ℕ} (hk : 0 < k) {r : ℝ} (hr : 0 < r)
    (hs : (24/25:ℝ)*k ≤ r) :
    (k.primeFactors.card:ℝ) ≤ 2 + log (r/(6*(24/25))) / log 5 := by
  let S := k.primeFactors
  have gift (p : ℕ) (c : ℝ) (hc : 1 ≤ c) :
      ∏ i ∈ S,(if i = p then c else 1) ≤ c := by
    rw [prod_ite_eq']
    split <;> first | exact le_rfl | exact hc
  have cost' : (6:ℝ)*5^S.card ≤ 25*k := by
    have cost : (5:ℝ)^S.card ≤ ∏ i ∈ S, ((if i = 2 then (5:ℝ)/2 else 1) *
        (if i = 3 then (5:ℝ)/3 else 1) * (i:ℝ)) := by
      rw [← prod_const]
      apply prod_le_prod (by intros; norm_num)
      intro i hi
      have pp := Nat.prime_of_mem_primeFactors hi
      have t := pp.two_le
      have nn : i ≠ 4 := by rintro rfl; exact (by decide : ¬Nat.Prime 4) pp
      split_ifs with i2 i3
      · omega
      · norm_num [i2]
      · norm_num [show i = 3 by omega]
      · simp; exact_mod_cast (show 5 ≤ i by omega)
    rw [prod_mul_distrib,prod_mul_distrib] at cost
    have bound : ∏ i ∈ S, (i:ℝ) ≤ (k:ℝ) := by
      rw [← Nat.cast_prod]
      exact_mod_cast Nat.le_of_dvd hk (Nat.prod_primeFactors_dvd k)
    have m := mul_le_mul (gift 2 (5/2) (by norm_num)) (gift 3 (5/3) (by norm_num))
      (prod_nonneg (by intros; split <;> norm_num)) (by norm_num)
    have c := mul_le_mul m bound (by positivity) (by norm_num)
    linarith only [c,cost]
  have lp := log_pos (by norm_num : (1:ℝ) < 5)
  have le : (5:ℝ)^S.card ≤ 5^2 * (r/(6*(24/25))) := by field_simp; linarith
  have h := log_le_log (by positivity) le
  rw [log_mul (by positivity) (by positivity),log_pow,log_pow] at h
  norm_num only [Nat.cast_ofNat] at h
  change (S.card:ℝ) ≤ _
  rw [add_comm,← sub_le_iff_le_add,le_div_iff₀ lp]
  norm_num
  linarith

variable {n M s T p : ℕ} {A : Finset ℕ} {b : ℕ → ℕ} {z : ℕ → ℝ} {D : ℤ} {u : ℕ → ℕ}

private theorem need_rho {k : ℕ} (_hk : 0 < k) (pp : 0 < p)
    (h : ∀ q ∈ k.primeFactors, p*k.factorization q < T.factorization q) :
    rho T k ≤ k.primeFactors.card / (p:ℝ) := by
  have pr : 0 < (p:ℝ) := by exact_mod_cast pp
  apply (le_div_iff₀ pr).mpr
  let S := T.primeFactors.filter (fun q => q ∈ k.primeFactors)
  have sub : S ⊆ k.primeFactors := fun _ h' => (mem_filter.mp h').2
  unfold rho mass
  rw [sum_mul]
  calc
    _ = ∑ q ∈ S, (1/(T.factorization q:ℝ) * k.factorization q)*p := by
      symm
      apply sum_subset (filter_subset _ _)
      intro q hq hn
      have hv : k.factorization q = 0 := by
        by_contra v
        exact hn (mem_filter.mpr ⟨hq,by rw [← Nat.support_factorization]; exact Finsupp.mem_support_iff.mpr v⟩)
      simp [hv]
    _ ≤ ∑ _q ∈ S,(1:ℝ) := by
      apply sum_le_sum
      intro q hq
      have e : (p:ℝ)*k.factorization q < T.factorization q := by exact_mod_cast h q (sub hq)
      have ht : 0 < (T.factorization q:ℝ) := lt_of_le_of_lt (by positivity) e
      field_simp
      linarith
    _ ≤ _ := by simpa using (show (S.card:ℝ) ≤ k.primeFactors.card by exact_mod_cast card_le_card sub)

def lossLimit (n M : ℕ) : ℝ :=
  let r := √(M:ℝ)
  (2+log (r/(6*(24/25)))/log 5)/((24/25)*r) + ((g n:ℝ)-1)/((24/25)^2*r^2)

private theorem loss_calc {p k v : ℕ} {r m : ℝ}
    (hr : 0 < r) (hk : 0 < k) (hv : 0 < v)
    (large : (24/25:ℝ)*r < p)
    (fit : (p:ℝ)*(k*v) ≤ r^2)
    (small : (p:ℝ)*v < m)
    (lower : ∀ q ∈ k.primeFactors, p*k.factorization q < T.factorization q)
    (linear : rho T v ≤ v / ((24/25)*r)) :
    rho T k + rho T v ≤ (2+log (r/(6*(24/25)))/log 5)/((24/25)*r) +
      m/((24/25)^2*r^2) := by
  have strong := mul_le_mul_of_nonneg_right large.le (Nat.cast_nonneg (α := ℝ) k)
  have one : (1:ℝ) ≤ v := by exact_mod_cast hv
  have bound : (24/25:ℝ)*k ≤ r := by
    apply le_of_mul_le_mul_left _ hr
    linarith only [strong,fit,mul_le_mul_of_nonneg_left one
      (show 0 ≤ (p:ℝ)*k by positivity)]
  have pos : (0:ℝ) < p := lt_trans (by positivity) large
  apply add_le_add
  · exact (need_rho hk (by exact_mod_cast pos) lower).trans
      (div_le_div₀
        (le_trans (by positivity) (omega_five hk hr bound)) (omega_five hk hr bound) (by positivity) large.le)
  · apply linear.trans
    field_simp
    linarith only [small,mul_le_mul_of_nonneg_right large.le (Nat.cast_nonneg (α := ℝ) v)]

theorem small_cost (r : Obstruction n A M s) (a : Data n A M s T b z D u)
    (hm : 2304 ≤ M)
    (hmult : ∀ q ∈ T.primeFactors, (24/25:ℝ) * √(M:ℝ) < (q:ℝ)*T.factorization q)
    (linear : ∀ v : ℕ, 0 < v → rho T v ≤ v / ((24/25)*√(M:ℝ)))
    (i : ℕ) (hi : i ∈ A) (q : ℕ) (hq : q ∈ T.primeFactors)
    (eq : T.factorization q = 1) (_low : q ≤ M.sqrt) (dv : q ∣ b i) :
    share T M z (b i) - missing T.primeFactors z (b i) ≤ lossLimit n M := by
  obtain ⟨d,hd⟩ := dv
  obtain ⟨k,v,rfl,hk,hv,pv,h⟩ := need r a hi hq eq hd
  have hr := radius48 hm
  have fit := (Nat.le_of_dvd ((show 0 < 2 by decide).trans_le (r.bound i hi).1)
    (a.alloc.divides i hi)).trans (r.bound i hi).2
  rw [hd] at fit ⊢
  have qpos := (Nat.prime_of_mem_primeFactors hq).pos
  have cost := unpaid_missing (fun _ hq' => Nat.prime_of_mem_primeFactors hq')
    a.prices.unit hq (dvd_mul_right q (k*v)) (by positivity) fit
  rw [share_mul _ _ _ qpos (by positivity),share_prime _ _ hq,eq,Nat.cast_one,div_one]
  have large := hmult q hq
  rw [eq,Nat.cast_one,mul_one] at large
  have small : (q:ℝ)*v < (g n:ℝ)-1 := by
    have : q*v + 1 < g n := by omega
    rw [lt_sub_iff_add_lt]
    exact_mod_cast this
  have top : (q:ℝ)*(k*v) ≤ (√(M:ℝ))^2 := by
    rw [sq_sqrt (by positivity)]
    exact_mod_cast fit
  have t := loss_calc (by linarith : 0 < √(M:ℝ)) hk hv large top small h (linear v hv)
  have l := share_le_rho_one (M := M) (x := k*v) a.prices.unit
  rw [rho_mul T hk hv] at l
  unfold lossLimit
  linarith only [l,t,cost]

end
end Erdos708.IntegralBound.Explicit
