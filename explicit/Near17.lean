import Need17

/-! # Distinct inputs force small singletons into a short interval -/
namespace Erdos708.IntegralBound.Explicit
open Finset Root Real

private theorem distinct_log (M : ℕ) (pm : 0 < (M:ℝ)) (A : Finset ℕ)
    (ha : ∀ i ∈ A, 2 ≤ i ∧ i ≤ M) :
    (∑ a ∈ A, log (a:ℝ)) ≤ A.card * log M - A.card*((A.card:ℝ)-1)/(2*M) := by
  induction A using Finset.induction_on_min with
  | empty => simp
  | insert x S lt ih =>
    have fresh : x ∉ S := fun hx => (lt x hx).false
    have fit := ha x (mem_insert_self _ _)
    have sub := fun i (hi : i ∈ S) => ha i (mem_insert_of_mem hi)
    have cnt := card_le_card (show S ⊆ Ioc x M from fun i hi =>
      mem_Ioc.mpr ⟨lt i hi,(sub i hi).2⟩)
    rw [Nat.card_Ioc] at cnt
    have gap : (x:ℝ) + S.card ≤ M := by exact_mod_cast (by omega : x + S.card ≤ M)
    have xp : 0 < (x:ℝ) := by exact_mod_cast (by omega : 0 < x)
    have h := log_le_sub_one_of_pos (div_pos xp pm)
    rw [log_div xp.ne' pm.ne'] at h
    rw [sum_insert fresh,card_insert_of_notMem fresh,Nat.cast_add,Nat.cast_one]
    have aux := ih sub
    field_simp at h aux ⊢
    linarith

variable {n M s T p : ℕ} {A : Finset ℕ} {b : ℕ → ℕ} {z : ℕ → ℝ} {D : ℤ} {u : ℕ → ℕ}

theorem padding (r : Obstruction n A M s) :
    (1989/1000:ℝ)*n ≤ (g n:ℝ)-2 := by
  have hn := r.size_lb
  have hd := r.fails
  have d := deficit_pos n r.pos
  have small : 1000*(deficit n+2) ≤ 11*n := by
    by_cases he : deficit n = 1
    · omega
    · nlinarith [show 2 ≤ deficit n by omega]
  have h : (1000:ℝ)*((deficit n:ℝ)+2) ≤ 11*n := by exact_mod_cast small
  rw [cast_deficit n r.pos] at h
  linarith

theorem near (r : Obstruction n A M s) (a : Data n A M s T b z D u)
    (hm : 2304 ≤ M) (hp : p ∈ T.primeFactors) (ep : T.factorization p = 1)
    (low : p ≤ M.sqrt) :
    (n:ℝ)*(n-1)/(2*(√(M:ℝ))^2) ≤ (deficit n:ℝ)*log (√(M:ℝ)) ∧
    √(M:ℝ) - p ≤ √(M:ℝ)*deficit n*log (√(M:ℝ)) / ((g n:ℝ)-2) := by
  have hn := r.size_lb
  have hn' : (290:ℝ) ≤ n := by exact_mod_cast hn
  have gm : (2:ℝ) < g n := by linarith [padding r]
  have gl : 2 < g n := by exact_mod_cast gm
  have pp := (Nat.prime_of_mem_primeFactors hp).pos
  have pp' : (0:ℝ) < p := by exact_mod_cast pp
  have pm : (0:ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  have pr := sqrt_pos.mpr pm
  have pow := a.demand.singleton_power r.toRecord (by omega) p hp ep
  have pow' : (p:ℝ)*M^(g n-1) < (p:ℝ)^(g n-1) * ∏ i ∈ A, (i:ℝ) := by
    rw [← Nat.cast_prod]
    exact_mod_cast pow
  have pos (i : ℕ) (h : i ∈ A) : (i:ℝ) ≠ 0 := by
    have := (r.bound i h).1
    exact_mod_cast (by omega : i ≠ 0)
  have positive : 0 < ∏ i ∈ A, (i:ℝ) :=
    prod_pos fun i h => lt_of_le_of_ne (by positivity) (pos i h).symm
  have logp := log_lt_log (by positivity) pow'
  rw [log_mul pp'.ne' (by positivity), log_mul (by positivity) positive.ne', log_pow,
    log_pow,log_prod pos,Nat.cast_sub (by omega : 1 ≤ g n),Nat.cast_one] at logp
  have top := distinct_log M pm A r.bound
  rw [r.size] at top
  have tight : ((g n:ℝ)-2) * (log (√(M:ℝ)) - log p) + (n:ℝ)*(n-1)/(2*M)
      ≤ (deficit n:ℝ) * log (√(M:ℝ)) := by
    rw [log_sqrt pm.le,cast_deficit n r.pos]
    linarith
  have lp : (p:ℝ) ≤ √(M:ℝ) := (le_sqrt (by positivity) pm.le).mpr
    (by exact_mod_cast (by rw [sq]; exact Nat.le_sqrt.mp low : p^2 ≤ M))
  constructor
  · rw [sq_sqrt pm.le]
    linarith [mul_nonneg (sub_nonneg.mpr gm.le) (sub_nonneg.mpr (log_le_log pp' lp))]
  · have h := log_le_sub_one_of_pos (div_pos pp' pr)
    rw [log_div pp'.ne' pr.ne'] at h
    have h' : √(M:ℝ) - p ≤ √(M:ℝ)*(log (√(M:ℝ)) - log p) := by
      field_simp at h
      linarith
    have nn : 0 ≤ (n:ℝ)*(n-1)/(2*M) :=
      div_nonneg (mul_nonneg (by positivity) (by linarith)) (by positivity)
    apply (le_div_iff₀ (by linarith : 0 < (g n:ℝ)-2)).mpr
    linarith only [mul_le_mul_of_nonneg_right h' (sub_nonneg.mpr gm.le),
      mul_le_mul_of_nonneg_left (show ((g n:ℝ)-2) * (log (√(M:ℝ)) - log p)
        ≤ (deficit n:ℝ) * log (√(M:ℝ)) by linarith only [nn,tight]) pr.le]

end Erdos708.IntegralBound.Explicit
