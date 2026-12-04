import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Log
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace Erdos708.BinomialSparse
open Finset

def primesTo (X : ℕ) : Finset ℕ := (Icc 1 X).filter Nat.Prime

noncomputable def reciprocal (P : Finset ℕ) : ℝ := ∑ p ∈ P, (1:ℝ)/p

theorem prime_mono {n m : ℕ} (h : n ≤ m) : primesTo n ⊆ primesTo m := by
  intro p hp
  obtain ⟨hr,pr⟩ := mem_filter.mp hp
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp hr).1,(mem_Icc.mp hr).2.trans h⟩,pr⟩

/-- The log mass in any multiplicative interval (U,2U] follows from a single
central binomial coefficient. -/
theorem shell_log_mass (U : ℕ) :
    ∑ p ∈ primesTo (2*U) \ primesTo U, Real.log p ≤ (2*U:ℕ)*Real.log 2 := by
  let S := primesTo (2*U) \ primesTo U
  let c := (2*U).choose U
  have cp : 0 < c := Nat.choose_pos (by omega)
  have pp (p) (h : p ∈ S) : p.Prime := (mem_filter.mp (mem_sdiff.mp h).1).2
  have pl (p) (h : p ∈ S) : U < p := by
    apply lt_of_not_ge
    intro hp
    exact (mem_sdiff.mp h).2 (mem_filter.mpr ⟨mem_Icc.mpr ⟨(pp p h).pos,hp⟩,pp p h⟩)
  have ph (p) (h : p ∈ S) : p ≤ 2*U := (mem_Icc.mp (mem_filter.mp (mem_sdiff.mp h).1).1).2
  have divs : S ⊆ c.primeFactors := by
    intro p hp
    refine Nat.mem_primeFactors.mpr ⟨pp p hp,?_,cp.ne'⟩
    exact (pp p hp).dvd_choose (pl p hp) (by have := pl p hp; omega) (ph p hp)
  have hdiv : (∏ p ∈ S,p) ∣ c :=
    (prod_dvd_prod_of_subset S c.primeFactors id divs).trans (Nat.prod_primeFactors_dvd c)
  have hc : ((∏ p ∈ S,p : ℕ):ℝ) ≤ ((2^ (2*U):ℕ):ℝ) :=
    Nat.cast_le.mpr ((Nat.le_of_dvd cp hdiv).trans (Nat.choose_le_two_pow (2*U) U))
  push_cast at hc
  have dposR : 0 < ∏ p ∈ S,(p:ℝ) := prod_pos (fun p hp => by exact_mod_cast (pp p hp).pos)
  change ∑ p ∈ S, Real.log p ≤ _
  rw [← Real.log_prod (fun p hp => by exact_mod_cast (pp p hp).ne_zero), ← Real.log_pow]
  exact Real.log_le_log dposR hc

/-- Direct reciprocal mass bound in a dyadic prime shell. -/
theorem dyadic_step (j : ℕ) (hj : 0 < j) :
    reciprocal (primesTo (2^(j+1))) ≤ reciprocal (primesTo (2^j)) + 2/j := by
  let U : ℕ := 2^j
  let S := primesTo (2*U) \ primesTo U
  have ueq : 2^(j+1) = 2*U := by simp [U,pow_succ,Nat.mul_comm]
  have up : 0 < U := by dsimp [U]; positivity
  have logp : 0 < Real.log (2:ℝ) := Real.log_pos (by norm_num)
  have logU : Real.log (U:ℝ) = j*Real.log 2 := by simp [U,Real.log_pow]
  have key : (U:ℝ)*(j:ℝ)*Real.log 2*reciprocal S ≤ ∑ p ∈ S, Real.log p := by
    unfold reciprocal
    rw [mul_sum]
    apply sum_le_sum
    intro p hp
    have pr := (mem_filter.mp (mem_sdiff.mp hp).1).2
    have gt : U < p := lt_of_not_ge (fun le => (mem_sdiff.mp hp).2
      (mem_filter.mpr ⟨mem_Icc.mpr ⟨pr.pos,le⟩,pr⟩))
    have uR : (0:ℝ) < U := by exact_mod_cast up
    have pR : (0:ℝ) < p := by exact_mod_cast pr.pos
    have castle : (U:ℝ) ≤ p := by exact_mod_cast gt.le
    have ll := Real.log_le_log uR castle
    rw [mul_assoc (U:ℝ) (j:ℝ) (Real.log 2), ← logU, ← div_eq_mul_one_div]
    apply (div_le_iff₀ pR).mpr
    rw [mul_comm (Real.log (p:ℝ))]
    exact (mul_le_mul_of_nonneg_left ll uR.le).trans
      (mul_le_mul_of_nonneg_right castle (Real.log_natCast_nonneg p))
  have cap := key.trans (shell_log_mass U)
  push_cast at cap
  have step : reciprocal S ≤ 2 / (j:ℝ) := by
    have jp : (0:ℝ) < j := by exact_mod_cast hj
    have urp : 0 < (U:ℝ) := by exact_mod_cast up
    apply (le_div_iff₀ jp).mpr
    apply le_of_mul_le_mul_left (a:=(U:ℝ)*Real.log 2) _ (mul_pos urp logp)
    convert cap using 1 <;> ring
  have sub : primesTo U ⊆ primesTo (2*U) := prime_mono (by omega)
  have eqn := sum_sdiff (f:=fun p : ℕ => (1:ℝ)/p) sub
  change reciprocal S + reciprocal (primesTo U)= reciprocal (primesTo (2*U)) at eqn
  rw [ueq]
  change _ ≤ reciprocal (primesTo U) + _
  linarith

/-- The dyadic shell bound summed over a finite geometric sequence. -/
theorem power_log_mass (j : ℕ) :
    ∑ p ∈ primesTo (2^j), Real.log p ≤ (2:ℝ)^(j+1)*Real.log 2 := by
  induction j with
  | zero =>
      have z : primesTo 1 = ∅ := by decide
      simp only [pow_zero,z,sum_empty,zero_add,pow_one]
      positivity
  | succ j ih =>
      let U : ℕ := 2^j
      have sub : primesTo U ⊆ primesTo (2*U) := prime_mono (by omega)
      have eqn := sum_sdiff (f:=fun p : ℕ => Real.log p) sub
      have shell := shell_log_mass U
      have ueq : 2^(j+1) = 2*U := by simp [U,pow_succ,Nat.mul_comm]
      have cU : ((2*U:ℕ):ℝ) = (2:ℝ)^(j+1) := by norm_cast; exact ueq.symm
      rw [← cU] at ih
      rw [ueq,pow_succ,← cU]
      linarith only [ih,shell,eqn]

/-- Linear upper bound on the sum of prime logarithms without an imported prime-counting theorem. -/
theorem prime_log_mass (X : ℕ) : ∑ p ∈ primesTo X, Real.log p ≤ 4*(X:ℝ)*Real.log 2 := by
  by_cases hx : X = 0
  · subst X
    have z : primesTo 0 = ∅ := by decide
    simp [z]
  let j := Nat.log 2 X
  have toCover : X ≤ 2^(j+1) := (Nat.lt_pow_succ_log_self (by decide) X).le
  have lowerN : 2^j ≤ X := Nat.pow_log_le_self 2 hx
  have lower : (2:ℝ)^j ≤ X := by exact_mod_cast lowerN
  have target : (2:ℝ)^((j+1)+1) ≤ 4*X := by
    calc
      _ = 4 * (2:ℝ)^j := by rw [pow_succ,pow_succ]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left lower (by norm_num)
  have head := sum_le_sum_of_subset_of_nonneg (prime_mono toCover)
    (fun p _ _ => Real.log_natCast_nonneg p)
  exact head.trans ((power_log_mass (j+1)).trans
    (mul_le_mul_of_nonneg_right target (Real.log_nonneg (by norm_num))))

/-- The reciprocal bound for all primes up to a given X. -/
theorem prime_reciprocal (X : ℕ) (hx : 2 ≤ X) :
    reciprocal (primesTo X) ≤ 3 + 2*Real.log (Real.log X/Real.log 2) := by
  have powers (j : ℕ) : reciprocal (primesTo (2^(j+1))) ≤ 1+2*(harmonic j:ℝ) := by
    induction j with
    | zero =>
      have z : primesTo 2 = {2} := by decide
      norm_num [z,reciprocal,harmonic]
    | succ j ih =>
      have step := dyadic_step (j+1) (by omega)
      have add : (harmonic (j+1):ℝ) = (harmonic j:ℝ) + 1/(j+1) := by
        simp [harmonic,sum_range_succ]
      rw [add]
      linarith only [ih,step,show 2*((1:ℝ)/(j+1)) = 2/((j+1:ℕ):ℝ) by push_cast; ring]
  let j := Nat.log 2 X
  have jpos : 0 < j := Nat.log_pos_iff.mpr ⟨hx,by decide⟩
  have cover : X ≤ 2^(j+1) := (Nat.lt_pow_succ_log_self (by decide) X).le
  have sub : reciprocal (primesTo X) ≤ reciprocal (primesTo (2^(j+1))) :=
    sum_le_sum_of_subset_of_nonneg (prime_mono cover) (fun _ _ _ => by positivity)
  have hj : (2:ℝ)^j ≤ X := by exact_mod_cast Nat.pow_log_le_self 2 (by omega : X ≠ 0)
  have m := Real.log_le_log (by positivity) hj
  rw [Real.log_pow] at m
  have lr := Real.log_le_log (by exact_mod_cast jpos) ((le_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ)<2))).mpr m)
  linarith [powers j,harmonic_le_one_add_log j]

/-- Prime constraints through 4m cost o(m) rounding positions using only a finite binomial bound. -/
theorem small_prime_rows (δ : ℝ) (hd : 0 < δ) : ∃ M : ℕ, ∀ m ≥ M,
    ((primesTo (4*m)).card:ℝ) ≤ δ*m := by
  let c := 32*Real.log 2/δ
  let N := ⌈Real.exp c⌉₊
  let M := ⌈2*(N+1:ℝ)/δ⌉₊
  have lc := Real.log_pos (by norm_num : (1:ℝ)<2)
  have pos : 0 < c := by dsimp [c]; positivity
  have eqn : δ*c = 32*Real.log 2 := by dsimp [c]; field_simp
  refine ⟨M,fun m hm => ?_⟩
  let P := primesTo (4*m)
  let S := P.filter (· ≤ N)
  let B := P \ S
  have ss : S ⊆ range (N+1) := fun _ h => mem_range.mpr (by have := (mem_filter.mp h).2; omega)
  have few : (S.card:ℝ) ≤ N+1 := by exact_mod_cast (card_le_card ss).trans_eq (card_range _)
  have big (p) (hp : p ∈ B) : c ≤ Real.log p := by
    have h := mem_sdiff.mp hp
    have gt : N < p := lt_of_not_ge fun le => h.2 (mem_filter.mpr ⟨h.1,le⟩)
    have re : Real.exp c ≤ (p:ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast gt.le)
    exact (Real.le_log_iff_exp_le (by exact_mod_cast (show 0 < p by omega))).mpr re
  have large : B.card*c ≤ 16*(m:ℝ)*Real.log 2 := by
    calc
      _ = ∑ _p ∈ B, c := by simp
      _ ≤ ∑ p ∈ B, Real.log p := sum_le_sum big
      _ ≤ ∑ p ∈ P, Real.log p := sum_le_sum_of_subset_of_nonneg sdiff_subset (by
        intro p hp _; exact Real.log_natCast_nonneg p)
      _ ≤ _ := by
        have h := prime_log_mass (4*m)
        push_cast at h
        change ∑ p ∈ P, Real.log p ≤ 16*(m:ℝ)*Real.log 2
        nlinarith only [h]
  have bbound : 2*(B.card:ℝ) ≤ δ*m := by
    apply le_of_mul_le_mul_right (a:=c) _ pos
    linarith only [large,congrArg (fun t : ℝ => t*m) eqn]
  have sbound : 2*(S.card:ℝ) ≤ δ*m := by
    have lo := (div_le_iff₀ hd).mp ((Nat.le_ceil _).trans (by exact_mod_cast hm : (M:ℝ) ≤ m) :
      2*(N+1:ℝ)/δ ≤ m)
    linarith
  have partition : (B.card:ℝ)+S.card=P.card := by exact_mod_cast card_sdiff_add_card_eq_card (filter_subset (· ≤ N) P)
  change (P.card:ℝ) ≤ δ*m
  linarith

#print axioms shell_log_mass
#print axioms dyadic_step
#print axioms prime_reciprocal
#print axioms small_prime_rows
end Erdos708.BinomialSparse
