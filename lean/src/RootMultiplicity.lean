import RootBalance
import QuantitativeFromMinimal

namespace Erdos708.IntegralBound.Root
open Finset Erdos708.FactorAllocation Erdos708.SelectedValuation
open Erdos708.MinAllocatedFactor Erdos708.MinimalSizeFromSource
open Erdos708.SmallPrimeSource Erdos708.QuantitativeMultiplicity
open Erdos708.ForcedReplacement

theorem variable_budget
    (A B : Finset ℕ) (M start D p n m : ℕ) (hm : 0 < m)
    (hp : p.Prime)
    (hA : ∀ a ∈ A, 2 ≤ a ∧ a ≤ M)
    (hAcard : A.card = n)
    (hDdiv : D ∣ ∏ a ∈ A, a)
    (hPdiv : p ∣ D)
    (hBI : B ⊆ Ioc start (start+M))
    (hBcard : B.card ≤ m)
    (hTcover : D/p ∣ ∏ b ∈ B, b)
    (hFailure : ∀ C : Finset ℕ, C ⊆ Ioc start (start+M) →
      C.card ≤ m → ¬D ∣ ∏ c ∈ C, c) :
    M^m < (p*D.factorization p)^m * M^n := by
  have hprodApos : 0 < ∏ a ∈ A, a := by
    apply Finset.prod_pos
    intro a ha
    have h := hA a ha
    omega
  have hDpos : 0 < D := by
    by_contra h
    have hz : D = 0 := by omega
    subst D
    have hzero : (∏ a ∈ A, a) = 0 := by simpa using hDdiv
    omega
  have hTpPos : 0 < D/p :=
    Nat.div_pos (Nat.le_of_dvd hDpos hPdiv) hp.pos
  have hDfact : D = p*(D/p) := by
    calc
      D = (D/p)*p := (Nat.div_mul_cancel hPdiv).symm
      _ = p*(D/p) := Nat.mul_comm _ _
  have hEp : 0 < D.factorization p := by
    have hpPow : p^1 ∣ D := by simpa using hPdiv
    exact (hp.pow_dvd_iff_le_factorization hDpos.ne').mp hpPow
  have hBexact : B.card = m :=
    divisor_cover_has_exact_size A B M start D p (m)
      hp hA hDdiv hPdiv hBI hBcard hTcover hFailure
  have hBnonempty : B.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨w,hw⟩ := hBnonempty
  have hBpos : ∀ b ∈ B, 0 < b := by
    intro b hb
    have h := Finset.mem_Ioc.mp (hBI hb)
    omega
  obtain ⟨allocated,halloc,hprod⟩ :=
    allocate_divisor_to_sites B (D/p) hTpPos hTcover
  have hallocpos : ∀ b ∈ B, 0 < allocated b := by
    intro b hb
    exact (halloc b hb).1
  have hallocDvd : ∀ b ∈ B, allocated b ∣ b := by
    intro b hb
    exact (halloc b hb).2
  have hfact : D = p * ∏ b ∈ B, allocated b := by
    rw [hprod]
    exact hDfact
  have hBadB : ¬D ∣ ∏ b ∈ B, b :=
    hFailure B hBI (by omega)
  have hexact : (∑ b ∈ B, b.factorization p) =
      D.factorization p - 1 :=
    exact_prime_deficit B p D hp allocated hBpos
      hallocpos hallocDvd hfact hBadB
  have hFailureB : ∀ C : Finset ℕ, C ⊆ Ioc start (start+M) →
      C.card ≤ B.card → ¬D ∣ ∏ c ∈ C, c := by
    intro C hc hcard
    apply hFailure C hc
    omega
  obtain ⟨b,hb,hmin,hpower⟩ :=
    exists_min_allocated_factor B allocated ⟨w,hw⟩
  have hSourceBound : (∏ a ∈ A, a) ≤ M^(n) := by
    simpa only [hAcard] using source_product_le_power A M
      (fun a ha => (hA a ha).2)
  have hDle : D ≤ ∏ a ∈ A, a :=
    Nat.le_of_dvd hprodApos hDdiv
  have hbudget : p*allocated b^(m) ≤ M^(n) := by
    calc
      p*allocated b^(m) = p*allocated b^B.card := by rw [hBexact]
      _ ≤ p*(∏ x ∈ B, allocated x) := Nat.mul_le_mul_left p hpower
      _ = D := hfact.symm
      _ ≤ ∏ a ∈ A, a := hDle
      _ ≤ M^(n) := hSourceBound
  have hforce : M < (p*allocated b)*(D.factorization p) :=
    forced_integer_product_bound start M D (D.factorization p) p b
      hp hEp B hBI hb allocated (hallocpos b hb)
      hallocDvd (by rw [←hfact]) hFailureB hexact
  have strict := Nat.pow_lt_pow_left hforce hm.ne'
  have bound := (Nat.le_mul_of_pos_left _ hp.pos).trans hbudget
  apply strict.trans_le
  rw [mul_right_comm p, mul_pow]
  exact Nat.mul_le_mul_left _ bound

variable {C n M s T : ℕ} {A : Finset ℕ}

theorem Demand.power (d : Demand A M s (g n) T) (r : Record C n A M s)
    (gm : 1 < g n) (p : ℕ) (m : p ∈ T.primeFactors) :
    M^(g n-1) < (p*T.factorization p)^(g n-1) * M^n := by
  obtain ⟨pr,dv,_⟩ := Nat.mem_primeFactors.mp m
  obtain ⟨B,i,h,sz⟩ := d.minimal (T/p) (Nat.div_dvd_of_dvd dv) (Nat.div_lt_self d.pos pr.one_lt)
  apply variable_budget A B M s T p n (g n-1) (by omega) pr r.bound r.size d.divides dv i
    (by omega) h
  intro X sub small div
  have := d.lower X sub div
  omega

theorem Record.margin (r : Record C n A M s) (hc : 600 ≤ C) :
    n ≤ g n - 1 ∧ (M^(deficit n+1))^19 ≤ 2^(g n-1) := by
  let t := n.sqrt
  have e : C * deficit n ≤ t := Nat.le_sqrt.mpr (by rw [← sq]; exact r.fails.le)
  have dp := deficit_pos n r.pos
  have l := (Nat.mul_le_mul_right (deficit n) hc).trans e
  have sqt : t*t ≤ n := Nat.sqrt_le n
  have high : 600 ≤ t := by omega
  have tn : t ≤ n := (Nat.le_mul_of_pos_left _ (by omega : 0 < t)).trans sqt
  have gn : n ≤ g n - 1 := by unfold deficit at l; omega
  refine ⟨gn,?_⟩
  have sm : 2*n ≤ 2^(3*t) := by
    have a : t+1 ≤ 2^t := Nat.lt_two_pow_self
    have b : n < (t+1)*(t+1) := Nat.lt_succ_sqrt n
    calc
      2*n ≤ 2^t * (2^t * 2^t) := Nat.mul_le_mul (by omega) (b.le.trans (Nat.mul_le_mul a a))
      _ = _ := by rw [← pow_add,← pow_add,show t+(t+t) = 3*t by omega]
  have m := (r.narrow (by omega)).le.trans (Nat.pow_le_pow_left sm 5)
  apply le_trans (Nat.pow_le_pow_left (Nat.pow_le_pow_left m (deficit n+1)) 19)
  rw [← pow_mul,← pow_mul,← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  have v := Nat.mul_le_mul_left t (show 285*(deficit n+1) ≤ t by omega)
  nlinarith

theorem Demand.window (d : Demand A M s (g n) T) (r : Record C n A M s)
    (hc : 600 ≤ C) (p : ℕ) (hp : p ∈ T.primeFactors) :
    M^(g n-1) < ((p*T.factorization p)^2)^(g n-1) * M^(deficit n+1) := by
  have gn := (r.margin hc).1
  have pos := r.pos
  have mp := (r.bound M r.top).1
  have v := Nat.pow_lt_pow_left (d.power r (by omega) p hp) (show 2 ≠ 0 by decide)
  rw [mul_pow,← pow_mul,← pow_mul,← pow_mul] at v
  apply (mul_lt_mul_iff_left₀ (pow_pos (by omega : 0 < M) (g n-1))).mp
  have eq : (g n-1)+(deficit n+1) = n*2 := by
    have := g_lt_two_mul_unconditional n pos
    unfold deficit
    omega
  rw [← pow_add,← pow_mul,mul_assoc, mul_comm (M^(deficit n+1)),← pow_add,eq,
    ← two_mul, mul_comm 2 (g n-1)]
  exact v

theorem Demand.exponent (d : Demand A M s (g n) T) (r : Record C n A M s)
    (hc : 600 ≤ C) (p : ℕ) (hp : p ∈ T.primeFactors)
    (good : 2 ≤ T.factorization p ∨ M < p*p) :
    M^19 < T.factorization p ^ 40 * p ^ 38 := by
  have ep : 0 < T.factorization p := ((Nat.mem_primeFactors.mp hp).1.pow_dvd_iff_le_factorization d.pos.ne').mp (by simpa using (Nat.mem_primeFactors.mp hp).2.1 : p^1 ∣ T)
  rcases good with h|h
  · have v := Nat.pow_lt_pow_left (d.window r hc p hp) (show 19 ≠ 0 by decide)
    rw [mul_pow] at v
    have sm := (r.margin hc).2.trans (Nat.pow_le_pow_left h (g n-1))
    have a := v.trans_le (Nat.mul_le_mul_left _ sm)
    by_contra! no
    apply a.not_ge
    rw [pow_right_comm M, pow_right_comm ((p*T.factorization p)^2),← mul_pow]
    apply Nat.pow_le_pow_left
    apply le_trans _ no
    have b := Nat.pow_le_pow_right ep (show 39 ≤ 40 by decide)
    convert Nat.mul_le_mul_right (p^38) b using 1
    ring
  · apply lt_of_lt_of_le (Nat.pow_lt_pow_left h (show 19 ≠ 0 by decide))
    rw [← sq,← pow_mul]
    exact Nat.le_mul_of_pos_left _ (pow_pos ep _)

end Erdos708.IntegralBound.Root
