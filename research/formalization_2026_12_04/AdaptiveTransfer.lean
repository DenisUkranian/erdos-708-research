import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Data.Nat.Squarefree
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Finite estimates for the adaptive transfer proof

The support bookkeeping, transfer split, and comparison of the two shifted background
loads are proved below. The estimates make no assumptions about prime distribution.
The later assembly takes the analytic moment and pointwise certificate bounds explicitly.
-/

namespace Erdos708.AdaptiveTransfer

open Finset

noncomputable section

/-- The weight carried by labels below the cutoff. -/
noncomputable def weakMean {ι : Type*} (P : Finset ι) (pWeight reciprocal : ι → ℝ)
    (cutoff : ℝ) : ℝ :=
  ∑ p ∈ P.filter (fun p => pWeight p < cutoff), pWeight p * reciprocal p

/-- The reciprocal mass of labels retained above the cutoff. -/
noncomputable def strongMass {ι : Type*} (P : Finset ι) (pWeight reciprocal : ι → ℝ)
    (cutoff : ℝ) : ℝ :=
  ∑ p ∈ P.filter (fun p => cutoff ≤ pWeight p), reciprocal p

/-- A failed stopping test bounds the cost of admitting the next dyadic band. -/
theorem strongMass_halve {ι : Type*} [DecidableEq ι] (P : Finset ι)
    (pWeight reciprocal : ι → ℝ) (cutoff allowance : ℝ)
    (hCutoff : 0 < cutoff) (hWeight : ∀ p ∈ P, 0 ≤ pWeight p)
    (hReciprocal : ∀ p ∈ P, 0 ≤ reciprocal p)
    (hWeak : weakMean P pWeight reciprocal cutoff ≤ cutoff * allowance) :
    strongMass P pWeight reciprocal (cutoff / 2) ≤
      strongMass P pWeight reciprocal cutoff + 2 * allowance := by
  classical
  let old := P.filter (fun p => cutoff ≤ pWeight p)
  let new := P.filter (fun p => cutoff / 2 ≤ pWeight p)
  let weak := P.filter (fun p => pWeight p < cutoff)
  have hsub : old ⊆ new := by
    intro p hp
    have hp' := mem_filter.mp hp
    exact mem_filter.mpr ⟨hp'.1, by linarith [hp'.2]⟩
  have hband : new \ old ⊆ weak := by
    intro p hp
    have hp' := mem_sdiff.mp hp
    have hpP := (mem_filter.mp hp'.1).1
    refine mem_filter.mpr ⟨hpP, lt_of_not_ge ?_⟩
    exact fun h => hp'.2 (mem_filter.mpr ⟨hpP, h⟩)
  have hweighted :
      ∑ p ∈ new \ old, (cutoff / 2) * reciprocal p ≤ weakMean P pWeight reciprocal cutoff := by
    calc
      ∑ p ∈ new \ old, (cutoff / 2) * reciprocal p ≤
          ∑ p ∈ new \ old, pWeight p * reciprocal p := by
        apply sum_le_sum
        intro p hp
        obtain ⟨hpP, hpW⟩ := mem_filter.mp (mem_sdiff.mp hp).1
        exact mul_le_mul_of_nonneg_right hpW (hReciprocal p hpP)
      _ ≤ weakMean P pWeight reciprocal cutoff := by
        apply sum_le_sum_of_subset_of_nonneg hband
        intro p hp _
        have hpP := (mem_filter.mp hp).1
        exact mul_nonneg (hWeight p hpP) (hReciprocal p hpP)
  rw [← mul_sum] at hweighted
  have hbandMass : ∑ p ∈ new \ old, reciprocal p ≤ 2 * allowance := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < cutoff / 2)
    calc
      (cutoff / 2) * (∑ p ∈ new \ old, reciprocal p) ≤ cutoff * allowance :=
        hweighted.trans hWeak
      _ = (cutoff / 2) * (2 * allowance) := by ring
  change ∑ p ∈ new, reciprocal p ≤ (∑ p ∈ old, reciprocal p) + 2 * allowance
  linarith [sum_sdiff hsub (f := reciprocal)]

/-- Uniform initial reciprocal-mass bound from the weighted mean. -/
theorem strongMass_initial {ι : Type*} (P : Finset ι)
    (pWeight reciprocal : ι → ℝ) (cutoff B : ℝ) (hc : 0 < cutoff)
    (hWeight : ∀ p ∈ P, 0 ≤ pWeight p)
    (hReciprocal : ∀ p ∈ P, 0 ≤ reciprocal p)
    (hMean : ∑ p ∈ P, pWeight p * reciprocal p ≤ cutoff * B) :
    strongMass P pWeight reciprocal cutoff ≤ B := by
  classical
  let strong := P.filter (fun p => cutoff ≤ pWeight p)
  apply le_of_mul_le_mul_left _ hc
  change cutoff * (∑ p ∈ strong, reciprocal p) ≤ cutoff * B
  rw [mul_sum]
  calc
    ∑ p ∈ strong, cutoff * reciprocal p ≤ ∑ p ∈ strong, pWeight p * reciprocal p := by
      apply sum_le_sum
      intro p hp
      obtain ⟨hpP, hpW⟩ := mem_filter.mp hp
      exact mul_le_mul_of_nonneg_right hpW (hReciprocal p hpP)
    _ ≤ ∑ p ∈ P, pWeight p * reciprocal p := by
      apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      intro p hp _
      exact mul_nonneg (hWeight p hp) (hReciprocal p hp)
    _ ≤ cutoff * B := hMean

/-- The cutoff after a finite number of dyadic stages. -/
noncomputable def threshold (initial : ℝ) (stage : ℕ) : ℝ :=
  initial / 2 ^ stage

/-- Every stage before stopping incurs at most twice the stopping scale. -/
theorem adaptiveMass_bound {ι : Type*} [DecidableEq ι] (P : Finset ι)
    (pWeight reciprocal : ι → ℝ) (initial scale B : ℝ) (k : ℕ)
    (hInitial : 0 < initial)
    (hWeight : ∀ p ∈ P, 0 ≤ pWeight p)
    (hReciprocal : ∀ p ∈ P, 0 ≤ reciprocal p)
    (hMass : strongMass P pWeight reciprocal initial ≤ B)
    (hFailed : ∀ j < k, weakMean P pWeight reciprocal (threshold initial j) ≤
      threshold initial j * scale) :
    strongMass P pWeight reciprocal (threshold initial k) ≤
      B + (k : ℝ) * (2 * scale) := by
  induction k with
  | zero => simpa [threshold] using hMass
  | succ k ih =>
      have hPrevious := ih (fun j hj => hFailed j (Nat.lt_succ_of_lt hj))
      have hCutoff : 0 < threshold initial k := by
        unfold threshold
        exact div_pos hInitial (by positivity)
      have hStep := strongMass_halve P pWeight reciprocal (threshold initial k) scale
        hCutoff hWeight hReciprocal (hFailed k (Nat.lt_succ_self k))
      have hEq : threshold initial (k + 1) = threshold initial k / 2 := by
        simp [threshold, pow_succ, div_div]
      rw [hEq]
      push_cast
      linarith

/-- Pointwise inequality used when replacing the weak prices asymmetrically. -/
theorem asymmetric_hinge (s mean slack remaining : ℝ)
    (hs : 0 ≤ s) (hmean : 3 * slack ≤ mean) (hslack : 2 * slack ≤ 1)
    (hremaining : 0 ≤ remaining) :
    max (s + mean + slack + remaining - 2) 0 ≤
      max (s + mean - slack - 1) 0 +
        max (remaining - 2 * max (1 - (s + mean - slack)) 0) 0 := by
  by_cases h : 1 ≤ s + mean - slack
  · rw [max_eq_left (by linarith : 0 ≤ s + mean - slack - 1)]
    rw [max_eq_right (by linarith : 1 - (s + mean - slack) ≤ (0 : ℝ))]
    simp only [mul_zero, sub_zero, max_eq_left hremaining]
    exact max_le (by linarith) (by linarith)
  · rw [max_eq_right (by linarith : s + mean - slack - 1 ≤ (0 : ℝ))]
    rw [max_eq_left (by linarith : 0 ≤ 1 - (s + mean - slack))]
    simp only [zero_add]
    exact max_le_max (by linarith) (le_refl _)

/-- Exact upper-hinge decomposition of the smaller periodic background. -/
theorem background_identity (background remaining : ℝ) (hw : 0 ≤ remaining) :
    max (background + remaining - 1) 0 =
      max (background - 1) 0 + max (remaining - max (1 - background) 0) 0 := by
  by_cases h : 1 ≤ background
  · rw [max_eq_left (by linarith : 0 ≤ background + remaining - 1)]
    rw [max_eq_left (by linarith : 0 ≤ background - 1)]
    rw [max_eq_right (by linarith : 1 - background ≤ (0 : ℝ))]
    simp only [sub_zero, max_eq_left hw]
    ring
  · rw [max_eq_right (by linarith : background - 1 ≤ (0 : ℝ))]
    rw [max_eq_left (by linarith : 0 ≤ 1 - background)]
    simp only [zero_add]
    congr 1
    ring

/-- A uniform tail bound from an arbitrary finite moment. -/
theorem one_sided_tail_pow (u slack : ℝ) (j : ℕ) (hu : 0 ≤ u)
    (hs : 0 < slack) :
    slack ^ j * max (u - slack) 0 ≤ u ^ (j + 1) := by
  by_cases h : u ≤ slack
  · rw [max_eq_right (sub_nonpos.mpr h), mul_zero]
    positivity
  · have h' := le_of_not_ge h
    rw [max_eq_left (sub_nonneg.mpr h'), pow_succ]
    calc
      slack ^ j * (u - slack) ≤ u ^ j * (u - slack) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hs.le h' _) (sub_nonneg.mpr h')
      _ ≤ u ^ j * u := mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg hu _)

/-- Summing the tail bound requires only the finite moment estimate. -/
theorem sum_one_sided_tail {ι : Type*} (positions : Finset ι) (deviation : ι → ℝ)
    (slack budget : ℝ) (j : ℕ) (hSlack : 0 < slack)
    (hDeviation : ∀ i ∈ positions, 0 ≤ deviation i)
    (hMoment : ∑ i ∈ positions, deviation i ^ (j + 1) ≤ slack ^ j * budget) :
    ∑ i ∈ positions, max (deviation i - slack) 0 ≤ budget := by
  apply le_of_mul_le_mul_left _ (pow_pos hSlack j)
  rw [mul_sum]
  exact (sum_le_sum fun i hi => one_sided_tail_pow (deviation i) slack j
    (hDeviation i hi) hSlack).trans hMoment

/-- Choose the periodic bound below the modulus cutoff and use the multiple count above it. -/
theorem split_discrepancy (D : Finset ℕ) (difference : ℕ → ℝ) (M Q : ℝ)
    (cutoff : ℕ)
    (hModuli : ∀ d ∈ D, 0 < d ∧ (d : ℝ) ≤ M)
    (hPeriodic : ∀ d ∈ D, |difference d| ≤ 2 * Q)
    (hCount : ∀ d ∈ D, |difference d| ≤ 2 * (M / d + 1)) :
    |∑ d ∈ D, difference d| ≤
      2 * Q * ((D.filter (· ≤ cutoff)).card : ℝ) +
        4 * M * (∑ d ∈ D.filter (cutoff < ·), (d : ℝ)⁻¹) := by
  classical
  have hle : ∑ d ∈ D.filter (· ≤ cutoff), |difference d| ≤
      2 * Q * (((D.filter (· ≤ cutoff)).card : ℕ) : ℝ) := by
    calc
      ∑ d ∈ D.filter (· ≤ cutoff), |difference d| ≤
          ∑ _ ∈ D.filter (· ≤ cutoff), 2 * Q :=
        sum_le_sum (fun d hd => hPeriodic d (mem_filter.mp hd).1)
      _ = _ := by simp [mul_comm]
  have hgt : ∑ d ∈ D.filter (cutoff < ·), |difference d| ≤
      4 * M * (∑ d ∈ D.filter (cutoff < ·), (d : ℝ)⁻¹) := by
    rw [mul_sum]
    apply sum_le_sum
    intro d hd
    have hdD := (mem_filter.mp hd).1
    obtain ⟨hdpos, hdM⟩ := hModuli d hdD
    have hdcast : (0 : ℝ) < d := by exact_mod_cast hdpos
    have hone : (1 : ℝ) ≤ M / d := (le_div_iff₀ hdcast).mpr (by simpa)
    have hbound : 2 * (M / (d : ℝ) + 1) ≤ 4 * M * (d : ℝ)⁻¹ := by
      rw [div_eq_mul_inv] at hone ⊢
      linarith
    exact (hCount d hdD).trans hbound
  calc
    |∑ d ∈ D, difference d| ≤ ∑ d ∈ D, |difference d| := abs_sum_le_sum_abs _ _
    _ = (∑ d ∈ D.filter (· ≤ cutoff), |difference d|) +
        ∑ d ∈ D.filter (cutoff < ·), |difference d| := by
      rw [← sum_filter_add_sum_filter_not D (· ≤ cutoff)]
      simp only [not_le]
    _ ≤ _ := add_le_add hle hgt


/-- Reorder the divisor sum by the smaller summation parameter. This only changes indexing. -/
private theorem divisor_rectangle (N : ℕ) (g : ℕ → ℕ → ℝ) :
    (∑ n ∈ Icc 1 N, ∑ ab ∈ n.divisorsAntidiagonal, g ab.1 ab.2) =
      ∑ a ∈ Icc 1 N, ∑ b ∈ Icc 1 (N / a), g a b := by
  rw [sum_sigma', sum_sigma']
  refine sum_nbij' (fun (x : Σ _ : ℕ, ℕ × ℕ) => (⟨x.2.1, x.2.2⟩ : Σ _ : ℕ, ℕ))
    (fun x => ⟨x.1 * x.2, (x.1, x.2)⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨n, a, b⟩ h
    obtain ⟨hn, hdiv⟩ := mem_sigma.mp h
    change n ∈ Icc 1 N at hn
    change (a, b) ∈ n.divisorsAntidiagonal at hdiv
    obtain ⟨hab, hnz⟩ := Nat.mem_divisorsAntidiagonal.mp hdiv
    change a * b = n at hab
    obtain ⟨_, hnN⟩ := mem_Icc.mp hn
    change (⟨a, b⟩ : Σ _ : ℕ, ℕ) ∈ (Icc 1 N).sigma (fun j => Icc 1 (N / j))
    have hapos : 0 < a := by
      by_contra! hc
      have : a = 0 := by omega
      simp [this] at hab
      exact hnz hab.symm
    have hbpos : 0 < b := by
      by_contra! hc
      have : b = 0 := by omega
      simp [this] at hab
      exact hnz hab.symm
    have han : a ≤ a * b := le_mul_of_one_le_right' (by omega)
    have hA : a ∈ Icc 1 N := mem_Icc.mpr ⟨hapos, han.trans (hab ▸ hnN)⟩
    have hB : b ∈ Icc 1 (N / a) := mem_Icc.mpr ⟨hbpos,
      (Nat.le_div_iff_mul_le hapos).mpr (by simpa [Nat.mul_comm, hab] using hnN)⟩
    exact mem_sigma.mpr ⟨hA, hB⟩
  · rintro ⟨a, b⟩ h
    obtain ⟨ha, hb⟩ := mem_sigma.mp h
    change a ∈ Icc 1 N at ha
    change b ∈ Icc 1 (N / a) at hb
    change (⟨a * b, (a, b)⟩ : Σ _ : ℕ, ℕ × ℕ) ∈ (Icc 1 N).sigma Nat.divisorsAntidiagonal
    have ha1 : 1 ≤ a := (mem_Icc.mp ha).1
    obtain ⟨hb1, hbN⟩ := mem_Icc.mp hb
    have habpos : 0 < a * b := Nat.mul_pos (by omega) (by omega)
    have habN : a * b ≤ N := by
      simpa [Nat.mul_comm] using (Nat.le_div_iff_mul_le (by omega : 0 < a)).mp hbN
    have hAB : a * b ∈ Icc 1 N := mem_Icc.mpr ⟨habpos, habN⟩
    have hPair : (a, b) ∈ (a * b).divisorsAntidiagonal :=
      Nat.mem_divisorsAntidiagonal.mpr ⟨rfl, habpos.ne'⟩
    exact mem_sigma.mpr ⟨hAB, hPair⟩
  · rintro ⟨n, a, b⟩ h
    have hab := (Nat.mem_divisorsAntidiagonal.mp (mem_sigma.mp h).2).1
    dsimp
    rw [hab]
  · intro x hx
    cases x
    rfl
  · intro x hx
    rfl

/-- The weighted divisor-count bound follows from Mathlib's Chebyshev inequality. -/
theorem logweighted_bound (f : ℕ → ℝ)
    (hNonneg : ∀ n, 0 ≤ f n) (hUpper : ∀ n, f n ≤ 1)
    (hMul : ∀ m n, f (m * n) ≤ f m * f n) (N : ℕ) :
    (∑ n ∈ Icc 1 N, f n * Real.log n) ≤
      ((Real.log 4 + 4) * N) * (∑ a ∈ Icc 1 N, f a / a) := by
  let Λ := ArithmeticFunction.vonMangoldt
  let C : ℝ := Real.log 4 + 4
  have hNonnegC : 0 ≤ C := by
    dsimp [C]
    have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4)
    linarith
  have hrow (n : ℕ) :
      f n * Real.log n ≤ ∑ ab ∈ n.divisorsAntidiagonal, f ab.1 * (f ab.2 * Λ ab.2) := by
    calc
      f n * Real.log n = ∑ ab ∈ n.divisorsAntidiagonal, f n * Λ ab.2 := by
        rw [← mul_sum]
        congr 1
        rw [Nat.sum_divisorsAntidiagonal' (f := fun a b => Λ b)]
        exact ArithmeticFunction.vonMangoldt_sum.symm
      _ ≤ _ := by
        apply sum_le_sum
        intro ab hab
        rw [← (Nat.mem_divisorsAntidiagonal.mp hab).1, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (hMul _ _) ArithmeticFunction.vonMangoldt_nonneg
  apply le_trans (sum_le_sum fun n _ => hrow n)
  rw [divisor_rectangle N (fun a b => f a * (f b * Λ b))]
  calc
    (∑ a ∈ Icc 1 N, ∑ b ∈ Icc 1 (N / a), f a * (f b * Λ b)) ≤
        ∑ a ∈ Icc 1 N, (C * N) * (f a / a) := by
      apply sum_le_sum
      intro a ha
      have haPos : (0 : ℝ) < a := by
        exact_mod_cast ((mem_Icc.mp ha).1 : 0 < a)
      have hIntervals : Ioc 0 (N / a : ℕ) = Icc 1 (N / a) := by
        ext b
        simp only [mem_Ioc, mem_Icc]
        omega
      have hpsi : ∑ b ∈ Icc 1 (N / a), Λ b ≤ C * ((N / a : ℕ) : ℝ) := by
        simpa [Chebyshev.psi, C, Λ, hIntervals, Nat.floor_natCast] using
          (Chebyshev.psi_le_const_mul_self (x := ((N / a : ℕ) : ℝ)) (by positivity))
      have hDiv : ((N / a : ℕ) : ℝ) ≤ (N : ℝ) / a := by
        apply (le_div_iff₀ haPos).mpr
        exact_mod_cast Nat.div_mul_le_self N a
      rw [← mul_sum]
      calc
        f a * (∑ b ∈ Icc 1 (N / a), f b * Λ b) ≤
            f a * (∑ b ∈ Icc 1 (N / a), Λ b) := by
          apply mul_le_mul_of_nonneg_left _ (hNonneg a)
          exact sum_le_sum (fun b _ => mul_le_of_le_one_left
            ArithmeticFunction.vonMangoldt_nonneg (hUpper b))
        _ ≤ f a * (C * ((N / a : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left hpsi (hNonneg a)
        _ ≤ f a * (C * ((N : ℝ) / a)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hDiv hNonnegC) (hNonneg a)
        _ = (C * N) * (f a / a) := by ring
    _ = _ := by rw [mul_sum]

/-- The supported-modulus bound before estimating the harmonic sum by an Euler product. -/
theorem supportedCount_bound (D : Finset ℕ) (f : ℕ → ℝ)
    (hNonneg : ∀ n, 0 ≤ f n) (hUpper : ∀ n, f n ≤ 1)
    (hMul : ∀ m n, f (m * n) ≤ f m * f n) (N : ℕ) (hN : 1 < N)
    (hD : D ⊆ Icc 1 N) (hSupport : ∀ d ∈ D, f d = 1) :
    (D.card : ℝ) ≤ (N.sqrt : ℕ) +
      2 / Real.log N * (((Real.log 4 + 4) * N) * (∑ a ∈ Icc 1 N, f a / a)) := by
  let L := D.filter (· ≤ N.sqrt)
  let H := D.filter (N.sqrt < ·)
  have hSmall : (L.card : ℝ) ≤ (N.sqrt : ℕ) := by
    have h : L ⊆ Icc 1 N.sqrt := by
      intro n hn
      obtain ⟨hnD, hnSmall⟩ := mem_filter.mp hn
      exact mem_Icc.mpr ⟨(mem_Icc.mp (hD hnD)).1, hnSmall⟩
    exact_mod_cast (by simpa [Nat.card_Icc] using card_le_card h : L.card ≤ N.sqrt)
  have hLog : 0 < Real.log N := Real.log_pos (by exact_mod_cast hN)
  have hLarge : (Real.log N / 2) * (H.card : ℝ) ≤
      ((Real.log 4 + 4) * N) * (∑ a ∈ Icc 1 N, f a / a) := by
    calc
      (Real.log N / 2) * (H.card : ℝ) =
          ∑ _ ∈ H, Real.log N / 2 := by simp [mul_comm]
      _ ≤ ∑ n ∈ H, f n * Real.log n := by
        apply sum_le_sum
        intro n hn
        obtain ⟨hnD, hnSmall⟩ := mem_filter.mp hn
        rw [hSupport n hnD, one_mul]
        have hnPos : 0 < (n : ℝ) := by
          exact_mod_cast ((mem_Icc.mp (hD hnD)).1 : 0 < n)
        have hnSq : N ≤ n * n := (Nat.lt_succ_sqrt N).le.trans
          (Nat.mul_le_mul hnSmall hnSmall)
        have h := Real.log_le_log (by exact_mod_cast (by omega : 0 < N))
          (by exact_mod_cast hnSq : (N : ℝ) ≤ (n : ℝ) * n)
        rw [Real.log_mul hnPos.ne' hnPos.ne'] at h
        linarith
      _ ≤ ∑ n ∈ Icc 1 N, f n * Real.log n := by
        apply sum_le_sum_of_subset_of_nonneg
        · exact (filter_subset _ _).trans hD
        · intro n hn _
          exact mul_nonneg (hNonneg n) (Real.log_nonneg (by exact_mod_cast (mem_Icc.mp hn).1))
      _ ≤ _ := logweighted_bound f hNonneg hUpper hMul N
  have hcard : L.card + H.card = D.card := by
    dsimp [L, H]
    simpa [not_le] using card_filter_add_card_filter_not (s := D) (p := (· ≤ N.sqrt))
  have hLarge' := (le_div_iff₀ (by positivity : 0 < Real.log N / 2)).mpr
    (by simpa [mul_comm] using hLarge)
  rw [div_eq_mul_inv] at hLarge'
  rw [← hcard]
  push_cast
  calc
    (L.card : ℝ) + (H.card : ℝ) ≤ (N.sqrt : ℕ) +
        ((Real.log 4 + 4) * N * (∑ a ∈ Icc 1 N, f a / a)) * (Real.log N / 2)⁻¹ :=
      add_le_add hSmall (by simpa [mul_comm (N : ℝ) (Real.log 4 + 4)] using hLarge')
    _ = _ := by
      rw [inv_div]
      ring


/-- Indicator of squarefree integers supported in a fixed finite prime pool. -/
noncomputable def squarefreeIndicator (P : Finset ℕ) (n : ℕ) : ℝ :=
  if Squarefree n ∧ n.primeFactors ⊆ P then 1 else 0

/-- Multiples with repeated primes contribute zero and all supported factors are retained. -/
private theorem squarefreeIndicator_submultiplicative (P : Finset ℕ) (a b : ℕ) :
    squarefreeIndicator P (a * b) ≤ squarefreeIndicator P a * squarefreeIndicator P b := by
  by_cases h : Squarefree (a * b) ∧ (a * b).primeFactors ⊆ P
  · have ha : Squarefree a ∧ a.primeFactors ⊆ P :=
      ⟨h.1.squarefree_of_dvd (dvd_mul_right a b),
        (Nat.primeFactors_mono (dvd_mul_right a b) h.1.ne_zero).trans h.2⟩
    have hb : Squarefree b ∧ b.primeFactors ⊆ P :=
      ⟨h.1.squarefree_of_dvd (dvd_mul_left b a),
        (Nat.primeFactors_mono (dvd_mul_left b a) h.1.ne_zero).trans h.2⟩
    simp [squarefreeIndicator, h, ha, hb]
  · simp only [squarefreeIndicator, if_neg h]
    split <;> split <;> norm_num

/-- The squarefree reciprocal sum is bounded by its full finite Euler product. -/
theorem squarefree_harmonic_bound (P : Finset ℕ) (N : ℕ) :
    (∑ n ∈ Icc 1 N, squarefreeIndicator P n / n) ≤
      Real.exp (∑ p ∈ P, (p : ℝ)⁻¹) := by
  classical
  let D := (Icc 1 N).filter (fun n => Squarefree n ∧ n.primeFactors ⊆ P)
  let r : Finset ℕ → ℝ := fun s => ∏ p ∈ s, (p : ℝ)⁻¹
  have hRewrite : (∑ n ∈ Icc 1 N, squarefreeIndicator P n / n) =
      ∑ n ∈ D, (n : ℝ)⁻¹ := by
    rw [show (∑ n ∈ D, (n : ℝ)⁻¹) =
      ∑ n ∈ Icc 1 N, if Squarefree n ∧ n.primeFactors ⊆ P then (n : ℝ)⁻¹ else 0 by
        exact sum_filter _ _]
    apply sum_congr rfl
    intro n hn
    unfold squarefreeIndicator
    split <;> simp [one_div]
  have hInj : Set.InjOn Nat.primeFactors ↑D := by
    intro a ha b hb heq
    have haq : Squarefree a := (mem_filter.mp ha).2.1
    have hbq : Squarefree b := (mem_filter.mp hb).2.1
    rw [← Nat.prod_primeFactors_of_squarefree haq, ← Nat.prod_primeFactors_of_squarefree hbq, heq]
  have hSum : (∑ n ∈ D, (n : ℝ)⁻¹) = ∑ s ∈ D.image Nat.primeFactors, r s := by
    rw [sum_image hInj]
    apply sum_congr rfl
    intro n hn
    change (n : ℝ)⁻¹ = ∏ p ∈ n.primeFactors, (p : ℝ)⁻¹
    rw [prod_inv_distrib, ← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree (mem_filter.mp hn).2.1]
  have hFamilies : D.image Nat.primeFactors ⊆ P.powerset := by
    intro s hs
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hs
    exact mem_powerset.mpr (mem_filter.mp hn).2.2
  rw [hRewrite, hSum]
  calc
    (∑ s ∈ D.image Nat.primeFactors, r s) ≤ ∑ s ∈ P.powerset, r s := by
      apply sum_le_sum_of_subset_of_nonneg hFamilies
      intro s hs _
      unfold r
      positivity
    _ = ∏ p ∈ P, (1 + (p : ℝ)⁻¹) := (prod_one_add P).symm
    _ ≤ Real.exp (∑ p ∈ P, (p : ℝ)⁻¹) := by
      rw [Real.exp_sum]
      exact prod_le_prod (by intro p hp; positivity)
        (fun p hp => by simpa [add_comm] using Real.add_one_le_exp ((p : ℝ)⁻¹))

/-- A certified, explicit count of supported squarefree moduli. -/
theorem squarefreeModuli_bound (D P : Finset ℕ) (N : ℕ) (hN : 1 < N)
    (hD : D ⊆ Icc 1 N)
    (hSupport : ∀ d ∈ D, Squarefree d ∧ d.primeFactors ⊆ P) :
    (D.card : ℝ) ≤ (N.sqrt : ℕ) +
      2 / Real.log N * (((Real.log 4 + 4) * N) * Real.exp (∑ p ∈ P, (p : ℝ)⁻¹)) := by
  have hlog : 0 < Real.log N := Real.log_pos (by exact_mod_cast hN)
  have hC : 0 ≤ Real.log 4 + 4 :=
    add_nonneg (Real.log_nonneg (by norm_num)) (by norm_num)
  apply le_trans (supportedCount_bound D (squarefreeIndicator P) ?_ ?_
    (squarefreeIndicator_submultiplicative P) N hN hD ?_)
  · gcongr
    exact squarefree_harmonic_bound P N
  · intro n
    unfold squarefreeIndicator
    split <;> norm_num
  · intro n
    unfold squarefreeIndicator
    split <;> norm_num
  · intro d hd
    simp [squarefreeIndicator, hSupport d hd]


/-- Excess over a threshold. -/
noncomputable def hinge (threshold load : ℝ) : ℝ :=
  max (load - threshold) 0

/-- The periodic part of the threshold decomposition. -/
noncomputable def periodicBaseline (s mean slack : ℝ) : ℝ :=
  hinge 1 (s + mean - slack)

/-- The remaining threshold after paying the periodic background. -/
noncomputable def residualThreshold (s mean slack : ℝ) : ℝ :=
  max (1 - (s + mean - slack)) 0

/-- The price of replacing the weak load by either one of the two cutoffs. -/
noncomputable def weakLoss (weak mean slack : ℝ) : ℝ :=
  max (|weak - mean| - slack) 0

private theorem hinge_le_add (threshold x y e : ℝ) (he : 0 ≤ e) (h : x ≤ y + e) :
    hinge threshold x ≤ hinge threshold y + e := by
  unfold hinge
  apply max_le
  · linarith [le_max_left (y - threshold) (0 : ℝ)]
  · exact add_nonneg (le_max_right _ _) he

/-- Finite assembly of the comparison. The sandwich certificate, actual interval discrepancies
and weak-tail budgets are explicit inputs. -/
theorem comparison_of_budgets {ι : Type*}
    (source target : Finset ι)
    (load small weak remaining certificate omitted : ι → ℝ)
    (mean slack truncationBudget weakSourceBudget weakTargetBudget
      periodicBudget certificateBudget : ℝ)
    (hmean : 3 * slack ≤ mean) (hslack : 2 * slack ≤ 1)
    (hsmall : ∀ x ∈ source, 0 ≤ small x)
    (hSourceRemaining : ∀ x ∈ source, 0 ≤ remaining x)
    (hTargetRemaining : ∀ x ∈ target, 0 ≤ remaining x)
    (hOmitted : ∀ x ∈ source, 0 ≤ omitted x)
    (hSourceLoad : ∀ x ∈ source, load x ≤ small x + weak x + remaining x + omitted x)
    (hTargetLoad : ∀ x ∈ target, small x + weak x + remaining x ≤ load x)
    (hSourceCert : ∀ x ∈ source,
      hinge (2 * residualThreshold (small x) mean slack) (remaining x) ≤ certificate x)
    (hTargetCert : ∀ x ∈ target,
      certificate x ≤ hinge (residualThreshold (small x) mean slack) (remaining x))
    (hTruncation : ∑ x ∈ source, omitted x ≤ truncationBudget)
    (hSourceWeak : ∑ x ∈ source, weakLoss (weak x) mean slack ≤ weakSourceBudget)
    (hTargetWeak : ∑ x ∈ target, weakLoss (weak x) mean slack ≤ weakTargetBudget)
    (hPeriodic : (∑ x ∈ source, periodicBaseline (small x) mean slack) ≤
      (∑ x ∈ target, periodicBaseline (small x) mean slack) + periodicBudget)
    (hCertificate : ∑ x ∈ source, certificate x ≤
      (∑ x ∈ target, certificate x) + certificateBudget) :
    ∑ x ∈ source, hinge 2 (load x) ≤ (∑ x ∈ target, hinge 1 (load x)) +
      (truncationBudget + weakSourceBudget + weakTargetBudget + periodicBudget + certificateBudget) := by
  have hWeakNonneg (x : ι) : 0 ≤ weakLoss (weak x) mean slack := le_max_right _ _
  have hWeakUpper (x : ι) : weak x ≤ mean + slack + weakLoss (weak x) mean slack := by
    unfold weakLoss
    linarith [le_abs_self (weak x - mean), le_max_left (|weak x - mean| - slack) (0 : ℝ)]
  have hWeakLower (x : ι) : mean - slack ≤ weak x + weakLoss (weak x) mean slack := by
    unfold weakLoss
    linarith [neg_le_abs (weak x - mean), le_max_left (|weak x - mean| - slack) (0 : ℝ)]
  have hS : ∑ x ∈ source, hinge 2 (load x) ≤
      ∑ x ∈ source, (periodicBaseline (small x) mean slack + certificate x +
        (weakLoss (weak x) mean slack + omitted x)) := by
    apply sum_le_sum
    intro x hx
    have h₁ := hinge_le_add 2 (load x) (small x + mean + slack + remaining x)
      (weakLoss (weak x) mean slack + omitted x)
      (add_nonneg (hWeakNonneg x) (hOmitted x hx)) (by linarith [hSourceLoad x hx, hWeakUpper x])
    have h₂ : hinge 2 (small x + mean + slack + remaining x) ≤
        periodicBaseline (small x) mean slack + certificate x := by
      refine le_trans (asymmetric_hinge _ _ _ _ (hsmall x hx) hmean hslack (hSourceRemaining x hx)) ?_
      exact add_le_add (le_refl (periodicBaseline (small x) mean slack)) (hSourceCert x hx)
    linarith
  have hT : (∑ x ∈ target, (periodicBaseline (small x) mean slack + certificate x)) ≤
      ∑ x ∈ target, (hinge 1 (load x) + weakLoss (weak x) mean slack) := by
    apply sum_le_sum
    intro x hx
    have h₁ : periodicBaseline (small x) mean slack + certificate x ≤
        hinge 1 (small x + mean - slack + remaining x) := by
      have hh := add_le_add (le_refl (periodicBaseline (small x) mean slack)) (hTargetCert x hx)
      exact hh.trans_eq (background_identity (small x + mean - slack) _
        (hTargetRemaining x hx)).symm
    exact h₁.trans (hinge_le_add 1 _ _ _ (hWeakNonneg x) (by linarith [hTargetLoad x hx, hWeakLower x]))
  simp only [sum_add_distrib] at hS hT
  linarith

/-- Constant coefficient after reducing a power of a centered Boolean variable. -/
private def centeredBase (r : ℝ) (j : ℕ) : ℝ := (-r) ^ j

/-- Linear coefficient after reducing a power of a centered Boolean variable. -/
private def centeredSlope (r : ℝ) (j : ℕ) : ℝ := (1 - r) ^ j - centeredBase r j

/-- Every positive power of a centered Boolean indicator is affine in the indicator. -/
private theorem centered_boolean (r x : ℝ) (j : ℕ) (hx : x = 0 ∨ x = 1) :
    (x - r) ^ j = centeredSlope r j * x + centeredBase r j := by
  rcases hx with rfl | rfl <;> simp [centeredSlope, centeredBase]

/-- Coefficient of a squarefree monomial in the centered indicator expansion. -/
def maskCoeff {ι : Type*} [DecidableEq ι] (P S : Finset ι) (r : ι → ℝ) (j : ι → ℕ) :=
  (∏ i ∈ S, centeredSlope (r i) (j i)) * ∏ i ∈ P \ S, centeredBase (r i) (j i)

/-- Compressing all repeated indicator labels gives an expansion over squarefree masks. -/
theorem centered_mask_expansion {ι : Type*} [DecidableEq ι] (P : Finset ι)
    (r x : ι → ℝ) (j : ι → ℕ) (hx : ∀ i ∈ P, x i = 0 ∨ x i = 1) :
    (∏ i ∈ P, (x i - r i) ^ j i) =
      ∑ S ∈ P.powerset, maskCoeff P S r j * ∏ i ∈ S, x i := by
  calc
    _ = ∏ i ∈ P, (centeredSlope (r i) (j i) * x i + centeredBase (r i) (j i)) :=
      Finset.prod_congr rfl (fun i hi => centered_boolean _ _ _ (hx i hi))
    _ = _ := by
      rw [Finset.prod_add]
      apply Finset.sum_congr rfl
      intro S hS
      simp only [Finset.prod_mul_distrib, maskCoeff]
      ac_rfl

/-- The sum of absolute mask coefficients is bounded by three to the number of labels. -/
theorem maskCoeff_l1_le {ι : Type*} [DecidableEq ι] (P : Finset ι)
    (r : ι → ℝ) (j : ι → ℕ) (hr : ∀ i ∈ P, r i ∈ Set.Icc 0 1) :
    ∑ S ∈ P.powerset, |maskCoeff P S r j| ≤ 3 ^ P.card := by
  have hBase (i : ι) (hi : i ∈ P) : |centeredBase (r i) (j i)| ≤ 1 := by
    rw [centeredBase, abs_pow, abs_neg, abs_of_nonneg (hr i hi).1]
    exact pow_le_one₀ (hr i hi).1 (hr i hi).2
  have hTop (i : ι) (hi : i ∈ P) : |(1 - r i) ^ j i| ≤ 1 := by
    have hn := sub_nonneg.mpr (hr i hi).2
    rw [abs_of_nonneg (pow_nonneg hn _)]
    exact pow_le_one₀ hn (by linarith [(hr i hi).1])
  have hSlope (i : ι) (hi : i ∈ P) : |centeredSlope (r i) (j i)| ≤ 2 := by
    unfold centeredSlope
    linarith [abs_sub ((1 - r i) ^ j i) (centeredBase (r i) (j i)), hBase i hi, hTop i hi]
  calc
    _ = ∏ i ∈ P, (|centeredSlope (r i) (j i)| + |centeredBase (r i) (j i)|) := by
      rw [Finset.prod_add]
      simp only [maskCoeff, abs_mul, Finset.abs_prod]
    _ ≤ ∏ _i ∈ P, (3 : ℝ) :=
      Finset.prod_le_prod (fun _ _ => add_nonneg (abs_nonneg _) (abs_nonneg _))
        (fun i hi => by linarith [hSlope i hi, hBase i hi])
    _ = _ := Finset.prod_const _

/-- Weighted transfer of polynomial expectations from uniform monomial discrepancy. -/
theorem polynomial_discrepancy {ι : Type*} (P : Finset ι)
    (coefficient source target : ι → ℝ) (error : ℝ)
    (h : ∀ i ∈ P, |source i - target i| ≤ error) :
    |(∑ i ∈ P, coefficient i * source i) - ∑ i ∈ P, coefficient i * target i| ≤
      error * ∑ i ∈ P, |coefficient i| := by
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  simp only [← mul_sub]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro i hi
  rw [abs_mul, mul_comm error]
  exact mul_le_mul_of_nonneg_left (h i hi) (abs_nonneg _)

/-- The centered moment with reciprocal-product values for each squarefree mask. -/
def reciprocalMoment {ι : Type*} [DecidableEq ι] (P : Finset ι)
    (r : ι → ℝ) (j : ι → ℕ) : ℝ :=
  ∑ S ∈ P.powerset, maskCoeff P S r j * ∏ i ∈ S, r i

/-- The error for one ordered tuple after compressing repeated indicator factors. The averaging
weights can be normalized interval weights or arbitrary weights with the stated mask guarantee. -/
theorem centered_moment_discrepancy {ι σ : Type*} [DecidableEq ι]
    (P : Finset ι) (sample : Finset σ) (mass : σ → ℝ) (r : ι → ℝ) (j : ι → ℕ)
    (x : σ → ι → ℝ) (floorError : ℝ)
    (hError : 0 ≤ floorError) (hr : ∀ i ∈ P, r i ∈ Set.Icc 0 1)
    (hx : ∀ a ∈ sample, ∀ i ∈ P, x a i = 0 ∨ x a i = 1)
    (hMask : ∀ S ⊆ P,
      |(∑ a ∈ sample, mass a * ∏ i ∈ S, x a i) - ∏ i ∈ S, r i| ≤ floorError) :
    |(∑ a ∈ sample, mass a * ∏ i ∈ P, (x a i - r i) ^ j i) - reciprocalMoment P r j| ≤
      floorError * 3 ^ P.card := by
  have hExpand :
      (∑ a ∈ sample, mass a * ∏ i ∈ P, (x a i - r i) ^ j i) =
      ∑ S ∈ P.powerset, maskCoeff P S r j * ∑ a ∈ sample, mass a * ∏ i ∈ S, x a i := by
    calc
      _ = ∑ a ∈ sample, ∑ S ∈ P.powerset,
          maskCoeff P S r j * (mass a * ∏ i ∈ S, x a i) := by
        apply Finset.sum_congr rfl
        intro a ha
        rw [centered_mask_expansion _ _ _ _ (hx a ha), Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro S hS
        ac_rfl
      _ = _ := by rw [Finset.sum_comm]; simp only [Finset.mul_sum]
  rw [hExpand, reciprocalMoment]
  exact (polynomial_discrepancy _ _ _ _ _ (fun S hS => hMask S (Finset.mem_powerset.mp hS))).trans
    (mul_le_mul_of_nonneg_left (maskCoeff_l1_le P r j hr) hError)

/-- Passing from a uniform tuple error to the error of the full moment expansion. -/
theorem tuple_sum_discrepancy {τ : Type*} (tuples : Finset τ)
    (weight actual expected : τ → ℝ) (error : ℝ)
    (hWeight : ∀ t ∈ tuples, |weight t| ≤ 1)
    (hError : 0 ≤ error)
    (hTuple : ∀ t ∈ tuples, |actual t - expected t| ≤ error) :
    |(∑ t ∈ tuples, weight t * actual t) - ∑ t ∈ tuples, weight t * expected t| ≤
      error * tuples.card := by
  apply (polynomial_discrepancy tuples weight actual expected error hTuple).trans
  apply mul_le_mul_of_nonneg_left _ hError
  calc
    _ ≤ ∑ _t ∈ tuples, (1 : ℝ) := Finset.sum_le_sum hWeight
    _ = _ := by simp

/-- The exact moment-generating factor of one centered Bernoulli indicator. -/
def bernoulliFactor (r w t : ℝ) : ℝ :=
  (1 - r) * Real.exp (t * w * (0 - r)) + r * Real.exp (t * w * (1 - r))

/-- The quadratic exponential bound for one centered Bernoulli indicator. -/
theorem bernoulliFactor_le (r w t : ℝ) (hr : 0 ≤ r) (hSmall : |t * w| ≤ 1) :
    bernoulliFactor r w t ≤ Real.exp (r * (t * w) ^ 2) := by
  have hExp := Real.abs_exp_sub_one_sub_id_le hSmall
  let y := t * w
  have hFactor : bernoulliFactor r w t =
      Real.exp (-(y * r)) * (1 + r * (Real.exp y - 1)) := by
    unfold bernoulliFactor
    change (1 - r) * Real.exp (y * (0 - r)) + r * Real.exp (y * (1 - r)) = _
    rw [show y * (0 - r) = -(y * r) by ring,
      show y * (1 - r) = -(y * r) + y by ring, Real.exp_add]
    ring
  calc
    _ = _ := hFactor
    _ ≤ Real.exp (-(y * r)) * Real.exp (r * (Real.exp y - 1)) :=
      mul_le_mul_of_nonneg_left (by simpa [add_comm] using Real.add_one_le_exp (r * (Real.exp y - 1)))
        (Real.exp_nonneg _)
    _ = Real.exp (r * (Real.exp y - 1 - y)) := by rw [← Real.exp_add]; congr 1; ring
    _ ≤ _ := (Real.exp_le_exp).mpr (mul_le_mul_of_nonneg_left
      ((le_abs_self _).trans hExp) hr)

/-- The product of centered Bernoulli factors satisfies the variance-proxy bound. -/
theorem bernoulliProduct_le {ι : Type*} (P : Finset ι) (r w : ι → ℝ) (b t : ℝ)
    (hr : ∀ i ∈ P, r i ∈ Set.Icc 0 1)
    (hw : ∀ i ∈ P, w i ∈ Set.Icc 0 b) (hSmall : |t| * b ≤ 1) :
    (∏ i ∈ P, bernoulliFactor (r i) (w i) t) ≤
      Real.exp (b * (∑ i ∈ P, w i * r i) * t ^ 2) := by
  calc
    _ ≤ ∏ i ∈ P, Real.exp (r i * (t * w i) ^ 2) := by
      apply Finset.prod_le_prod
      · intro i hi
        apply add_nonneg
        · exact mul_nonneg (sub_nonneg.mpr (hr i hi).2) (Real.exp_nonneg _)
        · exact mul_nonneg (hr i hi).1 (Real.exp_nonneg _)
      · intro i hi
        apply bernoulliFactor_le _ _ _ (hr i hi).1
        rw [abs_mul, abs_of_nonneg (hw i hi).1]
        exact (mul_le_mul_of_nonneg_left (hw i hi).2 (abs_nonneg _)).trans hSmall
    _ = Real.exp (∑ i ∈ P, r i * (t * w i) ^ 2) := (Real.exp_sum _ _).symm
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      rw [Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_le_sum
      intro i hi
      have hScale := mul_nonneg (mul_nonneg (hr i hi).1 (hw i hi).1) (sq_nonneg t)
      calc
        _ = (r i * w i * t ^ 2) * w i := by ring
        _ ≤ (r i * w i * t ^ 2) * b := mul_le_mul_of_nonneg_left (hw i hi).2 hScale
        _ = _ := by ring

/-- Expansion of the exact product expectation over all Bernoulli outcome masks. -/
theorem bernoulliProduct_eq {ι : Type*} [DecidableEq ι] (P : Finset ι) (r w : ι → ℝ) (t : ℝ) :
    (∏ i ∈ P, bernoulliFactor (r i) (w i) t) =
      ∑ S ∈ P.powerset,
        ((∏ i ∈ S, r i) * ∏ i ∈ P \ S, (1 - r i)) *
          Real.exp (t * ((∑ i ∈ S, w i * (1 - r i)) + ∑ i ∈ P \ S, w i * (0 - r i))) := by
  simp only [bernoulliFactor, add_comm ((1 - _) * Real.exp _)]
  rw [Finset.prod_add]
  apply Finset.sum_congr rfl
  intro S hS
  rw [mul_add, Real.exp_add, Finset.mul_sum, Finset.mul_sum, Real.exp_sum, Real.exp_sum]
  simp only [Finset.prod_mul_distrib, mul_assoc]
  ac_rfl

/-- A finite absolute-moment bound directly from the two exponential moments. -/
theorem moment_le_of_exponentials {ι : Type*} (sample : Finset ι) (mass load : ι → ℝ)
    (n : ℕ) (t bound : ℝ) (ht : 0 < t) (hMass : ∀ a ∈ sample, 0 ≤ mass a)
    (hPlus : ∑ a ∈ sample, mass a * Real.exp (t * load a) ≤ bound)
    (hMinus : ∑ a ∈ sample, mass a * Real.exp (-(t * load a)) ≤ bound) :
    ∑ a ∈ sample, mass a * |load a| ^ n ≤
      (n.factorial : ℝ) / t ^ n * (2 * bound) := by
  have hT := pow_pos ht n
  have hFact : 0 < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  let c := (n.factorial : ℝ) / t ^ n
  have hc : 0 ≤ c := (div_pos hFact hT).le
  have hPoint (a : ι) : |load a| ^ n ≤
      c * (Real.exp (t * load a) + Real.exp (-(t * load a))) := by
    have h₁ : |load a| ^ n ≤ c * Real.exp (t * |load a|) := by
      dsimp [c]
      rw [div_mul_eq_mul_div]
      apply (le_div_iff₀ hT).mpr
      rw [← mul_pow, mul_comm (|load a|)]
      have hh := Real.pow_div_factorial_le_exp (t * |load a|) (mul_nonneg ht.le (abs_nonneg (load a))) n
      simpa only [mul_comm (Real.exp _)] using (div_le_iff₀ hFact).mp hh
    apply h₁.trans (mul_le_mul_of_nonneg_left _ hc)
    rcases le_or_gt 0 (load a) with ha | ha
    · rw [abs_of_nonneg ha]
      exact le_add_of_nonneg_right (Real.exp_nonneg _)
    · rw [abs_of_neg ha, mul_neg]
      exact le_add_of_nonneg_left (Real.exp_nonneg _)
  calc
    _ ≤ ∑ a ∈ sample, mass a * (c * (Real.exp (t * load a) + Real.exp (-(t * load a)))) :=
      Finset.sum_le_sum fun a ha => mul_le_mul_of_nonneg_left (hPoint a) (hMass a ha)
    _ = c * ((∑ a ∈ sample, mass a * Real.exp (t * load a)) +
        ∑ a ∈ sample, mass a * Real.exp (-(t * load a))) := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a ha
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) hc

/-- Product-law probability of a Bernoulli subset. -/
def bernoulliMass {ι : Type*} [DecidableEq ι] (P S : Finset ι) (r : ι → ℝ) : ℝ :=
  (∏ i ∈ S, r i) * ∏ i ∈ P \ S, (1 - r i)

/-- Value of the centered Bernoulli sum on a subset. -/
def bernoulliLoad {ι : Type*} [DecidableEq ι] (P S : Finset ι) (r w : ι → ℝ) : ℝ :=
  (∑ i ∈ S, w i * (1 - r i)) + ∑ i ∈ P \ S, w i * (0 - r i)

/-- Direct factorial moment estimate under the exact finite Bernoulli product law. -/
theorem bernoulli_moment_le {ι : Type*} [DecidableEq ι] (P : Finset ι)
    (r w : ι → ℝ) (b t : ℝ) (n : ℕ) (ht : 0 < t)
    (hr : ∀ i ∈ P, r i ∈ Set.Icc 0 1) (hw : ∀ i ∈ P, w i ∈ Set.Icc 0 b)
    (hSmall : t * b ≤ 1) :
    ∑ S ∈ P.powerset, bernoulliMass P S r * |bernoulliLoad P S r w| ^ n ≤
      (n.factorial : ℝ) / t ^ n * (2 * Real.exp (b * (∑ i ∈ P, w i * r i) * t ^ 2)) := by
  apply moment_le_of_exponentials _ _ _ n t _ ht
  · intro S hS
    have hSub := Finset.mem_powerset.mp hS
    apply mul_nonneg
    · exact Finset.prod_nonneg fun i hi => (hr i (hSub hi)).1
    · exact Finset.prod_nonneg fun i hi => sub_nonneg.mpr (hr i (Finset.mem_sdiff.mp hi).1).2
  · change (∑ S ∈ P.powerset, bernoulliMass P S r *
      Real.exp (t * bernoulliLoad P S r w)) ≤ _
    rw [show (∑ S ∈ P.powerset, bernoulliMass P S r * Real.exp (t * bernoulliLoad P S r w)) =
      ∏ i ∈ P, bernoulliFactor (r i) (w i) t from (bernoulliProduct_eq _ _ _ _).symm]
    exact bernoulliProduct_le _ _ _ _ _ hr hw (by simpa [abs_of_pos ht] using hSmall)
  · simp_rw [← neg_mul]
    change (∑ S ∈ P.powerset, bernoulliMass P S r *
      Real.exp (-t * bernoulliLoad P S r w)) ≤ _
    rw [show (∑ S ∈ P.powerset, bernoulliMass P S r * Real.exp (-t * bernoulliLoad P S r w)) =
      ∏ i ∈ P, bernoulliFactor (r i) (w i) (-t) from (bernoulliProduct_eq _ _ _ _).symm,
      ← neg_sq t]
    exact bernoulliProduct_le _ _ _ _ _ hr hw (by simpa [abs_of_pos ht] using hSmall)

end

#print axioms adaptiveMass_bound
#print axioms asymmetric_hinge
#print axioms background_identity
#print axioms sum_one_sided_tail
#print axioms split_discrepancy
#print axioms logweighted_bound
#print axioms supportedCount_bound
#print axioms squarefree_harmonic_bound
#print axioms squarefreeModuli_bound
#print axioms comparison_of_budgets
#print axioms centered_mask_expansion
#print axioms maskCoeff_l1_le
#print axioms centered_moment_discrepancy
#print axioms tuple_sum_discrepancy
#print axioms bernoulliFactor_le
#print axioms bernoulliProduct_le
#print axioms bernoulliProduct_eq
#print axioms moment_le_of_exponentials
#print axioms bernoulli_moment_le
end Erdos708.AdaptiveTransfer
