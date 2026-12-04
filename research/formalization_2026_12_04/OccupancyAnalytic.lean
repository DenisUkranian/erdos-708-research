import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace Erdos708.OccupancyAnalytic

private theorem quadratic_lower (A B C t : ℝ)
    (hA : 0 ≤ A) (hB : 13 / 30 ≤ B) (hC : 0 ≤ C) :
    A * (B+C) - (15/13) * (A*C)^2 ≤ (A+t^2/2)*(B+C*max (1-t) 0) := by
  have hm := mul_nonneg (mul_nonneg hA hC) (sub_nonneg.mpr (le_max_left (1-t) 0))
  have he := mul_nonneg (mul_nonneg (div_nonneg (sq_nonneg t) (by norm_num : (0 : ℝ) ≤ 2)) hC)
    (le_max_right (1-t) 0)
  have hb := mul_nonneg (sub_nonneg.mpr hB) (sq_nonneg t)
  have hs := sq_nonneg (t-(30/13)*(A*C))
  nlinarith only [hm, he, hb, hs]

private theorem small_b (a : ℝ) (lo : 109/100 ≤ a) (hi : a ≤ 5/4) :
    201/200 ≤ (1+a)*(259/100-a)/3 := by
  nlinarith [mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr hi)]

private theorem low_a (a : ℝ) (lo : 4/5 ≤ a) (hi : a ≤ 1) :
    53/50 ≤ (1+a)*(1-47*a/100) := by
  nlinarith [mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr hi)]

private theorem high_a (a : ℝ) (lo : 1 ≤ a) (hi : a ≤ 5/4) :
    26103/26000 ≤
      (1+a)*(259/100-a)/3 - (15/13)*((1+a)*(129/100-a)/3)^2 := by
  let x := a-1
  have hx : 0 ≤ x := sub_nonneg.mpr lo
  have hu : x ≤ 1/4 := by dsimp [x]; linarith
  have bracket : 0 ≤ (2500*x^2+9175*x+13204)/19500 := by
    positivity
  have hprod := mul_nonneg (mul_nonneg hx (sub_nonneg.mpr hu)) bracket
  have hlin : 26103/26000 ≤
      19829/19500+4*x*(26103/26000-19829/19500) := by
    nlinarith only [hu]
  calc
    26103/26000 ≤ 19829/19500+4*x*(26103/26000-19829/19500) := hlin
    _ ≤ (19829/19500+4*x*(26103/26000-19829/19500)) +
        x*(1/4-x)*((2500*x^2+9175*x+13204)/19500) := le_add_of_nonneg_right hprod
    _ = (1+a)*(259/100-a)/3 - (15/13)*((1+a)*(129/100-a)/3)^2 := by
      dsimp [x]
      ring

/-- Numerical part of the analytic occupancy bound. The inputs are the mass
and half-budget pair constraints on the cost spectrum and the canonical
singleton lower bound. The overflow term may be any nonnegative real. -/
theorem analytic_occupancy
    (a b G t P₁ overflow : ℝ)
    (ha : 0 ≤ a) (hbmax : b ≤ 7/10)
    (hl : 3/2 ≤ a+b) (hu : a+b ≤ 17/10)
    (hG : G = 1+a+t^2/2)
    (hQuarter : 1+a+(max (a-7/10) 0)^2/2 ≤ G)
    (hP₁ : 0 ≤ P₁) (hOverflow : 0 ≤ overflow)
    (hSingleton : 41/100 ≤ b →
      (41/100)*max (1-a) 0 + (b-41/100)*max (1-t) 0 ≤ P₁) :
    1 + 1/4096 ≤ G*(1-(a+b)/3+(P₁+overflow)/3) := by
  have hbase : 13/30 ≤ 1-(a+b)/3 := by linarith
  have hg : 0 ≤ G := by rw [hG]; positivity
  have hg₁ : 1+a ≤ G := by rw [hG]; nlinarith [sq_nonneg t]
  have hfull : 1-(a+b)/3 ≤ 1-(a+b)/3+(P₁+overflow)/3 := by linarith
  have hmono := mul_le_mul_of_nonneg_left hfull hg
  by_cases hlarge : 5/4 ≤ a
  · have he : max (a-7/10) 0 = a-7/10 := max_eq_left (by linarith)
    have hs := mul_nonneg (show 0 ≤ a-5/4 by linarith)
      (show 0 ≤ (a-7/10)+(5/4-7/10) by linarith)
    rw [he] at hQuarter
    have hlow : (1+5/4+(5/4-7/10)^2/2) ≤ G := by
      nlinarith only [hQuarter, hlarge, hs]
    have h₁ := mul_le_mul_of_nonneg_right hlow (by norm_num : (0 : ℝ) ≤ 13/30)
    have h₂ := mul_le_mul_of_nonneg_left hbase hg
    nlinarith only [h₁, h₂, hmono]
  have hamax : a ≤ 5/4 := le_of_not_ge hlarge
  by_cases hs : b ≤ 41/100
  · have hamin : 109/100 ≤ a := by linarith
    have h₁ := small_b a hamin hamax
    have h₂ := mul_le_mul_of_nonneg_left
      (show (259/100-a)/3 ≤ 1-(a+b)/3 by linarith)
      (show 0 ≤ 1+a by linarith)
    have h₃ := mul_le_mul_of_nonneg_right hg₁ (show 0 ≤ 1-(a+b)/3 by linarith)
    nlinarith only [h₁, h₂, h₃, hmono]
  have hbig : 41/100 ≤ b := le_of_not_ge hs
  let B := 1-(a+b)/3+(41/100)*max (1-a) 0/3
  let C := (b-41/100)/3
  have hB : 13/30 ≤ B := by
    dsimp [B]
    linarith [le_max_right (1-a) 0]
  have hC : 0 ≤ C := by dsimp [C]; linarith
  have hbl : B+C*max (1-t) 0 ≤ 1-(a+b)/3+(P₁+overflow)/3 := by
    dsimp [B,C]
    linarith only [hSingleton hbig, hOverflow]
  have h₁ := quadratic_lower (1+a) B C t (by positivity) hB hC
  rw [← hG] at h₁
  have h₂ := mul_le_mul_of_nonneg_left hbl hg
  have hexp : B+C = 1-(a+41/100)/3+(41/100)*max (1-a) 0/3 := by
    dsimp [B,C]
    ring
  by_cases hlo : a ≤ 1
  · have ha₄ : 4/5 ≤ a := by linarith
    have he : max (1-a) 0 = 1-a := max_eq_left (by linarith)
    have he' : B+C = 1-47*a/100 := by rw [hexp,he]; ring
    have hr₀ : 0 ≤ (1+a)*C := mul_nonneg (by positivity) hC
    have hr : (1+a)*C ≤ 2*(29/300) := by
      apply mul_le_mul (show 1+a ≤ 2 by linarith)
      · dsimp [C]; linarith
      · exact hC
      · norm_num
    have hsq := mul_nonneg (sub_nonneg.mpr hr)
      (show 0 ≤ 2*(29/300)+(1+a)*C by linarith)
    have hh := low_a a ha₄ hlo
    rw [he'] at h₁
    nlinarith only [h₁, h₂, hh, hsq]
  have ha₁ : 1 ≤ a := le_of_not_ge hlo
  have he : max (1-a) 0 = 0 := max_eq_right (by linarith)
  have he' : B+C = (259/100-a)/3 := by rw [hexp,he]; ring
  have h₃ := high_a a ha₁ hamax
  have hr₀ : 0 ≤ (1+a)*C := mul_nonneg (by positivity) hC
  have hr : (1+a)*C ≤ (1+a)*(129/100-a)/3 := by
    calc
      (1+a)*C ≤ (1+a)*((129/100-a)/3) :=
        mul_le_mul_of_nonneg_left (by dsimp [C]; linarith) (show 0 ≤ 1+a by positivity)
      _ = _ := by ring
  have hsq := mul_nonneg (sub_nonneg.mpr hr)
    (show 0 ≤ (1+a)*(129/100-a)/3+(1+a)*C by linarith)
  rw [he'] at h₁
  nlinarith only [h₁, h₂, h₃, hsq]

/-- Integration over the two groups of upper-half heads. The smaller
head-cost group has mass at most 41/100. -/
theorem singleton_from_groups (a t b low high P₁ : ℝ)
    (hMass : low+high = b) (hLow : low ≤ 41/100)
    (hb : 41/100 ≤ b)
    (hP : low*max (1-a) 0 + high*max (max (1-a) 0) (max (1-t) 0) ≤ P₁) :
    (41/100)*max (1-a) 0 + (b-41/100)*max (1-t) 0 ≤ P₁ := by
  by_cases h : max (1-a) 0 ≤ max (1-t) 0
  · rw [max_eq_right h] at hP
    have hd := mul_nonneg (show 0 ≤ 41/100-low by linarith) (sub_nonneg.mpr h)
    have he := congrArg (· * max (1-t) 0) hMass
    nlinarith only [he, hP, hd]
  · have h' : max (1-t) 0 ≤ max (1-a) 0 := le_of_not_ge h
    rw [max_eq_left h'] at hP
    have hd := mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr h')
    have he := congrArg (· * max (1-a) 0) hMass
    nlinarith only [he, hP, hd]

/-- A half-budget includes every pair in the quarter-budget. -/
theorem quarter_from_mass (a q G : ℝ)
    (hq : 0 ≤ q) (hComplement : a-q ≤ 7/10)
    (hG : 1+a+q^2/2 ≤ G) :
    1+a+(max (a-7/10) 0)^2/2 ≤ G := by
  have h : max (a-7/10) 0 ≤ q := max_le (by linarith) hq
  have hd := mul_nonneg (sub_nonneg.mpr h)
    (show 0 ≤ q+max (a-7/10) 0 by positivity)
  nlinarith only [hG,hd]

def indicator (k j : ℕ) : ℝ := if k = j then 1 else 0

/-- A bound on the companion first moment makes the singleton mass large
within any group of rows having a distinguished marked head. -/
theorem singleton_from_first_moment
    {ι : Type*} (s : Finset ι) (p : ι → ℝ) (count : ι → ℕ) (c : ℝ)
    (hp : ∀ i ∈ s, 0 ≤ p i) (hHead : ∀ i ∈ s, 1 ≤ count i)
    (hComp : (∑ i ∈ s, p i * ((count i-1 : ℕ) : ℝ)) ≤
      (∑ i ∈ s, p i) * c) :
    (∑ i ∈ s, p i) * max (1-c) 0 ≤ ∑ i ∈ s, p i * indicator (count i) 1 := by
  have hmass : 0 ≤ ∑ i ∈ s, p i := Finset.sum_nonneg hp
  rw [mul_max_of_nonneg _ _ hmass, mul_zero]
  apply max_le
  · have hrow (i : ι) (hi : i ∈ s) :
        p i - p i*((count i-1 : ℕ) : ℝ) ≤ p i*indicator (count i) 1 := by
      have hi' := hHead i hi
      have h : 1 - ((count i-1 : ℕ) : ℝ) ≤ indicator (count i) 1 := by
        by_cases he : count i = 1
        · simp [indicator, he]
        · have hn : 1 ≤ count i-1 := by omega
          have hnr : (1 : ℝ) ≤ ((count i-1 : ℕ) : ℝ) := by exact_mod_cast hn
          simp only [indicator, he, if_false]
          linarith
      simpa only [mul_sub, mul_one] using mul_le_mul_of_nonneg_left h (hp i hi)
    have h := Finset.sum_le_sum hrow
    rw [Finset.sum_sub_distrib] at h
    linarith only [h,hComp]
  · refine Finset.sum_nonneg fun i hi => mul_nonneg (hp i hi) ?_
    unfold indicator
    split <;> positivity

/-- The lower and higher head-cost groups have disjoint membership because
a canonical row can contain at most one upper-half head. -/
theorem singleton_disjoint_groups
    {ι : Type*} (s lower higher : Finset ι) (p : ι → ℝ) (count : ι → ℕ) (a t : ℝ)
    (hp : ∀ i ∈ s, 0 ≤ p i)
    (hl : lower ⊆ s) (hh : higher ⊆ s) (hd : Disjoint lower higher)
    (hHead : ∀ i ∈ s, i ∈ lower ∨ i ∈ higher → 1 ≤ count i)
    (hLower : (∑ i ∈ lower, p i * ((count i-1 : ℕ) : ℝ)) ≤ (∑ i ∈ lower, p i) * a)
    (hHigher₁ : (∑ i ∈ higher, p i * ((count i-1 : ℕ) : ℝ)) ≤ (∑ i ∈ higher, p i) * a)
    (hHigher₂ : (∑ i ∈ higher, p i * ((count i-1 : ℕ) : ℝ)) ≤ (∑ i ∈ higher, p i) * t) :
    (∑ i ∈ lower, p i)*max (1-a) 0 +
      (∑ i ∈ higher, p i)*max (max (1-a) 0) (max (1-t) 0) ≤
      ∑ i ∈ s, p i*indicator (count i) 1 := by
  classical
  have pl (i : ι) (hi : i ∈ lower) : 0 ≤ p i := hp i (hl hi)
  have ph (i : ι) (hi : i ∈ higher) : 0 ≤ p i := hp i (hh hi)
  have hcl (i : ι) (hi : i ∈ lower) : 1 ≤ count i := hHead i (hl hi) (Or.inl hi)
  have hch (i : ι) (hi : i ∈ higher) : 1 ≤ count i := hHead i (hh hi) (Or.inr hi)
  have H₁ := singleton_from_first_moment lower p count a pl hcl hLower
  have H₂ := singleton_from_first_moment higher p count a ph hch hHigher₁
  have H₃ := singleton_from_first_moment higher p count t ph hch hHigher₂
  have hn : 0 ≤ ∑ i ∈ higher, p i := Finset.sum_nonneg ph
  rw [mul_max_of_nonneg _ _ hn]
  have hs : lower ∪ higher ⊆ s := Finset.union_subset hl hh
  have hsum : (∑ i ∈ lower ∪ higher, p i*indicator (count i) 1) ≤
      ∑ i ∈ s, p i*indicator (count i) 1 := by
    refine Finset.sum_le_sum_of_subset_of_nonneg hs fun i hi _ => mul_nonneg (hp i hi) ?_
    unfold indicator
    split <;> positivity
  rw [Finset.sum_union hd] at hsum
  exact (add_le_add H₁ (max_le H₂ H₃)).trans hsum

private theorem occupancy_identity_row (k : ℕ) :
    indicator k 0 + indicator k 1 + indicator k 2/3 =
      1 - (k : ℝ)/3 + (indicator k 1 + ((k-3 : ℕ) : ℝ))/3 := by
  by_cases h₀ : k = 0
  · subst k; norm_num [indicator]
  by_cases h₁ : k = 1
  · subst k; norm_num [indicator]
  by_cases h₂ : k = 2
  · subst k; norm_num [indicator]
  have h₃ : 3 ≤ k := by omega
  simp [indicator, h₀, h₁, h₂, Nat.cast_sub h₃]
  ring

/-- For any finite probability distribution, express the complement of the
marked occupancy charge using its mean, singleton mass and overflow. -/
theorem occupancy_identity
    {ι : Type*} (s : Finset ι) (p : ι → ℝ) (count : ι → ℕ)
    (hnorm : ∑ i ∈ s, p i = 1) :
    (∑ i ∈ s, p i * indicator (count i) 0) +
      (∑ i ∈ s, p i * indicator (count i) 1) +
      (∑ i ∈ s, p i * indicator (count i) 2)/3 =
    1 - (∑ i ∈ s, p i * (count i : ℝ))/3 +
      ((∑ i ∈ s, p i * indicator (count i) 1) +
        (∑ i ∈ s, p i * ((count i-3 : ℕ) : ℝ)))/3 := by
  have weighted (i : ι) :
      3*(p i * indicator (count i) 0) + 3*(p i * indicator (count i) 1) +
        p i * indicator (count i) 2 =
      3*p i - p i*(count i : ℝ) + p i*indicator (count i) 1 +
        p i*((count i-3 : ℕ) : ℝ) := by
    have h := congrArg (p i * ·) (occupancy_identity_row (count i))
    linarith only [h]
  have h := Finset.sum_congr rfl fun i (_ : i ∈ s) => weighted i
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, hnorm] at h
  linarith only [h]

/-- The two rational logarithmic enclosures used for the prime bands. -/
theorem log_band_bounds :
    Real.log 2 < 7/10 ∧ Real.log (3/2) < 41/100 := by
  constructor
  · apply (Real.log_lt_iff_lt_exp (by norm_num : (0 : ℝ) < 2)).2
    have h := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 7/10 by norm_num) 5
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    linarith only [h]
  · apply (Real.log_lt_iff_lt_exp (by norm_num : (0 : ℝ) < 3/2)).2
    have h := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 41/100 by norm_num) 4
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    linarith only [h]

/-- The occupancy inequality for finite weighted rows. The quarter-mass and
head-mass inequalities supply the arithmetic information on the spectrum. -/
theorem analytic_occupancy_rows
    {ι : Type*} (s : Finset ι) (p : ι → ℝ) (count : ι → ℕ)
    (a b q G low high : ℝ)
    (hp : ∀ i ∈ s, 0 ≤ p i) (hnorm : ∑ i ∈ s, p i = 1)
    (hmean : ∑ i ∈ s, p i * (count i : ℝ) = a+b)
    (ha : 0 ≤ a) (hbl : b ≤ Real.log 2)
    (hl : 3/2 ≤ a+b) (hu : a+b ≤ 17/10)
    (hq : 0 ≤ q) (hComplement : a-q ≤ Real.log 2)
    (hG : 1+a+q^2/2 ≤ G)
    (hGroups : low+high = b) (hLow : low ≤ Real.log (3/2))
    (hP : low*max (1-a) 0 +
      high*max (max (1-a) 0) (max (1-Real.sqrt (2*(G-1-a))) 0) ≤
        ∑ i ∈ s, p i * indicator (count i) 1) :
    1+1/4096 ≤ G * (
      (∑ i ∈ s, p i * indicator (count i) 0) +
      (∑ i ∈ s, p i * indicator (count i) 1) +
      (∑ i ∈ s, p i * indicator (count i) 2)/3) := by
  let t := Real.sqrt (2*(G-1-a))
  have harg : 0 ≤ 2*(G-1-a) := by nlinarith [sq_nonneg q]
  have heq : G = 1+a+t^2/2 := by
    have he := Real.sq_sqrt harg
    dsimp only [t]
    linarith only [he]
  rw [occupancy_identity s p count hnorm, hmean]
  refine analytic_occupancy a b G t _ _ ha (hbl.trans log_band_bounds.1.le)
    hl hu heq (quarter_from_mass a q G hq (hComplement.trans log_band_bounds.1.le) hG) ?_ ?_ ?_
  · apply Finset.sum_nonneg
    intro i hi
    apply mul_nonneg (hp i hi)
    unfold indicator
    split <;> positivity
  · exact Finset.sum_nonneg fun i hi => mul_nonneg (hp i hi) (Nat.cast_nonneg _)
  · intro hb
    exact singleton_from_groups a t b low high _ hGroups
      (hLow.trans log_band_bounds.2.le) hb hP

/-- The finite occupancy theorem with companion first-moment inputs and the
half-budget pair contribution. The arithmetic interpretation of these
inputs as limits of prime-divisor counts is separate. -/
theorem analytic_occupancy_from_moments
    {ι : Type*} (s lower higher : Finset ι) (p : ι → ℝ) (count : ι → ℕ)
    (a b q G : ℝ)
    (hp : ∀ i ∈ s, 0 ≤ p i) (hnorm : ∑ i ∈ s, p i = 1)
    (hmean : ∑ i ∈ s, p i * (count i : ℝ) = a+b)
    (ha : 0 ≤ a) (hb : b ≤ Real.log 2)
    (hl : 3/2 ≤ a+b) (hu : a+b ≤ 17/10)
    (hq : 0 ≤ q) (hComplement : a-q ≤ Real.log 2) (hG : 1+a+q^2/2 ≤ G)
    (hls : lower ⊆ s) (hhs : higher ⊆ s) (hd : Disjoint lower higher)
    (hHead : ∀ i ∈ s, i ∈ lower ∨ i ∈ higher → 1 ≤ count i)
    (hGroupMass : (∑ i ∈ lower, p i)+(∑ i ∈ higher, p i) = b)
    (hLowMass : ∑ i ∈ lower, p i ≤ Real.log (3/2))
    (hLower : (∑ i ∈ lower, p i * ((count i-1 : ℕ) : ℝ)) ≤ (∑ i ∈ lower, p i) * a)
    (hHigher₁ : (∑ i ∈ higher, p i * ((count i-1 : ℕ) : ℝ)) ≤ (∑ i ∈ higher, p i) * a)
    (hHigher₂ : (∑ i ∈ higher, p i * ((count i-1 : ℕ) : ℝ)) ≤
      (∑ i ∈ higher, p i) * Real.sqrt (2*(G-1-a))) :
    1+1/4096 ≤ G * (
      (∑ i ∈ s, p i*indicator (count i) 0) +
      (∑ i ∈ s, p i*indicator (count i) 1) +
      (∑ i ∈ s, p i*indicator (count i) 2)/3) := by
  apply analytic_occupancy_rows s p count a b q G _ _ hp hnorm hmean
    ha hb hl hu hq hComplement hG hGroupMass hLowMass
  exact singleton_disjoint_groups s lower higher p count a _ hp hls hhs hd hHead
    hLower hHigher₁ hHigher₂

/-- The positive margin survives subtraction of the Selberg empty-event bound. -/
theorem occupancy_empty_gap (G canonical shifted : ℝ) (hG : 0 < G)
    (hProduct : 1+1/4096 ≤ G*canonical) (hSieve : shifted ≤ 1/G) :
    1/(4096*G) ≤ canonical-shifted := by
  have hs := (le_div_iff₀ hG).mp hSieve
  apply (div_le_iff₀ (show 0 < 4096*G by positivity)).2
  nlinarith only [hs,hProduct]

/-- Unit charge at three hits and two-thirds of a unit at two hits. -/
noncomputable def occupancyCharge (k : ℕ) : ℝ := if 3 ≤ k then 1 else (2/3)*indicator k 2

/-- Indicator of at least one hit. -/
def hit (k : ℕ) : ℝ := if k = 0 then 0 else 1

private theorem charge_bound (k : ℕ) :
    3*occupancyCharge k ≤ (k : ℝ)-indicator k 1 := by
  by_cases he : 3 ≤ k
  · have hc : (3 : ℝ) ≤ k := by exact_mod_cast he
    have h1 : k ≠ 1 := by omega
    norm_num [occupancyCharge, he, indicator, h1, hc]
  have hz : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases hz with h | h | h <;> subst k <;> norm_num [occupancyCharge, indicator]

private theorem hit_bonferroni (k : ℕ) :
    3*(k : ℝ)-(k : ℝ)^2 ≤ 2*hit k := by
  rcases Nat.eq_zero_or_pos k with h | h
  · subst k; norm_num [hit]
  have hn : k ≠ 0 := by omega
  rw [hit, if_neg hn]
  by_cases hk : k = 1
  · subst k; norm_num
  have h2 : (2 : ℝ) ≤ k := by exact_mod_cast (show 2 ≤ k by omega)
  have hh := mul_nonneg (show 0 ≤ (k : ℝ)-1 by linarith) (sub_nonneg.mpr h2)
  nlinarith only [hh]

private theorem hit_quadratic (a : ℝ) (k : ℕ) :
    2*(1+a)*(k : ℝ) ≤ (k : ℝ)^2+(1+a)^2*hit k := by
  by_cases h : k = 0
  · subst k; norm_num [hit]
  · rw [hit, if_neg h, mul_one]
    nlinarith only [sq_nonneg ((k : ℝ)-(1+a))]

/-- Chen's low-intensity case after taking the arithmetic limits of the
target small-prime moments and the canonical upper-half singleton mass. -/
theorem low_intensity_from_moments
    {ι κ : Type*} (xs : Finset ι) (ys : Finset κ)
    (px : ι → ℝ) (py : κ → ℝ) (kx : ι → ℕ) (ky : κ → ℕ) (a b : ℝ)
    (hpx : ∀ i ∈ xs, 0 ≤ px i) (hpy : ∀ i ∈ ys, 0 ≤ py i)
    (ha : 0 ≤ a) (hl : a+b ≤ 3/2)
    (hxmean : ∑ i ∈ xs, px i*(kx i : ℝ) = a+b)
    (hysmean : ∑ i ∈ ys, py i*(ky i : ℝ) = a)
    (hyssecond : ∑ i ∈ ys, py i*(ky i : ℝ)^2 ≤ a+a^2)
    (hsingleton : b*max (1-a) 0 ≤ ∑ i ∈ xs, px i*indicator (kx i) 1) :
    (∑ i ∈ xs, px i*occupancyCharge (kx i)) ≤ ∑ i ∈ ys, py i*hit (ky i) := by
  have xrow (i : ι) (hi : i ∈ xs) :
      3*(px i*occupancyCharge (kx i)) ≤ px i*(kx i : ℝ)-px i*indicator (kx i) 1 := by
    have h := mul_le_mul_of_nonneg_left (charge_bound (kx i)) (hpx i hi)
    nlinarith only [h]
  have hsrc := Finset.sum_le_sum xrow
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, hxmean] at hsrc
  by_cases ha' : a ≤ 1
  · have yrow (i : κ) (hi : i ∈ ys) :
        3*(py i*(ky i : ℝ))-py i*(ky i : ℝ)^2 ≤ 2*(py i*hit (ky i)) := by
      have h := mul_le_mul_of_nonneg_left (hit_bonferroni (ky i)) (hpy i hi)
      nlinarith only [h]
    have ht := Finset.sum_le_sum yrow
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, hysmean] at ht
    rw [max_eq_left (by linarith)] at hsingleton
    have hd := mul_nonneg ha (show 0 ≤ 2-b-3*a/2 by linarith)
    nlinarith only [hsrc, ht, hyssecond, hsingleton, hd]
  have ha₁ : 1 ≤ a := le_of_not_ge ha'
  have hz : 0 ≤ ∑ i ∈ xs, px i*indicator (kx i) 1 := by
    apply Finset.sum_nonneg
    intro i hi
    refine mul_nonneg (hpx i hi) ?_
    unfold indicator
    split <;> positivity
  have hsource : (∑ i ∈ xs, px i*occupancyCharge (kx i)) ≤ 1/2 := by
    linarith only [hl,hsrc,hz]
  have hw (i : κ) (hi : i ∈ ys) : 2*(1+a)*(py i*(ky i : ℝ)) ≤
      py i*(ky i : ℝ)^2+(1+a)^2*(py i*hit (ky i)) := by
    have h := mul_le_mul_of_nonneg_left (hit_quadratic a (ky i)) (hpy i hi)
    nlinarith only [h]
  have h := Finset.sum_le_sum hw
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hysmean] at h
  have heta := mul_nonneg (sub_nonneg.mpr ha₁) (show 0 ≤ 1+a by positivity)
  have htarget : (1+a)^2*(1/2) ≤ (1+a)^2*(∑ i ∈ ys, py i*hit (ky i)) := by
    nlinarith only [h,hyssecond,heta]
  exact hsource.trans (le_of_mul_le_mul_left htarget (by positivity))

#print axioms analytic_occupancy
#print axioms singleton_from_groups
#print axioms quarter_from_mass
#print axioms singleton_from_first_moment
#print axioms singleton_disjoint_groups
#print axioms occupancy_identity
#print axioms log_band_bounds
#print axioms analytic_occupancy_rows
#print axioms analytic_occupancy_from_moments
#print axioms occupancy_empty_gap
#print axioms low_intensity_from_moments

end Erdos708.OccupancyAnalytic
