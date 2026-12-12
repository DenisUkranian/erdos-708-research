import SquareRootLimit
import ExactBudget

/-! Audit of the unrestricted ratio limit for positive intervals.
The interval starts at a positive integer and has length max A.
The budget is an upper bound on the number of chosen sites. -/
namespace Erdos708.IntegralBound
open Erdos708.CoverBudget Filter Real

#print PositiveSuffices
#print coverSizes
#print tau
#print gValues
#print g

#check tau_attained
#check g_isGreatest
#check g_exact_budget
#check g_eq_min_budget
#check error_bound
#check ratio_error
#check tendsto_ratio

example {n k : ℕ} (hn : 0 < n) : g n ≤ k ↔ PositiveSuffices n k :=
  g_exact_budget hn

example (n : ℕ) (hn : 0 < n) :
    ‖2*(n:ℝ) - (g n:ℝ)‖ < √6 * √(n:ℝ) :=
  error_bound n hn

example {ε : ℝ} (he : 0 < ε) (n : ℕ) (hn : 6 ≤ ε^2 * (n:ℝ)) :
    0 < 2 - (g n:ℝ) / n ∧ 2 - (g n:ℝ) / n < ε :=
  ratio_error he n hn

example : Tendsto (fun n : ℕ => (g n:ℝ) / n) atTop (nhds 2) :=
  tendsto_ratio

/-- The infimum in the budget formulation is attained for every positive n. -/
theorem min_positive_budget_isLeast (n : ℕ) (hn : 0 < n) :
    IsLeast {k : ℕ | PositiveSuffices n k} (sInf {k : ℕ | PositiveSuffices n k}) := by
  rw [← g_eq_min_budget n hn]
  exact ⟨(g_exact_budget hn).mp le_rfl, fun _ h => (g_exact_budget hn).mpr h⟩

/-- The least uniform budget for all positive intervals is asymptotic to 2n. -/
theorem tendsto_min_positive_budget_ratio :
    Tendsto (fun n : ℕ => ((sInf {k : ℕ | PositiveSuffices n k} : ℕ) : ℝ) / n)
      atTop (nhds 2) := by
  apply tendsto_ratio.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [g_eq_min_budget n hn]

#check min_positive_budget_isLeast
#check tendsto_min_positive_budget_ratio
#print axioms tau_attained
#print axioms g_isGreatest
#print axioms g_exact_budget
#print axioms g_eq_min_budget
#print axioms error_bound
#print axioms ratio_error
#print axioms tendsto_ratio
#print axioms min_positive_budget_isLeast
#print axioms tendsto_min_positive_budget_ratio

open Finset

/-- The same uniform budget, allowing all integer translates. -/
def SignedSuffices (n k : ℕ) : Prop :=
  ∀ A : Finset ℕ, A.card = n → (∀ a ∈ A, 2 ≤ a) → ∀ s : ℤ,
    ∃ B : Finset ℤ, B ⊆ Ioc s (s + (A.sup id : ℕ)) ∧ B.card ≤ k ∧
      (↑(∏ a ∈ A, a) : ℤ) ∣ ∏ b ∈ B, b

private theorem g_pos_limit (n : ℕ) (hn : 0 < n) : 0 < g n := by
  have one : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have sq : √(6*(n:ℝ)) < 2*n + 1/2 := by
    apply (Real.sqrt_lt (by positivity) (by positivity)).mpr
    nlinarith [mul_nonneg (show 0 ≤ (n:ℝ)-1 by linarith) (Nat.cast_nonneg (α := ℝ) n)]
  have hg : 0 < (g n:ℝ) := by linarith [g_sqrt_lower n hn]
  exact_mod_cast hg

private theorem signed_g (n : ℕ) (hn : 0 < n) : SignedSuffices n (g n) := by
  intro A hc lo s
  let M := A.sup id
  have pos (t : ℕ) : ∃ B ⊆ Ioc t (t+M), B.card ≤ g n ∧
      (∏ a ∈ A, a) ∣ ∏ b ∈ B, b := by
    obtain ⟨B,sub,c,d⟩ := (g_exact_budget hn).mp (le_refl (g n)) A hc lo (t+1) (by omega)
    refine ⟨B,?_,c,d⟩
    intro b h
    have i := mem_Ico.mp (sub h)
    change t+1 ≤ b ∧ b < t+1+M at i
    rw [mem_Ioc]
    omega
  have gp := g_pos_limit n hn
  change ∃ B ⊆ Ioc s (s+M), B.card ≤ g n ∧ (↑(∏ a ∈ A, a) : ℤ) ∣ ∏ b ∈ B, b
  by_cases hz : 0 ∈ Ioc s (s+M)
  · exact ⟨{0}, singleton_subset_iff.mpr hz, by simp; omega, by simp⟩
  rw [mem_Ioc] at hz
  by_cases hs : 0 ≤ s
  · obtain ⟨B,sub,card,div⟩ := pos s.toNat
    refine ⟨B.image (fun b : Nat => (b : Int)), ?_, card_image_le.trans card, ?_⟩
    · intro y hy
      obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
      have := mem_Ioc.mp (sub hb)
      rw [mem_Ioc]
      omega
    · rw [prod_image (by intro x _ y _ h; simpa using h : Set.InjOn (fun b : Nat => (b : Int)) ↑B)]
      simpa only [Nat.cast_prod] using Int.natCast_dvd_natCast.mpr div
  · obtain ⟨B,sub,card,div⟩ := pos (-s-M-1).toNat
    refine ⟨B.image (fun b : Nat => -(b : Int)), ?_, card_image_le.trans card, ?_⟩
    · intro y hy
      obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
      have := mem_Ioc.mp (sub hb)
      rw [mem_Ioc]
      omega
    · rw [prod_image (by intro x _ y _ h; simpa using h : Set.InjOn (fun b : Nat => -(b : Int)) ↑B)]
      have he : (fun b : Nat => -(b : Int)) = (fun b : Nat => (-1 : Int) * b) := by
        funext b
        simp
      rw [he, prod_mul_distrib]
      apply dvd_mul_of_dvd_right
      simpa only [Nat.cast_prod] using Int.natCast_dvd_natCast.mpr div

/-- Allowing signed translates leaves the least uniform budget unchanged. -/
theorem g_signed_isLeast (n : ℕ) (hn : 0 < n) :
    IsLeast {k : ℕ | SignedSuffices n k} (g n) := by
  refine ⟨signed_g n hn,?_⟩
  intro k h
  obtain ⟨A,M,s,c,hm,b,e⟩ := (g_isGreatest n hn).1
  have top : A.sup id = M :=
    le_antisymm (Finset.sup_le (fun a ha => (b a ha).2)) (Finset.le_sup (f := id) hm)
  obtain ⟨B,sub,card,dvd⟩ := h A c (fun a ha => (b a ha).1) s
  rw [top] at sub
  have nz (x : ℤ) (hx : x ∈ B) : 0 ≤ x := by
    have := mem_Ioc.mp (sub hx)
    omega
  have inj : Set.InjOn Int.toNat (B : Set ℤ) := by
    intro x hx y hy eq
    have := nz x hx
    have := nz y hy
    omega
  rw [← e]
  apply le_trans _ (card_image_le (f := Int.toNat) |>.trans card)
  apply Nat.sInf_le (s := coverSizes A M s)
  refine ⟨B.image Int.toNat,?_,rfl,?_⟩
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    have := mem_Ioc.mp (sub hx)
    rw [mem_Ioc]
    omega
  · apply Int.natCast_dvd_natCast.mp
    have cast : (↑(∏ y ∈ B.image Int.toNat, y) : ℤ) = ∏ x ∈ B, x := by
      rw [prod_image inj, Nat.cast_prod]
      exact prod_congr rfl (fun x hx => Int.toNat_of_nonneg (nz x hx))
    rw [cast]
    exact dvd

theorem tendsto_signed_budget_ratio :
    Tendsto (fun n : ℕ => ((sInf {k : ℕ | SignedSuffices n k} : ℕ) : ℝ) / n)
      atTop (nhds 2) := by
  apply tendsto_ratio.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [(g_signed_isLeast n hn).csInf_eq]

#print SignedSuffices
#check g_signed_isLeast
#check tendsto_signed_budget_ratio
#print axioms g_signed_isLeast
#print axioms tendsto_signed_budget_ratio
end Erdos708.IntegralBound
