import FullLimit
import IndependentUpperBridge
import WideIntervalUpper

namespace Erdos708.Article

open Finset Filter CoverBudget IndependentUpperBridge IntervalLevelCover WideIntervalUpper

/-- The length range left after the two elementary exact interval covers. -/
def MiddleLength (n M : ℕ) : Prop := 2*n < M ∧ M < 2*n^3

/-- Uniform comparison at positive density, restricted to the remaining lengths. -/
def PositiveDensityMiddle : Prop :=
  ∀ ε > (0:ℝ), ∀ ρ > (0:ℝ), ∃ N : ℕ, ∀ (A : Finset ℕ) (M s : ℕ),
    A ⊆ Ioc 0 M → N ≤ A.card → ρ*M ≤ (A.card:ℝ) → MiddleLength A.card M →
    ∃ B ⊆ Ioc s (s+M), (B.card:ℝ) ≤ (2+ε)*A.card ∧ (∏ a ∈ A,a) ∣ ∏ b ∈ B,b

private theorem cover_whole_interval {A : Finset ℕ} {s M : ℕ} (hA : A ⊆ Ioc 0 M) :
    (∏ a ∈ A,a) ∣ ∏ b ∈ Ioc s (s+M), b := by
  apply productOfLevelCover A (Ioc s (s+M))
    (fun a ha => (mem_Ioc.mp (hA ha)).1.ne')
    (fun b hb => (Nat.zero_le s |>.trans_lt (mem_Ioc.mp hb).1).ne')
  intro p prime j _
  exact (card_le_card (filter_subset_filter _ hA)).trans (intervalCapacity s M p prime j)

/-- The two remaining middle-length comparisons imply the upper asymptotic. -/
theorem upper_asymptotic_of_middle
    (sparse : SmallPrimeSparseFractionalOn MiddleLength)
    (dense : PositiveDensityMiddle) : UpperAsymptotic := by
  intro ε hε
  obtain ⟨ρ, hρ, N₁, hsparse⟩ := sparse_upper_from_fractional_on sparse ε hε
  obtain ⟨N₂, hdense⟩ := dense ε hε ρ hρ
  filter_upwards [eventually_ge_atTop (max N₁ N₂)] with n hn
  have nonnegative : 0 ≤ (2+ε)*(n:ℝ) := by positivity
  refine ⟨⌊(2+ε)*(n:ℝ)⌋₊, Nat.floor_le nonnegative, ?_⟩
  intro A hcard amin start hstart
  let M := A.sup id
  let s := start-1
  have translate : Ioc s (s+M) = Ico start (start+M) := by
    ext b
    simp only [mem_Ioc,mem_Ico,s]
    omega
  rw [← translate]
  have source : A ⊆ Ioc 0 M := fun a ha => mem_Ioc.mpr
    ⟨(by have := amin a ha; omega), le_sup (f := id) ha⟩
  have exactCost (m : ℕ) (hm : m ≤ 2*A.card) : (m:ℝ) ≤ (2+ε)*A.card := by
    have hh : (m:ℝ) ≤ 2*(A.card:ℝ) := by exact_mod_cast hm
    nlinarith only [hh, show 0 ≤ ε*(A.card:ℝ) by positivity]
  have cover : ∃ B ⊆ Ioc s (s+M), (B.card:ℝ) ≤ (2+ε)*A.card ∧
      (∏ a ∈ A,a) ∣ ∏ b ∈ B,b := by
    by_cases short : M ≤ 2*A.card
    · refine ⟨_, subset_rfl, exactCost _ ?_, cover_whole_interval source⟩
      simpa [Nat.card_Ioc] using short
    by_cases wide : 2*A.card^3 ≤ M
    · obtain ⟨B, hB, cost, dvd⟩ := cover_wide_interval (s := s) source wide
      exact ⟨B, hB, exactCost _ cost, dvd⟩
    have middle : MiddleLength A.card M := ⟨lt_of_not_ge short,lt_of_not_ge wide⟩
    by_cases density : (A.card:ℝ) ≤ ρ*M
    · exact hsparse A M s source (hcard.symm ▸ (le_max_left N₁ N₂).trans hn) density middle
    · exact hdense A M s source (hcard.symm ▸ (le_max_right N₁ N₂).trans hn)
        (le_of_lt (lt_of_not_ge density)) middle
  obtain ⟨B,hB,cost,dvd⟩ := cover
  refine ⟨B,hB,Nat.le_floor ?_,dvd⟩
  simpa only [hcard] using cost

/-- The same two middle-length inputs suffice for the full limit. -/
theorem tendsto_ratio_of_middle
    (sparse : SmallPrimeSparseFractionalOn MiddleLength)
    (dense : PositiveDensityMiddle) :
    Tendsto (fun n : ℕ => (g n:ℝ)/n) atTop (nhds 2) :=
  tendsto_ratio_of_upper (upper_asymptotic_of_middle sparse dense)

#print axioms upper_asymptotic_of_middle
#print axioms tendsto_ratio_of_middle

end Erdos708.Article
