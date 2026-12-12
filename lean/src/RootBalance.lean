import RootLedger
import RootEstimates

namespace Erdos708.IntegralBound.Root
open Finset Filter
noncomputable section

structure Data (n : ℕ) (A : Finset ℕ) (M s T : ℕ) (b : ℕ → ℕ)
    (z : ℕ → ℝ) (D : ℤ) (u : ℕ → ℕ) : Prop where
  demand : Demand A M s (g n) T
  alloc : Allocation A T b
  prices : Prices T M s (g n) z
  pos : 0 < D
  scale : ∀ p ∈ T.primeFactors, (D:ℝ)*z p = u p

variable {C n M s T : ℕ} {A : Finset ℕ} {b : ℕ → ℕ} {z : ℕ → ℝ} {D : ℤ} {u : ℕ → ℕ}

theorem Record.data (r : Record C n A M s) (hm : 2401 ≤ M) :
    ∃ T b z D u, Data n A M s T b z D u := by
  obtain ⟨T,d⟩ := r.demand
  obtain ⟨b,a⟩ := allocate A T d.divides
  obtain ⟨z,h⟩ := d.prices r.bound hm
  obtain ⟨D,u,p,e⟩ := h.scaled
  exact ⟨T,b,z,D,u,d,a,h,p,e⟩

def allowance (n M T : ℕ) (D : ℤ) (u : ℕ → ℕ) :=
  (deficit n:ℝ) + 2 + (remaining T.primeFactors M D u:ℝ) / D

/-- The retained part of the rounding inequality. No sieve or row
estimates enter this statement. -/
theorem Data.balance (a : Data n A M s T b z D u) (r : Record C n A M s) (hm : 2401 ≤ M) :
    gap T.primeFactors z M s / 3 + remainder T.primeFactors z M + extraLoss T.primeFactors z M +
      shortfall A T.primeFactors z b ≤ allowance n M T D u := by
  have p : ∀ q ∈ T.primeFactors, Nat.Prime q := fun _ h => (Nat.mem_primeFactors.mp h).1
  have hi := fun q h => (a.prices.unit q h).2
  have x := split_budget T.primeFactors M s z D u a.pos a.scale p hi
  have y := a.prices.budget a.alloc r.size (fun i h => mem_Ioc.mpr
    ⟨(show 0 < 2 by decide).trans_le (r.bound i h).1,(r.bound i h).2⟩)
  have l := comparison _ z M s hm p (a.demand.bound r.bound) hi a.prices.scaled
  unfold allowance
  linarith

theorem Data.low_le (a : Data n A M s T b z D u) (r : Record C n A M s) :
    ((low A T.primeFactors z).card:ℝ) ≤ 20 * shortfall A T.primeFactors z b := by
  let P := T.primeFactors
  have sub : low A P z ⊆ A := filter_subset _ _
  let f := fun i => max (2 - mass P z (b i)) 0
  have h : ∑ _i ∈ low A P z, (1:ℝ) ≤ ∑ i ∈ low A P z, 20 * f i := by
    apply sum_le_sum
    intro i hi
    obtain ⟨m,l⟩ := mem_filter.mp hi
    have t := mass_mono P z (fun q h => (a.prices.unit q h).1)
      ((show 0 < 2 by decide).trans_le (r.bound i m).1) (a.alloc.divides i m)
    unfold f
    linarith [le_max_left (2 - mass P z (b i)) 0]
  have le := sum_le_sum_of_subset_of_nonneg (f := f) sub (fun _ _ _ => le_max_right _ _)
  rw [← mul_sum,sum_const,nsmul_eq_mul,mul_one] at h
  exact h.trans (mul_le_mul_of_nonneg_left le (by norm_num))

/-- The open estimates concern the residual after rounding, localization
of high prime powers, and the existence of the sieve lists. -/
def ResidualEstimates : Prop :=
  ∀ᶠ C : ℕ in atTop, ∀ n A M s, Record C n A M s → M < (2*n)^5 →
    ∀ T b z D u, Data n A M s T b z D u →
    ∃ (k L : ℕ) (B : ℕ → Finset ℕ),
      100 * k ≤ n.sqrt ∧
      (∀ p ∈ T.primeFactors, ∀ j : ℕ, p^j ≤ M → 33/20 < z p * j → M / p^j ≤ k) ∧
      Lists T.primeFactors z M s L B ∧
      40 * allowance n M T D u ≤ (n:ℝ) ∧
      1200 * (1 + (L:ℝ)^2) *
        (allowance n M T D u - shortfall A T.primeFactors z b) ≤ (n.sqrt:ℝ)

theorem priceEstimates_of_residual (h : ResidualEstimates) : PriceEstimates := by
  unfold PriceEstimates
  unfold ResidualEstimates at h
  filter_upwards [h,eventually_ge_atTop 49] with C hc big
  intro n A M s r narrow
  have sub : A ⊆ Ioc 0 M := fun i m => mem_Ioc.mpr
    ⟨(show 0 < 2 by decide).trans_le (r.bound i m).1,(r.bound i m).2⟩
  have sz := card_le_card sub
  rw [r.size,Nat.card_Ioc] at sz
  have t := (Nat.pow_le_pow_left big 2).trans r.big.le
  have hm : 2401 ≤ M := by omega
  obtain ⟨T,b,z,D,u,a⟩ := r.data hm
  obtain ⟨k,L,B,w,loc,ls,sm,sl⟩ := hc n A M s r narrow T b z D u a
  have pr : ∀ p ∈ T.primeFactors, Nat.Prime p := fun _ m => (Nat.mem_primeFactors.mp m).1
  have pm := a.demand.bound r.bound
  have cp := comparison _ z M s hm pr pm (fun p m => (a.prices.unit p m).2) a.prices.scaled
  have cost0 : 0 ≤ cost T.primeFactors z M s :=
    sum_nonneg fun _ _ => le_min zero_le_one (le_max_right _ _)
  have rem0 : 0 ≤ remainder T.primeFactors z M :=
    sum_nonneg fun _ _ => le_max_right _ _
  have bal := a.balance r hm
  have extra := extra_nonneg T.primeFactors z M
  have extraMul := mul_nonneg (sq_nonneg (L:ℝ)) extra
  have diff : 0 ≤ allowance n M T D u - shortfall A T.primeFactors z b := by linarith
  have aux := mul_nonneg (sq_nonneg (L:ℝ)) diff
  have aux' := mul_le_mul_of_nonneg_left bal (sq_nonneg (L:ℝ))
  have aux'' := mul_nonneg (sq_nonneg (L:ℝ)) rem0
  refine ⟨T.primeFactors,z,k,pr,a.prices.unit,loc,?_,w,?_,pm,a.prices.scaled,?_,L,B,ls,?_⟩
  · have l : 2 * ((low A T.primeFactors z).card:ℝ) ≤ n := by linarith [a.low_le r]
    exact_mod_cast l
  all_goals linarith

theorem squareRootLaw_of_balance (h : ResidualEstimates) : SquareRootLaw :=
  squareRootLaw_of_estimates (priceEstimates_of_residual h)

end
end Erdos708.IntegralBound.Root
