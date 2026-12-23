import Reduction17

/-! Obtaining an actual minimal demand, allocation and optimal scaled prices
for every least counterexample. The proof uses the finite table solver directly
so there is no lower bound on M. The conversion from the rational solution
to real prices follows RootPrices of the pinned development. -/
namespace Erdos708.IntegralBound
open private scaled_vertex_of_table from VertexLists

namespace Explicit
open Root Finset Article
noncomputable section

theorem vertex_all {A : Finset ℕ} {M s k T : ℕ} (h : Demand A M s k T)
    (b : ∀ a ∈ A, 2 ≤ a ∧ a ≤ M) : Nonempty (LPData M T (intervalList M s) (primesOf T)) := by
  have hd : T ∣ product (intervalList M s) := by
    apply h.divides.trans
    have t := full_supply A.toList M s A.nodup_toList (fun a ha => b a (mem_toList.mp ha))
    rwa [← list_product_eq _ A.nodup_toList,toList_toFinset] at t
  obtain ⟨a⟩ := scaled_vertex_of_table solve_table T (intervalList M s) (primesOf T)
    (List.nodup_range' 1) (nodup_toList _) (fun i hi => by
      have := List.mem_range'_1.mp hi
      omega) h.pos hd
  apply a.clear M
  intro p hp
  rw [primesOf,mem_toList,← Nat.support_factorization] at hp
  exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp)

theorem prices_all {A : Finset ℕ} {M s k T : ℕ}
    (h : Demand A M s k T) (b : ∀ a ∈ A, 2 ≤ a ∧ a ≤ M) :
    ∃ z, Prices T M s k z := by
  obtain ⟨a⟩ := vertex_all h b
  let P := T.primeFactors
  let z := fun p => (a.z p:ℝ) / a.D
  have dp : 0 < (a.D:ℝ) := by exact_mod_cast a.pos
  have e : ∀ p ∈ P, (a.D:ℝ)*z p = a.z p := fun p _ => mul_div_cancel₀ _ dp.ne'
  refine ⟨z,?_,⟨a.D,a.z,a.pos,e⟩,?_⟩
  · intro p hp
    have hi := a.zp p (mem_toList.mpr hp)
    exact ⟨div_nonneg (by positivity) dp.le,(div_le_one dp).mpr (by exact_mod_cast hi)⟩
  have r := h.lower.rounded h.pos a
  simp only [primesOf,entries,List.map_map,Function.comp_def,fee,ledgerEntry] at r
  rw [CapShift.cap_interval_sum,← List.sum_toFinset _ T.primeFactors.nodup_toList,toList_toFinset] at r
  have t := (Int.cast_le (R := ℝ)).mpr r
  simp only [hinge,Int.cast_add,Int.cast_mul,Int.cast_natCast,Int.cast_sum,Int.cast_sub,
    Int.cast_max,Int.cast_zero,cast_price T.primeFactors z a.D a.z e] at t
  apply le_of_mul_le_mul_left _ dp
  have eq : (a.D:ℝ) * fees P z = ∑ p ∈ P, ((a.D:ℝ) - a.z p) := by
    rw [fees,mul_sum]
    exact sum_congr rfl fun p hp => by rw [mul_sub,mul_one,e p hp]
  rw [mul_add,mul_add,eq]
  unfold bill
  simp only [mul_sum _ _ (a.D:ℝ),mul_max_of_nonneg _ _ dp.le,mul_sub,mul_one,mul_zero]
  unfold P at *
  linarith

variable {n M s T : ℕ} {A : Finset ℕ} {b : ℕ → ℕ} {z : ℕ → ℝ} {D : ℤ} {u : ℕ → ℕ}

theorem data_all (r : Obstruction n A M s) :
    ∃ T b z D u, Data n A M s T b z D u := by
  obtain ⟨T,d⟩ := r.toRecord.demand
  obtain ⟨b,a⟩ := allocate A T d.divides
  obtain ⟨z,h⟩ := prices_all d r.bound
  obtain ⟨D,u,p,e⟩ := h.scaled
  exact ⟨T,b,z,D,u,d,a,h,p,e⟩

/-- Both inequalities of (1) in the supplement, without an asymptotic threshold. -/
theorem initial_budget (r : Obstruction n A M s) (a : Data n A M s T b z D u) :
    cost T.primeFactors z M s / 2 ≤ gap T.primeFactors z M s ∧
    gap T.primeFactors z M s + stock T.primeFactors z M +
      shortfall A T.primeFactors z b ≤ (deficit n:ℝ) + fees T.primeFactors z := by
  constructor
  · have h := scaled_gap T.primeFactors z M s
      (fun p m => (Nat.mem_primeFactors.mp m).1) a.prices.scaled
    linarith
  · exact a.prices.budget a.alloc r.size (fun i h => mem_Ioc.mpr
      ⟨(show 0 < 2 by decide).trans_le (r.bound i h).1,(r.bound i h).2⟩)

end
end Explicit
end Erdos708.IntegralBound
