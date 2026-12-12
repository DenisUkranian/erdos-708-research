import RootDemand
import RootGap

namespace Erdos708.IntegralBound.Root
open Finset
noncomputable section

def bill (P : Finset ℕ) (z : ℕ → ℝ) (M s : ℕ) :=
  ∑ x ∈ Ioc s (s+M), max (mass P z x - 1) 0

def fees (P : Finset ℕ) (z : ℕ → ℝ) := ∑ p ∈ P, (1 - z p)

structure Prices (T M s k : ℕ) (z : ℕ → ℝ) : Prop where
  unit : ∀ p ∈ T.primeFactors, 0 ≤ z p ∧ z p ≤ 1
  scaled : Scaled T.primeFactors z
  lower : (k:ℝ) + bill T.primeFactors z M s ≤
    mass T.primeFactors z T + fees T.primeFactors z

theorem cast_price (P : Finset ℕ) (z : ℕ → ℝ) (D : ℤ) (u : ℕ → ℕ)
    (e : ∀ p ∈ P, (D:ℝ)*z p = u p) (x : ℕ) :
    (totalPrice P.toList u x : ℝ) = D * mass P z x := by
  unfold totalPrice mass
  rw [← List.sum_toFinset _ P.nodup_toList,toList_toFinset,Int.cast_sum,mul_sum]
  apply sum_congr rfl
  intro p hp
  rw [Int.cast_mul,Int.cast_natCast,Int.cast_natCast,← mul_assoc,e p hp,mul_comm]

theorem Demand.prices {A : Finset ℕ} {M s k T : ℕ}
    (h : Demand A M s k T) (b : ∀ a ∈ A, 2 ≤ a ∧ a ≤ M) (hm : 2401 ≤ M) :
    ∃ z, Prices T M s k z := by
  obtain ⟨a⟩ := h.vertex b hm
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

end
end Erdos708.IntegralBound.Root
