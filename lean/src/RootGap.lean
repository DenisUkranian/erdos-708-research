import WeightedCount
import StrictResult

namespace Erdos708.IntegralBound.Root
open Finset
noncomputable section

def excess (P : Finset ℕ) (z : ℕ → ℝ) (M : ℕ) :=
  ∑ a ∈ Ioc 0 M, max (hotCapped P z a - 2) 0

def gap (P : Finset ℕ) (z : ℕ → ℝ) (M s : ℕ) :=
  (∑ x ∈ Ioc s (s+M), max (hotCapped P z x - 1) 0) - excess P z M

def Scaled (P : Finset ℕ) (z : ℕ → ℝ) :=
  ∃ (D : ℤ) (u : ℕ → ℕ), 0 < D ∧ ∀ p ∈ P, (D:ℝ) * z p = u p

theorem comparison (P : Finset ℕ) (z : ℕ → ℝ) (M s : ℕ) (hm : 2401 ≤ M)
    (pr : ∀ p ∈ P, p.Prime) (pm : ∀ p ∈ P, p ≤ M)
    (hi : ∀ p ∈ P, z p ≤ 1) (sc : Scaled P z) :
    cost P z M s ≤ 2 * gap P z M s := by
  obtain ⟨D,u,hd,e⟩ := sc
  have dp : 0 < (D:ℝ) := by exact_mod_cast hd
  have cap (x : ℕ) : (siteCap D P.toList u x : ℝ) = D * hotCapped P z x := by
    unfold siteCap hotCapped
    rw [← List.sum_toFinset _ P.nodup_toList, toList_toFinset, Int.cast_sum, mul_sum]
    apply sum_congr rfl
    intro p hp
    rw [Int.cast_min,Int.cast_mul,Int.cast_natCast,Int.cast_natCast,
      mul_min_of_nonneg _ _ dp.le,mul_one,← mul_assoc,e p hp,mul_comm]
  have le (p) (h : p ∈ P.toList) : (u p : ℤ) ≤ D := by
    have hp := mem_toList.mp h
    have t : (u p : ℝ) ≤ D := by rw [← e p hp]; exact mul_le_of_le_one_right dp.le (hi p hp)
    exact_mod_cast t
  have a := capped_gap_proved M s D P.toList u hm hd P.nodup_toList
    (fun p h => pr _ (mem_toList.mp h)) (fun p h => pm _ (mem_toList.mp h)) le
  have eq : List.range' 1 M = intervalList M 0 := rfl
  rw [eq,CapShift.cap_interval_sum,CapShift.cap_interval_sum,CapShift.cap_interval_sum,zero_add] at a
  have b := (Int.cast_le (R := ℝ)).mpr a
  simp only [siteWeight,capped,hinge,Int.cast_add,Int.cast_mul,Int.cast_ofNat,Int.cast_sum,
    Int.cast_max,Int.cast_min,Int.cast_sub,Int.cast_zero,cap] at b
  apply le_of_mul_le_mul_left _ dp
  unfold cost gap excess
  rw [mul_left_comm (D:ℝ) 2, mul_sub (D:ℝ)]
  simp only [mul_sum _ _ (D:ℝ),mul_min_of_nonneg _ _ dp.le,mul_max_of_nonneg _ _ dp.le,
    mul_sub,mul_one,mul_zero,mul_comm (D:ℝ) 2]
  linarith

theorem gain_le (P : Finset ℕ) (z : ℕ → ℝ) (M s : ℕ) (hm : 2401 ≤ M)
    (pr : ∀ p ∈ P, p.Prime) (pm : ∀ p ∈ P, p ≤ M)
    (hi : ∀ p ∈ P, z p ≤ 1) (sc : Scaled P z) :
    gain P z M s ≤ gap P z M s + (excess P z M - excess (small P M) z M) := by
  have sub : small P M ⊆ P := filter_subset _ _
  have l := comparison (small P M) z M s hm (fun p h => pr p (sub h))
    (fun p h => pm p (sub h)) (fun p h => hi p (sub h)) (by
      obtain ⟨D,u,pos,e⟩ := sc
      exact ⟨D,u,pos,fun p h => e p (sub h)⟩)
  have c : 0 ≤ cost (small P M) z M s :=
    sum_nonneg fun _ _ => le_min (by norm_num) (le_max_right _ _)
  unfold gap at *
  rw [gain,sum_sub_distrib]
  linarith
end
end Erdos708.IntegralBound.Root
