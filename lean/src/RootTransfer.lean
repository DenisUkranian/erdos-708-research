import RootPrices
import RootCharge

namespace Erdos708.IntegralBound.Root
open Finset
noncomputable section

def loss (P : Finset ℕ) (z : ℕ → ℝ) (a : ℕ) :=
  layer (mass P z a) - layer (hotCapped P z a)

def stock (P : Finset ℕ) (z : ℕ → ℝ) (M : ℕ) :=
  ∑ a ∈ Ioc 0 M, loss P z a

theorem removed_le (P : Finset ℕ) (z : ℕ → ℝ) (M s : ℕ)
    (pr : ∀ p ∈ P, p.Prime) (sc : Scaled P z) :
    (∑ a ∈ Ioc 0 M, (mass P z a - hotCapped P z a)) ≤
     ∑ x ∈ Ioc s (s+M), (mass P z x - hotCapped P z x) := by
  obtain ⟨D,u,hd,e⟩ := sc
  have dp : 0 < (D:ℝ) := by exact_mod_cast hd
  have cap (x : ℕ) : (siteCap D P.toList u x : ℝ) = D * hotCapped P z x := by
    unfold siteCap hotCapped
    rw [← List.sum_toFinset _ P.nodup_toList, toList_toFinset, Int.cast_sum, mul_sum]
    apply sum_congr rfl
    intro p hp
    rw [Int.cast_min,Int.cast_mul,Int.cast_natCast,Int.cast_natCast,
      mul_min_of_nonneg _ _ dp.le,mul_one,← mul_assoc,e p hp,mul_comm]
  have h := site_loss_transfer M s D P.toList u hd (fun p hp => pr p (mem_toList.mp hp))
  rw [show List.range' 1 M = intervalList M 0 from rfl, CapShift.cap_interval_sum,
      CapShift.cap_interval_sum,zero_add] at h
  have b := (Int.cast_le (R := ℝ)).mpr h
  apply le_of_mul_le_mul_left _ dp
  simpa only [Int.cast_sum,Int.cast_sub,cast_price P z D u e,cap,mul_sum,mul_sub] using b

theorem capped_le (P : Finset ℕ) (z : ℕ → ℝ) (a : ℕ) :
    hotCapped P z a ≤ mass P z a := sum_le_sum fun _ _ => min_le_right _ _

theorem loss_nonneg (P : Finset ℕ) (z : ℕ → ℝ) (a : ℕ) : 0 ≤ loss P z a :=
  sub_nonneg.mpr (min_le_min le_rfl (max_le_max (sub_le_sub (capped_le P z a) le_rfl) le_rfl))

private theorem split_layer (x : ℝ) :
    max (x-1) 0 = layer x + max (x-2) 0 := by
  unfold layer
  rcases le_total x 2 with h|h
  · rw [min_eq_right (max_le (by linarith) zero_le_one),max_eq_right (sub_nonpos.mpr h),add_zero]
  · rw [max_eq_left (by linarith : 0 ≤ x-1),min_eq_left (by linarith),
      max_eq_left (by linarith : 0 ≤ x-2)]
    ring

theorem transfer (P : Finset ℕ) (z : ℕ → ℝ) (M s : ℕ)
    (pr : ∀ p ∈ P, p.Prime) (nn : ∀ p ∈ P, 0 ≤ z p) (sc : Scaled P z) :
    gap P z M s + stock P z M + (∑ a ∈ Ioc 0 M, max (mass P z a - 2) 0)
      ≤ bill P z M s := by
  have eq (x : ℕ) : max (mass P z x - 1) 0 = max (hotCapped P z x - 1) 0 +
      (mass P z x - hotCapped P z x) := by
    have l := cap_floor P z nn x
    have h := capped_le P z x
    rcases le_total 1 (mass P z x) with a|a
    · rw [min_eq_left a] at l
      rw [max_eq_left (sub_nonneg.mpr a),max_eq_left (sub_nonneg.mpr l)]
      ring
    · rw [min_eq_right a] at l
      rw [le_antisymm l h]
      ring
  have source (x : ℕ) : loss P z x + max (mass P z x - 2) 0 =
      max (hotCapped P z x - 2) 0 + (mass P z x - hotCapped P z x) := by
    unfold loss
    linarith [eq x,split_layer (mass P z x),split_layer (hotCapped P z x)]
  unfold gap stock bill excess
  rw [add_assoc,← sum_add_distrib]
  simp_rw [source,eq]
  rw [sum_add_distrib,sum_add_distrib]
  linarith [removed_le P z M s pr sc]
end
end Erdos708.IntegralBound.Root
