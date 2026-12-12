import RootThirds
import RootBudget
import StockBudget

namespace Erdos708.IntegralBound.Root
open Finset
noncomputable section

private theorem scale_layer (D : ℤ) (hd : 0 < D) (v : ℤ) (w : ℝ)
    (e : (v:ℝ) = D*w) : (capped D v : ℝ) = D * layer w := by
  have dp : 0 ≤ (D:ℝ) := by exact_mod_cast hd.le
  simp only [capped,hinge,layer,Int.cast_min,Int.cast_max,Int.cast_sub,Int.cast_zero,e,
    mul_min_of_nonneg _ _ dp,mul_max_of_nonneg _ _ dp,mul_sub,mul_one,mul_zero]

theorem pure_le_stock (M : ℕ) (D : ℤ) (ps : List ℕ) (u : ℕ → ℕ) (p : ℕ) (w : ℝ)
    (hd : 0 < D) (m : p ∈ ps) (pr : p.Prime) (hi : (u p:ℤ) ≤ D)
    (e : (D:ℝ)*w = u p) :
    (D:ℝ) * pure p M w ≤ stockSum M D ps u p := by
  apply le_trans _ (Int.cast_le.mpr ((stock_parts_le M D ps u p hi).2 p m))
  let S := (Icc 1 M).filter (fun j => p^j ≤ M)
  let R := (List.range' 2 (M-1)).toFinset
  let f := fun j : ℕ => (D:ℝ) * layer (w*j)
  have dp : 0 < (D:ℝ) := by exact_mod_cast hd
  have one : f 1 = 0 := by
    have h : w ≤ 1 := le_of_mul_le_mul_left (by
      rw [e,mul_one]
      exact_mod_cast hi) dp
    simp [f,layer,max_eq_right (sub_nonpos.mpr h)]
  rw [pure,mul_sum,stockBase,← List.sum_toFinset _ (List.nodup_range' 1),Int.cast_sum]
  change (∑ j ∈ S, f j) ≤ ∑ j ∈ R, (stockTerm M D u p p j : ℝ)
  have erase : ∑ j ∈ S.erase 1, f j = ∑ j ∈ S, f j := by
    by_cases m1 : 1 ∈ S
    · simpa only [one,add_zero] using sum_erase_add S f m1
    · rw [erase_eq_of_notMem m1]
  rw [← erase]
  have sub : S.erase 1 ⊆ R := by
    intro j hj
    obtain ⟨ne,h⟩ := mem_erase.mp hj
    obtain ⟨i,fit⟩ := mem_filter.mp h
    have l := (mem_Icc.mp i).1
    exact List.mem_toFinset.mpr (mem_stock_range pr.two_le (by omega) fit)
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (f := fun j => (stockTerm M D u p p j:ℝ))
    sub (by
      intro j _ _
      change (0:ℝ) ≤ (stockTerm M D u p p j : ℝ)
      suffices v : 0 ≤ stockTerm M D u p p j by exact_mod_cast v
      simp only [stockTerm,capped,hinge]
      split <;> omega))
  apply sum_le_sum
  intro j h
  have fit := (mem_filter.mp (mem_erase.mp h).2).2
  rw [stockTerm,if_pos rfl,if_pos fit]
  exact (scale_layer D hd _ (w*j) (by
    rw [Int.cast_mul,Int.cast_natCast,Int.cast_natCast,← mul_assoc,e,mul_comm])).symm.le

def remaining (P : Finset ℕ) (M : ℕ) (D : ℤ) (u : ℕ → ℕ) :=
  ((entries M D P.toList u).map (residual D)).sum

def extraLoss (P : Finset ℕ) (z : ℕ → ℝ) (M : ℕ) := ∑ i ∈ twiceRepeated M, loss P z i

theorem extra_nonneg (P : Finset ℕ) (z : ℕ → ℝ) (M : ℕ) : 0 ≤ extraLoss P z M :=
  sum_nonneg fun i _ => loss_nonneg P z i

theorem split_budget (P : Finset ℕ) (M s : ℕ) (z : ℕ → ℝ) (D : ℤ) (u : ℕ → ℕ)
    (hd : 0 < D) (e : ∀ p ∈ P, (D:ℝ)*z p = u p)
    (pr : ∀ p ∈ P, p.Prime) (hi : ∀ p ∈ P, z p ≤ 1) :
    fees P z + remainder P z M + extraLoss P z M ≤ stock P z M + cost P z M s / 3 + 2 +
      (remaining P M D u : ℝ) / D := by
  have dp : 0 < (D:ℝ) := by exact_mod_cast hd
  have nd := P.nodup_toList
  have pl := fun p hp => pr p (mem_toList.mp hp)
  have up (p) (m : p ∈ P.toList) : (u p:ℤ) ≤ D := by
    have h := mem_toList.mp m
    have a : (u p:ℝ) ≤ D := by rw [← e p h]; exact mul_le_of_le_one_right dp.le (hi p h)
    exact_mod_cast a
  have cap (x : ℕ) : (siteCap D P.toList u x : ℝ) = D * hotCapped P z x := by
    unfold siteCap hotCapped
    rw [← List.sum_toFinset _ nd, toList_toFinset, Int.cast_sum, mul_sum]
    apply sum_congr rfl
    intro p hp
    rw [Int.cast_min,Int.cast_mul,Int.cast_natCast,Int.cast_natCast,
      mul_min_of_nonneg _ _ dp.le,mul_one,← mul_assoc,e p hp,mul_comm]
  have site (x : ℕ) : (siteWeight D P.toList u x:ℝ) = D * layer (hotCapped P z x) :=
    scale_layer _ hd _ _ (cap x)
  have st := double_budget M D P.toList u hd nd pl up
  rw [show List.range' 1 M = intervalList M 0 from rfl,CapShift.cap_interval_sum,zero_add,
    ← List.sum_toFinset _ nd,toList_toFinset] at st
  have stockLe : (∑ p ∈ P, (stockSum M D P.toList u p:ℝ)) + D * extraLoss P z M ≤ D * stock P z M := by
    have a := (Int.cast_le (R := ℝ)).mpr st
    simp only [Int.cast_add,Int.cast_sum,priceGap,Int.cast_sub,site,
      fun x => scale_layer _ hd _ _ (cast_price P z D u e x)] at a
    simpa only [stock,extraLoss,loss,mul_sum,mul_sub] using a
  let es := entries M D P.toList u
  have wit : 3 * (((es.map (witness D)).sum:ℤ):ℝ) ≤ D * cost P z M s + 6*(D:ℝ) := by
    have w := witness_thirds M s D P.toList u hd nd pl up
    rw [CapShift.cap_interval_sum] at w
    have a := (Int.cast_le (R := ℝ)).mpr w
    simpa only [Int.cast_mul,Int.cast_ofNat,Int.cast_add,Int.cast_sum,site,es,
      layer,cost,mul_sum] using a
  have sp := fee_split D es (actual_good up)
  have left : (D:ℝ) * (fees P z + remainder P z M) ≤
      ((es.map (fee D)).sum:ℝ) + (∑ p ∈ P, (stockSum M D P.toList u p:ℝ)) -
      ((es.map (first D)).sum:ℝ) := by
    unfold fees remainder es entries
    rw [List.map_map,List.map_map,← List.sum_toFinset _ nd,← List.sum_toFinset _ nd,
      toList_toFinset,Int.cast_sum,Int.cast_sum,← sum_add_distrib,mul_sum,
      ← sum_add_distrib,← sum_sub_distrib]
    apply sum_le_sum
    intro p hp
    have m := mem_toList.mpr hp
    have l := pure_le_stock M D P.toList u p _ hd m (pr p hp) (up p m) (e p hp)
    simp only [Function.comp_apply,first,fee,ledgerEntry,Int.cast_min,Int.cast_sub,
      Int.cast_natCast,mul_add,mul_max_of_nonneg _ _ dp.le,mul_sub,mul_one,mul_zero,e p hp]
    rcases le_total ((D:ℝ) - u p) (stockSum M D P.toList u p:ℝ) with h|h
    · rw [min_eq_left h]
      exact add_le_of_le_sub_left (max_le (by linarith) (by linarith))
    · rw [min_eq_right h,max_eq_right (by linarith)]
      linarith
  have a := congrArg (fun x : ℤ => (x:ℝ)) sp
  simp only [Int.cast_add] at a
  apply le_of_mul_le_mul_left _ dp
  rw [mul_add _ _ (_ / _),mul_div_cancel₀ _ dp.ne']
  change _ ≤ _ + ((es.map (residual D)).sum:ℝ)
  linarith

end
end Erdos708.IntegralBound.Root
