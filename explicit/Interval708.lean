import RootTransfer

/-! The interval inequality for scaled prices. The sorting and scaling
calculations use CapShift and RootGap of the original proof. -/
namespace Erdos708.IntegralBound.Article
open Finset Filter Topology Root
open scoped Classical
noncomputable section

theorem scalar : CapShift.Scalar :=
  CapShift.scalar_of_cutoff
    (CapShift.cutoff_of_scored CapShift.scalarBelow CapShift.weighted_proved CapShift.scored_proved)

open CapShift in
private theorem sorted_bound (s M : ℕ) (D : ℤ) (z : ℕ → ℕ) (pos : 0 < D)
    (ps : List ℕ) (nd : ps.Nodup) (pr : ∀ q ∈ ps, Nat.Prime q) :
    2 * ((List.range' 1 M).map (fun i => max (siteCap D ps z i - 2*D) 0)).sum +
      ((intervalList M s).map (siteWeight D ps z)).sum ≤
      2 * ((intervalList M s).map (fun i => hinge D (siteCap D ps z i))).sum := by
  have h := scalar
  let rel := fun a b : Nat => decide (a ≥ b)
  let qs := ps.mergeSort rel
  have perm : qs.Perm ps := List.mergeSort_perm ps rel
  have qnd : qs.Nodup := perm.nodup_iff.mpr nd
  have ne : qs.Pairwise (· ≠ ·) := qnd
  have ord : qs.Pairwise (· > ·) := by
    have sorted : qs.Pairwise (fun a b => rel a b = true) :=
      List.pairwise_mergeSort
        (by simp only [rel, decide_eq_true_eq]; intros; omega)
        (by simp only [rel, Bool.or_eq_true, decide_eq_true_eq]; intros; omega) ps
    exact (sorted.and ne).imp (fun {a b} hab => by
      have ge : a ≥ b := of_decide_eq_true hab.1
      have := hab.2
      omega)
  have result := capped_sorted h s M D z pos.le qs qnd
    (fun q hq => pr q (perm.mem_iff.mp hq)) ord
  have eq (i : Nat) : siteCap D qs z i = siteCap D ps z i :=
    (perm.map (fun p => min D ((i.factorization p : Int) * z p))).sum_eq
  have ew : siteWeight D qs z = siteWeight D ps z := by
    funext i
    rw [siteWeight, siteWeight, eq]
  simpa only [ew, eq] using result


theorem scaled_gap (P : Finset ℕ) (z : ℕ → ℝ) (M s : ℕ)
    (pr : ∀ p ∈ P, p.Prime) (sc : Scaled P z) :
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
  have a := sorted_bound s M D u hd P.toList P.nodup_toList
    (fun p h => pr _ (mem_toList.mp h))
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

end
end Erdos708.IntegralBound.Article
