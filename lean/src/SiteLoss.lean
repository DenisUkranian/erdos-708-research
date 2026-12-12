import PriceReduction

namespace Erdos708.IntegralBound

open Finset PairCoverPipeline IntervalLevelCover

/-- A weighted level count, obtained by telescoping the increments of f. -/
private theorem weighted_levels (S : Finset Nat) (v : Nat → Nat) (L : Nat)
    (f : Nat → Int) (zero : f 0 = 0) (bound : ∀ i ∈ S, v i ≤ L) :
    (∑ i ∈ S, f (v i)) =
      ∑ j ∈ range L, (level S v (j+1) : Int) * (f (j+1) - f j) := by
  have point (i : Nat) (hi : i ∈ S) :
      f (v i) = ∑ j ∈ range L, if j+1 ≤ v i then f (j+1) - f j else 0 := by
    have eq : (range L).filter (fun j => j+1 ≤ v i) = range (v i) := by
      ext j
      simp only [mem_filter, mem_range]
      have := bound i hi
      omega
    rw [← sum_filter, eq, sum_range_sub, zero, sub_zero]
  rw [sum_congr rfl point, sum_comm]
  apply sum_congr rfl
  intro j _
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  rfl

private theorem loss_range (s M : Nat) (f : Nat → Int) :
    ((intervalList M s).map f).sum = ∑ i ∈ Ioc s (s+M), f i := by
  have eq : (intervalList M s).toFinset = Ioc s (s+M) := by
    ext i
    rw [List.mem_toFinset, intervalList, List.mem_range'_1, mem_Ioc]
    omega
  rw [← eq, List.sum_toFinset _ (List.nodup_range' 1)]

private theorem one_loss (M start : Nat) (D : Int) (p w : Nat)
    (pos : 0 < D) (pp : Nat.Prime p) :
    ((List.range' 1 M).map (fun i => hinge D ((i.factorization p : Int) * w))).sum ≤
      ((intervalList M start).map (fun i => hinge D ((i.factorization p : Int) * w))).sum := by
  let f := fun n : Nat => hinge D ((n : Int) * w)
  let v := fun i : Nat => i.factorization p
  have zero : f 0 = 0 := by simp [f, hinge, neg_nonpos.mpr pos.le]
  have bound (s : Nat) (hs : s ≤ start) (i : Nat) (hi : i ∈ Ioc s (s+M)) : v i ≤ start+M := by
    obtain ⟨lo, up⟩ := mem_Ioc.mp hi
    exact (Nat.factorization_lt p (by omega : i ≠ 0)).le.trans (by omega)
  change ((intervalList M 0).map (fun i => f (v i))).sum ≤
    ((intervalList M start).map (fun i => f (v i))).sum
  rw [loss_range, loss_range, weighted_levels _ v _ f zero (bound 0 (Nat.zero_le start)),
    weighted_levels _ v _ f zero (bound start le_rfl), zero_add]
  apply sum_le_sum
  intro j _
  have inc : 0 ≤ f (j+1) - f j := by
    have le := Int.mul_le_mul_of_nonneg_right
      (Int.ofNat_le.mpr (Nat.le_succ j)) (Int.natCast_nonneg w)
    exact sub_nonneg.mpr (max_le_max_right _ (sub_le_sub_right le D))
  exact Int.mul_le_mul_of_nonneg_right
    (Int.ofNat_le.mpr (intervalCapacity start M p pp (j+1))) inc

/-- Every prime-power level has at least as many representatives in the
translated interval as in the initial interval, so the site losses increase. -/
theorem site_loss_transfer (M start : Nat) (D : Int) (ps : List Nat) (z : Nat → Nat)
    (pos : 0 < D) (pr : ∀ p ∈ ps, Nat.Prime p) :
    ((List.range' 1 M).map (fun i => totalPrice ps z i - siteCap D ps z i)).sum ≤
      ((intervalList M start).map (fun i => totalPrice ps z i - siteCap D ps z i)).sum := by
  induction ps with
  | nil => simp [totalPrice, siteCap]
  | cons p ps ih =>
    have split (i : Nat) :
        totalPrice (p :: ps) z i - siteCap D (p :: ps) z i =
          hinge D ((i.factorization p : Int) * z p) + (totalPrice ps z i - siteCap D ps z i) := by
      simp only [totalPrice, siteCap, List.map_cons, List.sum_cons, hinge]
      omega
    simp only [split, List.sum_map_add]
    exact add_le_add (one_loss M start D p (z p) pos (pr p (by simp)))
      (ih (fun q hq => pr q (by simp [hq])))

end Erdos708.IntegralBound
