import PriceReduction

namespace Erdos708.IntegralBound

/-! The common denominator may be enlarged by any natural factor. In
particular, a single choice makes every residual divisible by the corresponding
valuation, without changing the underlying prices. -/

theorem scale_hinge (D t : Int) (L : Nat) :
    hinge (↑L*D) (↑L*t) = (↑L : Int) * hinge D t := by
  unfold hinge
  rw [mul_max_of_nonneg _ _ (Int.natCast_nonneg L), mul_zero, mul_sub]

theorem scale_capped (D t : Int) (L : Nat) :
    capped (↑L*D) (↑L*t) = (↑L : Int) * capped D t := by
  unfold capped
  rw [scale_hinge, mul_min_of_nonneg _ _ (Int.natCast_nonneg L)]

theorem scale_total (ps : List Nat) (z : Nat → Nat) (i L : Nat) :
    totalPrice ps (fun p => L*z p) i = (↑L : Int) * totalPrice ps z i := by
  unfold totalPrice
  rw [← List.sum_map_mul_left]
  apply congrArg List.sum
  apply List.map_congr_left
  intro p _
  rw [Nat.cast_mul, Int.mul_left_comm]

theorem scale_siteCap (D : Int) (ps : List Nat) (z : Nat → Nat) (i L : Nat) :
    siteCap (↑L*D) ps (fun p => L*z p) i = (↑L : Int) * siteCap D ps z i := by
  unfold siteCap
  rw [← List.sum_map_mul_left]
  apply congrArg List.sum
  apply List.map_congr_left
  intro p _
  rw [Nat.cast_mul, Int.mul_left_comm, mul_min_of_nonneg _ _ (Int.natCast_nonneg L)]

theorem scale_siteWeight (D : Int) (ps : List Nat) (z : Nat → Nat) (i L : Nat) :
    siteWeight (↑L*D) ps (fun p => L*z p) i = (↑L : Int) * siteWeight D ps z i := by
  unfold siteWeight
  rw [scale_siteCap, scale_capped]

private theorem scale_list_max (xs ys : List Int) (hx : xs ≠ []) (hy : ys ≠ []) (L : Nat)
    (eq : ys = xs.map (fun x => (L : Int) * x)) : ys.max hy = (L : Int) * xs.max hx := by
  subst ys
  apply le_antisymm
  · apply (List.max_le_iff _).mpr
    intro y h
    obtain ⟨x, hmem, rfl⟩ := List.mem_map.mp h
    exact Int.mul_le_mul_of_nonneg_left (List.le_max_of_mem hmem) (Int.natCast_nonneg L)
  · exact List.le_max_of_mem (List.mem_map_of_mem (List.max_mem hx))

theorem scale_deltaMax (M : Nat) (D : Int) (ps : List Nat) (z : Nat → Nat) (q L : Nat) :
    deltaMax M (↑L*D) ps (fun p => L*z p) q = (↑L : Int) * deltaMax M D ps z q := by
  unfold deltaMax
  apply scale_list_max
  simp only [List.map_cons, List.map_map, Function.comp_def, mul_zero]
  apply congrArg (List.cons (0 : Int))
  exact List.map_congr_left fun i _ => scale_siteWeight D ps z i L

theorem scale_stockTerm (M : Nat) (D : Int) (z : Nat → Nat) (q p j L : Nat) :
    stockTerm M (↑L*D) (fun p => L*z p) q p j = (↑L : Int) * stockTerm M D z q p j := by
  unfold stockTerm
  split
  · split
    · rw [Nat.cast_mul, Int.mul_left_comm, scale_capped]
    · rw [mul_zero]
  · split
    · rw [Nat.cast_mul, Nat.cast_mul, Int.mul_left_comm (j : Int), scale_hinge,
        mul_min_of_nonneg _ _ (Int.natCast_nonneg L), mul_sub]
    · rw [mul_zero]

theorem scale_stockSum (M : Nat) (D : Int) (ps : List Nat) (z : Nat → Nat) (q L : Nat) :
    stockSum M (↑L*D) ps (fun p => L*z p) q = (↑L : Int) * stockSum M D ps z q := by
  unfold stockSum stockBase
  rw [← List.sum_map_mul_left]
  apply congrArg List.sum
  apply List.map_congr_left
  intro p _
  rw [← List.sum_map_mul_left]
  apply congrArg List.sum
  exact List.map_congr_left fun j _ => scale_stockTerm M D z q p j L

theorem scale_residual (M : Nat) (D : Int) (ps : List Nat) (z : Nat → Nat) (q L : Nat) :
    residual (↑L * D) (ledgerEntry M (↑L * D) ps (fun p => L * z p) q) =
      (↑L : Int) * residual D (ledgerEntry M D ps z q) := by
  simp only [residual, fee, ledgerEntry, scale_stockSum, scale_deltaMax, Nat.cast_mul]
  rw [mul_max_of_nonneg _ _ (Int.natCast_nonneg L), mul_zero, mul_sub, mul_sub, mul_sub]

/-- The product of the positive valuations clears all residual charges at once. -/
theorem clear_residuals (M T : Nat) (D : Int) (ps : List Nat) (z : Nat → Nat)
    (ep : ∀ p ∈ ps, 0 < T.factorization p) :
    ∃ L : Nat, 0 < L ∧ ∀ p ∈ ps, T.factorization p ∣
      (residual (↑L * D) (ledgerEntry M (↑L * D) ps (fun p => L * z p) p)).toNat := by
  let L := (ps.map (fun p => T.factorization p)).prod
  refine ⟨L, List.prod_pos ?_, ?_⟩
  · intro a ha
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha
    exact ep p hp
  · intro p hp
    have hd : T.factorization p ∣ L := List.dvd_prod (List.mem_map_of_mem hp)
    have nn : 0 ≤ residual D (ledgerEntry M D ps z p) := le_max_right _ _
    rw [scale_residual, Int.toNat_mul (Int.natCast_nonneg L) nn, Int.toNat_natCast]
    exact hd.trans (Nat.dvd_mul_right _ _)

end Erdos708.IntegralBound
