import RootRows

namespace Erdos708.IntegralBound.Root
open Finset
noncomputable section

theorem factor_price (P : Finset ℕ) (x : ℕ) (sub : x.primeFactorsList ⊆ P.toList)
    (u : ℕ → ℕ) (z : ℕ → ℝ) (D : ℤ) (e : ∀ p ∈ P, (D:ℝ)*z p = u p) :
    ((x.primeFactorsList.map u).sum:ℝ) = D * mass P z x := by
  rw [← cast_price P z D u e]
  have h := price_count_sum P.toList u _ P.nodup_toList sub
  simp only [Nat.primeFactorsList_count_eq] at h
  unfold totalPrice
  rw [h,Int.cast_natCast]

private theorem factor_cost (P : Finset ℕ) (x : ℕ) (sub : x.primeFactorsList ⊆ P.toList)
    (u : ℕ → ℕ) :
    ((x.primeFactorsList.map u).sum:ℝ) = mass P (fun p => (u p:ℝ)) x := by
  simpa using factor_price P x sub u (fun p => (u p:ℝ)) 1 (by simp)

theorem factor_prod (x : ℕ) (h : 0 < x) : product x.primeFactorsList = x := by
  have e (l : List ℕ) : product l = l.prod := by
    induction l with
    | nil => rfl
    | cons a l ih => simp [product,ih]
  rw [e,Nat.prod_primeFactorsList h.ne']

variable {C n M s T : ℕ} {A : Finset ℕ} {b : ℕ → ℕ} {z : ℕ → ℝ} {D : ℤ} {u : ℕ → ℕ}

theorem penalty_mass (M T : ℕ) (D : ℤ) (dp : 0 < D) :
    mass T.primeFactors (fun p => (penalty T M D p : ℝ)) T =
      3 * D * ((fringe T M).card:ℝ) := by
  unfold mass
  rw [← sum_subset (show fringe T M ⊆ T.primeFactors from filter_subset _ _) (by
    intro p _ hp
    simp [penalty,hp])]
  calc
    _ = ∑ _p ∈ fringe T M, 3*(D:ℝ) := by
      apply sum_congr rfl
      intro p hp
      have e := (mem_filter.mp hp).2.1
      simp [penalty,hp,e]
      exact_mod_cast Int.toNat_of_nonneg dp.le
    _ = _ := by simp [mul_comm]

theorem Data.residual_bound (a : Data n A M s T b z D u) (r : Record C n A M s)
    (hc : 600 ≤ C) (big : 2401 ≤ M) :
    (remaining T.primeFactors M D u : ℝ) / D ≤
      shortfall A T.primeFactors z b + 3 * ((fringe T M).card:ℝ) := by
  let P := T.primeFactors
  have dp : 0 < (D:ℝ) := by exact_mod_cast a.pos
  have ep (p) (hp : p ∈ primesOf T) : 0 < T.factorization p := by
    obtain ⟨pr,dv,_⟩ := Nat.mem_primeFactors.mp (mem_toList.mp hp)
    exact (pr.pow_dvd_iff_le_factorization a.demand.pos.ne').mp (by simpa using dv : p^1 ∣ T)
  obtain ⟨L,lp,clear⟩ := clear_residuals M T D (primesOf T) u ep
  let H := (L:ℤ)*D
  let v := fun p => L*u p
  have pos : 0 < H := Int.mul_pos (by exact_mod_cast lp) a.pos
  have scale (p) (m : p ∈ P) : (H:ℝ)*z p = v p := by
    simp only [H,v,Int.cast_mul,Int.cast_natCast,mul_assoc,a.scale p m,Nat.cast_mul]
  have hi (p) (m : p ∈ P) : (v p:ℤ) ≤ H := by
    have t : (v p:ℝ) ≤ H := by
      rw [← scale p m]
      exact mul_le_of_le_one_right (by exact_mod_cast pos.le) (a.prices.unit p m).2
    exact_mod_cast t
  let c := fun p => (residual H (ledgerEntry M H (primesOf T) v p)).toNat / T.factorization p
  have share (p) (m : p ∈ P) : (↑(T.factorization p * c p):ℤ) =
      residual H (ledgerEntry M H (primesOf T) v p) := by
    unfold c
    rw [Nat.mul_div_cancel' (clear p (mem_toList.mpr m))]
    exact Int.toNat_of_nonneg (le_max_right _ _)
  have pay : mass P (fun p => (c p:ℝ)) T = (L:ℝ) * (remaining P M D u:ℝ) := by
    unfold mass remaining entries
    rw [List.map_map,← List.sum_toFinset _ P.nodup_toList,toList_toFinset,Int.cast_sum,mul_sum]
    apply sum_congr rfl
    intro p m
    have t := share p m
    unfold H v at t
    rw [scale_residual] at t
    rw [mul_comm]
    have h := congrArg (fun x : ℤ => (x:ℝ)) t
    simp only [Int.cast_natCast,Int.cast_mul,Nat.cast_mul] at h
    exact h
  have bp (x) (m : x ∈ A) := Nat.pos_of_dvd_of_pos (a.alloc.divides x m)
    ((show 0 < 2 by decide).trans_le (r.bound x m).1)
  have row (x) (m : x ∈ A) :
      mass P (fun p => (c p:ℝ)) (b x) ≤
      (H:ℝ)*max (2-mass P z (b x)) 0 + mass P (fun p => (penalty T M H p:ℝ)) (b x) := by
    have sub : (b x).primeFactorsList ⊆ primesOf T := by
      intro p hp
      obtain ⟨pr,dv⟩ := (Nat.mem_primeFactorsList (bp x m).ne').mp hp
      have div : b x ∣ T := by rw [← a.alloc.total]; exact dvd_prod_of_mem b m
      exact mem_toList.mpr ((Nat.mem_primeFactors_of_ne_zero a.demand.pos.ne').mpr ⟨pr,dv.trans div⟩)
    have fit := (Nat.le_of_dvd ((show 0 < 2 by decide).trans_le (r.bound x m).1)
      (a.alloc.divides x m)).trans (r.bound x m).2
    have t := a.demand.row r hc big pos hi share _ sub (by rwa [factor_prod _ (bp x m)])
    have w := (Int.cast_le (R := ℝ)).mpr t
    simp only [Int.cast_natCast,Int.cast_add,Int.cast_max,Int.cast_sub,Int.cast_mul,
      Int.cast_ofNat,Int.cast_zero,factor_price P _ sub v z H scale,factor_cost P _ sub c,
      factor_cost P _ sub (penalty T M H)] at w
    rw [mul_max_of_nonneg _ _ (by exact_mod_cast pos.le : 0 ≤ (H:ℝ)),mul_sub,mul_zero,mul_comm (H:ℝ) 2]
    exact w
  have total (w : ℕ → ℝ) : ∑ x ∈ A, mass P w (b x) = mass P w T :=
    (mass_product A P w b bp).symm.trans (congrArg _ a.alloc.total)
  have h := sum_le_sum row
  rw [total,sum_add_distrib,← mul_sum,total,pay,penalty_mass M T H pos] at h
  apply (div_le_iff₀ dp).mpr
  apply le_of_mul_le_mul_left _ (by exact_mod_cast lp : 0 < (L:ℝ))
  unfold H at h
  rw [Int.cast_mul,Int.cast_natCast] at h
  unfold shortfall
  exact h.trans (by apply le_of_eq; ring)

end
end Erdos708.IntegralBound.Root
