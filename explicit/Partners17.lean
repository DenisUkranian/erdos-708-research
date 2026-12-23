import Sampling17
import Final17

/-!
# The partner bound in the real-price normalization

Use the exact denominator of the finite LP solution.  The cap on a
small divisor has integral numerator, so the real cutoff can be rounded
down in these units without weakening its use in the sampling argument.
-/

namespace Erdos708.Endgame17
open Finset Records17 Erdos708.IntegralBound
open CapShift.Explicit (large_prime_partners intervalGap)

theorem partners_scaled (M s : ℕ) (P : Finset ℕ) (z : ℕ → ℝ)
    (pr : ∀ p ∈ P, p.Prime) (hi : ∀ p ∈ P, z p ≤ 1) (sc : Root.Scaled P z)
    (η : ℝ) (hη : 0 ≤ η) (hη' : η ≤ 1/3)
    (small : ∀ d, 0 < d → d < M.sqrt+1 → hotCapped P z d ≤ 1 + η) :
    (7/8-2*η) * ((partners M P z).card : ℝ) ≤ 2*Root.gap P z M s := by
  obtain ⟨D,u,hd,e⟩ := sc
  have dp : 0 < (D:ℝ) := by exact_mod_cast hd
  let E := ⌊(D:ℝ)*η⌋
  have he : 0 ≤ E := Int.floor_nonneg.mpr (mul_nonneg dp.le hη)
  have le : (E:ℝ) ≤ (D:ℝ)*η := Int.floor_le _
  have he' : 3*E ≤ D := by
    apply (Int.cast_le (R := ℝ)).mp
    rw [Int.cast_mul,Int.cast_ofNat]
    linarith only [le,mul_le_mul_of_nonneg_left hη' dp.le]
  let L := P.sort (· ≥ ·)
  have nd : L.Nodup := P.sort_nodup _
  have mem (p : ℕ) : p ∈ L ↔ p ∈ P := mem_sort _
  have ord : L.Pairwise (· > ·) := by
    have n : L.Pairwise (· ≠ ·) := nd
    exact ((P.pairwise_sort (· ≥ ·)).and n).imp fun h => lt_of_le_of_ne h.1 (Ne.symm h.2)
  have unit : ∀ p ∈ L, (u p:ℤ) ≤ D := by
    intro p h
    have hp := (mem p).mp h
    have a : (u p:ℝ) ≤ D := by rw [← e p hp]; exact mul_le_of_le_one_right dp.le (hi p hp)
    exact_mod_cast a
  have cap (x : ℕ) : (siteCap D L u x : ℝ) = D * hotCapped P z x := by
    unfold siteCap hotCapped
    rw [← List.sum_toFinset _ nd, show L.toFinset = P from sort_toFinset P _, Int.cast_sum, mul_sum]
    apply sum_congr rfl
    intro p hp
    rw [Int.cast_min,Int.cast_mul,Int.cast_natCast,Int.cast_natCast,
      mul_min_of_nonneg _ _ dp.le,mul_one,← mul_assoc,e p hp,mul_comm]
  have cap' : ∀ d, 0 < d → d < M.sqrt+1 → siteCap D L u d ≤ D+E := by
    intro d pos lt
    rw [add_comm, ← sub_le_iff_le_add]
    apply Int.le_floor.mpr
    rw [Int.cast_sub,cap]
    linarith only [mul_le_mul_of_nonneg_left (small d pos lt) dp.le]
  have eligible : ∀ q ∈ partners M P z, q ∈ L ∧ M.sqrt+1 ≤ q ∧
      ∃ p ∈ L, p*q ≤ M ∧ 15*D ≤ 8*((u p:ℤ)+u q) := by
    intro q hq
    obtain ⟨hq',ge,p,hp,fit,high⟩ := mem_filter.mp hq
    refine ⟨(mem q).mpr hq',ge,p,(mem p).mpr hp,fit,?_⟩
    apply (Int.cast_le (R := ℝ)).mp
    push_cast
    rw [← e p hp,← e q hq']
    linarith only [mul_le_mul_of_nonneg_left high dp.le]
  have rat := large_prime_partners L nd (fun p hp => pr p ((mem p).mp hp)) ord
    D E hd.le he he' u unit M (M.sqrt+1) s (Nat.lt_succ_sqrt M) cap' _ eligible
  have real := (Rat.cast_le (K := ℝ)).mpr rat
  have scale : (intervalGap s M D (siteCap D L u) : ℝ) = D * Root.gap P z M s := by
    unfold intervalGap Root.gap Root.excess hinge
    simp only [Rat.cast_sub, Rat.cast_sum, Rat.cast_intCast]
    simp only [Int.cast_max, Int.cast_sub,
      Int.cast_zero,Int.cast_mul,Int.cast_ofNat,cap]
    rw [mul_sub]
    simp only [mul_sum _ _ (D:ℝ),mul_max_of_nonneg _ _ dp.le,mul_sub,mul_one,mul_zero,
      mul_comm (D:ℝ) 2]
  simp only [Rat.cast_mul,Rat.cast_sub,Rat.cast_div,Rat.cast_ofNat,Rat.cast_natCast,
    Rat.cast_intCast,scale] at real
  apply le_of_mul_le_mul_left _ dp
  linarith only [real,mul_le_mul_of_nonneg_right le
    (Nat.cast_nonneg (α := ℝ) (partners M P z).card)]

end Erdos708.Endgame17

namespace Erdos708.IntegralBound.Explicit
open Root Erdos708.Endgame17

theorem partner_estimate : PartnerEstimate := by
  intro n M s T A b z D u _ a _ small
  obtain ⟨lo,hi⟩ := cut_range (deficit n) (flag T M)
  exact partners_scaled M s T.primeFactors z
    (fun _ hp => Nat.prime_of_mem_primeFactors hp) (fun p hp => (a.prices.unit p hp).2)
    a.prices.scaled _ lo.le hi.le small

end Erdos708.IntegralBound.Explicit
