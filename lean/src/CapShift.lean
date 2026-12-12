import CapShiftTransfer

/-! Complete reduction of the capped interval estimate to a scalar comparison
of weights. The coefficients, primes with zero price, and shifts are arbitrary.
The scalar comparison remains a hypothesis. -/
namespace Erdos708.IntegralBound.CapShift
open Finset
open scoped Classical

theorem cap_interval_sum (s M : Nat) (g : Nat → Int) :
    ((intervalList M s).map g).sum = ∑ i ∈ Ioc s (s+M), g i := by
  have e : (intervalList M s).toFinset = Ioc s (s+M) := by
    ext i
    rw [List.mem_toFinset, intervalList, List.mem_range'_1, mem_Ioc]
    omega
  rw [← e, List.sum_toFinset _ (List.nodup_range' 1)]

theorem capped_sorted (h : Scalar) (s M : Nat) (D : Int) (z : Nat → Nat)
    (hd : 0 ≤ D) (ps : List Nat) (nd : ps.Nodup) (pr : ∀ q ∈ ps, Nat.Prime q)
    (ord : ps.Pairwise (· > ·)) :
    2 * ((List.range' 1 M).map (fun i => max (siteCap D ps z i - 2*D) 0)).sum +
      ((intervalList M s).map (siteWeight D ps z)).sum ≤
      2 * ((intervalList M s).map (fun i => hinge D (siteCap D ps z i))).sum := by
  have mid := compare_sample h s M D z hd ps nd pr ord (fun _ => False)
    (fun _ _ _ e => e.elim)
  simp only [tally_one, zero_add, if_false] at mid
  have lower := sum_le_sum (s := Ioc 0 M) (fun i _ => cut_lower hd z i ps)
  have upper := sum_le_sum (s := Ioc s (s+M)) (fun i _ => sample_upper hd z i ps)
  rw [sum_sub_distrib, ← mul_sum, ← mul_sum] at upper
  unfold cost at upper
  rw [← Int.cast_sum, ← Int.cast_sum] at upper
  rw [← Int.cast_sum] at lower
  rw [show List.range' 1 M = intervalList M 0 by rfl, cap_interval_sum, cap_interval_sum,
    cap_interval_sum, zero_add]
  apply (Int.cast_le (R := ℚ)).mp
  rw [Int.cast_add, Int.cast_mul, Int.cast_mul, Int.cast_ofNat]
  linarith

theorem capped_of_scalar (h : Scalar) : CappedGap := by
  intro M s D ps z _ pos nd pr _ _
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

#print axioms capped_of_scalar
end Erdos708.IntegralBound.CapShift
