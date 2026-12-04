import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace Erdos708.HallOccupancy

open Finset

/-- Requests grouped by a type all see the same list. A Hall inequality for the full
multiplicities of the represented types suffices for every individual subfamily. -/
theorem hallOfGroupedDemands {Request Kind Target : Type*}
    [Fintype Request] [DecidableEq Request] [DecidableEq Kind] [DecidableEq Target]
    (kind : Request → Kind) (L : Kind → Finset Target)
    (h : ∀ U : Finset Kind,
      (∑ u ∈ U, ((univ : Finset Request).filter fun r => kind r = u).card) ≤
        (U.biUnion L).card) :
    ∀ S : Finset Request, S.card ≤ (S.biUnion fun r => L (kind r)).card := by
  intro S
  have hU : (S.image kind).biUnion L = S.biUnion fun r => L (kind r) := by
    ext x
    simp only [mem_biUnion, mem_image]
    constructor
    · rintro ⟨u, ⟨r, hr, rfl⟩, hx⟩
      exact ⟨r,hr,hx⟩
    · rintro ⟨r, hr, hx⟩
      exact ⟨kind r, ⟨r,hr,rfl⟩, hx⟩
  rw [← hU, card_eq_sum_card_image kind S]
  exact (sum_le_sum fun u _ => card_le_card (filter_subset_filter _ (subset_univ S))).trans (h _)

section Moments

variable {Kind Target : Type*} [DecidableEq Kind] [DecidableEq Target]

/-- Number of lists containing a point, interpreted as a real number. -/
private def hits (U : Finset Kind) (L : Kind → Finset Target) (x : Target) : ℝ :=
  ((U.filter fun u => x ∈ L u).card : ℝ)

omit [DecidableEq Kind] in
private theorem hits_eq_sum (U : Finset Kind) (L : Kind → Finset Target) (x : Target) :
    hits U L x = ∑ u ∈ U, (if x ∈ L u then 1 else 0 : ℝ) :=
  (sum_boole (fun u => x ∈ L u) U).symm

omit [DecidableEq Kind] in
private theorem hits_total (U : Finset Kind) (L : Kind → Finset Target) :
    ∑ x ∈ U.biUnion L, hits U L x = ∑ u ∈ U, ((L u).card : ℝ) := by
  simp_rw [hits_eq_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro u hu
  rw [sum_boole]
  rw [show ((U.biUnion L).filter fun x => x ∈ L u) = L u by
    ext x
    simp only [mem_filter]
    exact and_iff_right_of_imp (fun hx => mem_biUnion.mpr ⟨u,hu,hx⟩)]

omit [DecidableEq Kind] in
private theorem hits_square_total (U : Finset Kind) (L : Kind → Finset Target) :
    ∑ x ∈ U.biUnion L, hits U L x ^ 2 =
      ∑ u ∈ U, ∑ v ∈ U, (((L u) ∩ (L v)).card : ℝ) := by
  simp_rw [hits_eq_sum, pow_two, sum_mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro u hu
  rw [sum_comm]
  apply sum_congr rfl
  intro v _
  have heq (x : Target) :
      (if x ∈ L u then 1 else 0 : ℝ) * (if x ∈ L v then 1 else 0 : ℝ) =
        (if x ∈ L u ∩ L v then 1 else 0 : ℝ) := by
    by_cases ha : x ∈ L u <;> by_cases hb : x ∈ L v <;> simp [ha,hb]
  simp_rw [heq, sum_boole]
  rw [show ((U.biUnion L).filter fun x => x ∈ L u ∩ L v) = L u ∩ L v by
    ext x
    simp only [mem_filter]
    exact and_iff_right_of_imp (fun hx => mem_biUnion.mpr ⟨u,hu,(mem_inter.mp hx).1⟩)]

omit [DecidableEq Kind] in
/-- First and second moments of list incidence bound the size of the union. -/
theorem unionCauchySchwarz (U : Finset Kind) (L : Kind → Finset Target) :
    (∑ u ∈ U, ((L u).card : ℝ)) ^ 2 ≤
      ((U.biUnion L).card : ℝ) * ∑ u ∈ U, ∑ v ∈ U, (((L u) ∩ (L v)).card : ℝ) := by
  rw [← hits_total, ← hits_square_total]
  simpa [mul_comm] using sum_mul_sq_le_sq_mul_sq (U.biUnion L) (hits U L) (fun _ => (1 : ℝ))

/-- The explicit union lower bound in the prime-power pair matching argument. `r u`
is the reciprocal of a smaller endpoint, and `B` bounds all such endpoints. -/
theorem unionLowerBound (U : Finset Kind) (L : Kind → Finset Target) (r : Kind → ℝ)
    (N B : ℝ) (hB : 32 ≤ B) (hBN : B^2 ≤ N)
    (hr : ∀ u ∈ U, 0 < r u) (hsize : (U.card : ℝ) ≤ B * ∑ u ∈ U, r u)
    (hLower : ∀ u ∈ U, N * r u / 4 - 4 ≤ ((L u).card : ℝ))
    (hUpper : ∀ u ∈ U, ((L u).card : ℝ) ≤ N * r u + 1)
    (hPair : ∀ u ∈ U, ∀ v ∈ U, u ≠ v →
      (((L u) ∩ (L v)).card : ℝ) ≤ N * (r u * r v) + 1) :
    N * (∑ u ∈ U, r u) / (64 * (1 + 2 * (∑ u ∈ U, r u))) ≤
      ((U.biUnion L).card : ℝ) := by
  classical
  let S := ∑ u ∈ U, r u
  let C : ℝ := (U.biUnion L).card
  change N * S / (64 * (1 + 2 * S)) ≤ C
  by_cases hU : U = ∅
  · simp [hU, S, C]
  have hS : 0 < S := sum_pos (fun u hu => hr u hu) (nonempty_iff_ne_empty.mpr hU)
  have hN : 0 < N := lt_of_lt_of_le (by positivity) hBN
  have hNS : 0 < N*S := mul_pos hN hS
  have hC : 0 ≤ C := Nat.cast_nonneg _
  have hBlen : 32*B ≤ N := by nlinarith
  have hfirst : N*S/8 ≤ ∑ u ∈ U, ((L u).card : ℝ) := by
    have hsum : N*S/4 - 4*(U.card : ℝ) ≤ ∑ u ∈ U, ((L u).card : ℝ) := by
      have h := sum_le_sum hLower
      rw [sum_sub_distrib, ← sum_div, ← mul_sum] at h
      simpa [S, nsmul_eq_mul, mul_comm] using h
    have hbound := mul_le_mul_of_nonneg_right hBlen hS.le
    nlinarith
  have hdiag (u : Kind) (hu : u ∈ U) (v : Kind) (hv : v ∈ U) :
      (((L u) ∩ (L v)).card : ℝ) ≤
        N * ((if u = v then r u else 0) + r u*r v) + 1 := by
    by_cases he : u = v
    · subst v
      simp only [inter_self, if_true]
      refine (hUpper u hu).trans ?_
      have hh : 0 ≤ N * (r u*r u) := mul_nonneg hN.le (mul_self_nonneg _)
      linarith only [hh]
    · simp only [he, if_false, zero_add]
      exact hPair u hu v hv he
  have hdiagSum (u : Kind) (hu : u ∈ U) :
      (∑ v ∈ U, (N * ((if u = v then r u else 0) + r u*r v) + 1)) =
        N * (r u + r u*S) + U.card := by
    simp only [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, mul_one]
    rw [show (∑ v ∈ U, if u = v then r u else 0) = r u by
      simp [hu]]
  have hsecond : (∑ u ∈ U, ∑ v ∈ U, (((L u) ∩ (L v)).card : ℝ)) ≤
      N*S + 2*N*S^2 := by
    have hsum : (∑ u ∈ U, ∑ v ∈ U, (((L u) ∩ (L v)).card : ℝ)) ≤
        N * (S + S*S) + (U.card : ℝ)^2 := by
      calc
        _ ≤ ∑ u ∈ U, ∑ v ∈ U,
            (N * ((if u = v then r u else 0) + r u*r v) + 1) :=
          sum_le_sum fun u hu => sum_le_sum fun v hv => hdiag u hu v hv
        _ = ∑ u ∈ U, (N * (r u + r u*S) + U.card) :=
          sum_congr rfl hdiagSum
        _ = _ := by
          simp only [sum_add_distrib, ← mul_sum, ← sum_mul, sum_const, nsmul_eq_mul, S]
          ring
    have hcardSq : (U.card : ℝ)^2 ≤ N*S^2 := by
      calc
        _ ≤ (B*S)^2 := by gcongr
        _ = B^2*S^2 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hBN (sq_nonneg S)
    nlinarith only [hsum, hcardSq]
  have hCS := unionCauchySchwarz U L
  have hSquare : (N*S/8)^2 ≤ (∑ u ∈ U, ((L u).card : ℝ))^2 := by gcongr
  have hh := hSquare.trans (hCS.trans (mul_le_mul_of_nonneg_left hsecond hC))
  have hh' : (N*S) * (N*S) ≤ (N*S) * (C * (64 * (1 + 2*S))) := by
    change (N*S/8)^2 ≤ C * (N*S + 2*N*S^2) at hh
    linarith only [hh]
  exact (div_le_iff₀ (by positivity : (0 : ℝ) < 64 * (1 + 2*S))).2
    (le_of_mul_le_mul_left hh' hNS)

end Moments

#print axioms hallOfGroupedDemands
#print axioms unionCauchySchwarz
#print axioms unionLowerBound

end Erdos708.HallOccupancy
