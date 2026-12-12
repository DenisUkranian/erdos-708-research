import NarrowReduction
import WideIntervalUpper

open Finset

/-!
Bridge between the Lean-core List representation of the positive interval
covering problem and the Mathlib Finset representation of the strict
wide-interval theorem.

No additional arithmetic assumption is introduced by this bridge.
-/
namespace Erdos708.IntegralBound

private theorem finset_card_eq_list_length (xs : List Nat) (h : xs.Nodup) :
    xs.toFinset.card = xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hx, ht⟩ := List.nodup_cons.mp h
    have hnot : x ∉ xs.toFinset := by simpa using hx
    simp [hnot, ih ht]

private theorem product_eq_finset_product (xs : List Nat) (h : xs.Nodup) :
    product xs = ∏ x ∈ xs.toFinset, x := by
  induction xs with
  | nil => simp [product]
  | cons x xs ih =>
    obtain ⟨hx, ht⟩ := List.nodup_cons.mp h
    have hnot : x ∉ xs.toFinset := by simpa using hx
    simp [product, hnot, ih ht]

private theorem mem_interval_iff_range (start M x : Nat) :
    x ∈ Finset.Ioc start (start + M) ↔
      x ∈ List.range' (start + 1) M := by
  constructor
  · intro h
    have hx := Finset.mem_Ioc.mp h
    apply List.mem_range'.mpr
    refine ⟨x-(start+1), ?_, ?_⟩
    · omega
    · omega
  · intro h
    obtain ⟨k,hk,heq⟩ := List.mem_range'.mp h
    apply Finset.mem_Ioc.mpr
    omega

theorem wide_range_proved : WideRange := by
  intro A M start hnodup hn hbound hwide
  let S : Finset Nat := A.toFinset
  have hScard : S.card = A.length := by
    exact finset_card_eq_list_length A hnodup
  have hS : S ⊆ Finset.Ioc 0 M := by
    intro a ha
    have haA : a ∈ A := by simpa [S] using ha
    have b := hbound a haA
    exact Finset.mem_Ioc.mpr ⟨by omega, b.2⟩
  have hnS : 0 < S.card := by omega
  have hwideS : 2*S.card^3 ≤ M := by
    rw [hScard]
    exact hwide
  obtain ⟨C,hCI,hcard,hproduct⟩ :=
    Erdos708.WideIntervalUpper.cover_wide_interval_strict
       (A := S) (s := start) (M := M) hS hnS hwideS
  let I := List.range' (start + 1) M
  let B := I.filter (fun x => decide (x ∈ C))
  have hsite : ∀ x ∈ C, x ∈ I := by
    intro x hx
    exact (mem_interval_iff_range start M x).mp (hCI hx)
  have hBsub : B.Sublist I := List.filter_sublist
  have hBnd : B.Nodup := hBsub.nodup (List.nodup_range' 1)
  have hBset : B.toFinset = C := by
    ext x
    simp only [List.mem_toFinset, B, List.mem_filter, decide_eq_true_eq]
    constructor
    · intro h
      exact h.2
    · intro h
      exact ⟨hsite x h, h⟩
  have hcB : B.length = C.card := by
    have h := finset_card_eq_list_length B hBnd
    rw [hBset] at h
    omega
  have hshort : B.length < 2 * A.length := by
    omega
  have hBprod := product_eq_finset_product B hBnd
  have hAprod := product_eq_finset_product A hnodup
  rw [hBset] at hBprod
  change (∏ a ∈ S, a) ∣ (∏ c ∈ C, c) at hproduct
  rw [← hAprod, ← hBprod] at hproduct
  exact ⟨B, hBsub, hBnd, hshort, hproduct⟩

theorem reduction_narrow_only
    (base : NarrowBase) (build : NarrowBuild) : IntervalClaim :=
  reduction_without_wide wide_range_proved base build

/-- For every shifted interval of length M, the entire source product
divides the product of all target sites. This transfers the already
kernel-checked Lean-core interval-factorial lemma to Mathlib Finset,
and is used to certify prime-power capacity of a failing divisor. -/
theorem full_supply_finset (A : Finset ℕ) (M start : ℕ)
    (hA : ∀ a ∈ A, 2 ≤ a ∧ a ≤ M) :
    (∏ a ∈ A, a) ∣ ∏ b ∈ Finset.Ioc start (start+M), b := by
  classical
  let xs := A.toList
  have hnd : xs.Nodup := Finset.nodup_toList A
  have hb : ∀ a ∈ xs, 2 ≤ a ∧ a ≤ M := by
    intro a ha
    exact hA a (by simpa [xs] using ha)
  have hd := full_supply xs M start hnd hb
  have hAprod : product xs = ∏ a ∈ A, a := by
    simpa only [xs, Finset.toList_toFinset] using
      (product_eq_finset_product xs hnd)
  have hIprod : product (List.range' (start+1) M) =
      ∏ b ∈ Finset.Ioc start (start+M), b := by
    rw [product_eq_finset_product _ (List.nodup_range' 1)]
    congr 1
    ext b
    simp only [List.mem_toFinset]
    exact (mem_interval_iff_range start M b).symm
  rw [hAprod, hIprod] at hd
  exact hd

#print axioms full_supply_finset

#print axioms wide_range_proved
#print axioms reduction_narrow_only
end Erdos708.IntegralBound
