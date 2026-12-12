import FinalReduction

/-!
  Erdős Problem 708: precise reduction after removing the wide range.
  This file intentionally does not postulate or claim a global proof.

  `wide` needs the strengthened WideIntervalUpper theorem plus a representation
  bridge; `base` is limited to M ≤ 2400; `build` remains the main open
  minimal-divisor input construction, now restricted to M < 2*n^3.

  This is an explicit *conditional* theorem, not a proof of IntervalClaim.
  Lean 4.19.0 compilation has not been run here.
-/

namespace Erdos708.IntegralBound

/-- Unconditional wide-range statement to be imported after the Finset/List
    representation and Lean-toolchain bridge is completed. -/
def WideRange : Prop :=
  ∀ (A : List Nat) (M start : Nat), A.Nodup → 0 < A.length →
    (∀ a ∈ A, 2 ≤ a ∧ a ≤ M) → 2*A.length^3 ≤ M →
    Covered A.length (product A) (List.range' (start+1) M)

/-- Truly finite length base range: M is bounded by 2400.
    Shift-uniform certification is still needed. -/
def NarrowBase : Prop :=
  ∀ (A : List Nat) (M start : Nat), A.Nodup → 2 ≤ A.length →
    (∀ a ∈ A, 2 ≤ a ∧ a ≤ M) → 2*A.length ≤ M →
    M ≤ 2400 → M < 2*A.length^3 →
    Covered A.length (product A) (List.range' (start+1) M)

/-- The analytic/LP construction is needed only for nonwide lengths.
    This is still an UNSOLVED mathematical obligation. -/
def NarrowBuild : Prop :=
  ∀ (A : List Nat) (M start : Nat), A.Nodup → 11 ≤ A.length →
    (∀ a ∈ A, 2 ≤ a ∧ a ≤ M) → 2*A.length ≤ M →
    2401 ≤ M → M < 2*A.length^3 →
    ∀ T : Nat, T ∣ product A →
      (∀ u : Nat, u < T → u ∣ T → Covered A.length u (List.range' (start+1) M)) →
      ¬ Covered A.length T (List.range' (start+1) M) →
      Nonempty (Inputs A.length T (List.range' (start+1) M))

/-- A finite reflection check: all n≤10 satisfy 2 n³≤2000<2401.
    This eliminates the unbounded n≤10 clause in BaseRange. -/
private theorem small_cube (n : Nat) (hn : n ≤ 10) : 2*n^3 ≤ 2400 := by
  have hlt : n < 11 := by omega
  have h : ∀ x : Fin 11, 2*x.val^3 ≤ 2400 := by decide
  exact h ⟨n,hlt⟩

/-- The strong-induction interface with the infinite wide range removed.
    No sorry, axiom, or global conclusion without the displayed premises. -/
theorem reduction_without_wide (wide : WideRange) (base : NarrowBase)
    (build : NarrowBuild) : IntervalClaim := by
  intro A M start nd pos bound
  by_cases small : M < 2*A.length
  · exact dense_cover A M start nd bound small
  by_cases one : A.length = 1
  · obtain ⟨a,rfl⟩ := List.length_eq_one_iff.mp one
    have b := bound a (by simp)
    exact singleton_cover a M start b.1 b.2
  by_cases hw : 2*A.length^3 ≤ M
  · exact wide A M start nd pos bound hw
  by_cases special : M ≤ 2400
  · exact base A M start nd (by omega) bound (by omega) special (by omega)
  have nlarge : 11 ≤ A.length := by
    apply Classical.byContradiction
    intro hsmall
    have hb := small_cube A.length (by omega)
    omega
  suffices h : ∀ T, T ∣ product A →
      Covered A.length T (List.range' (start+1) M) from
    h (product A) (Nat.dvd_refl _)
  intro T
  induction T using Nat.strongRecOn with
  | ind T ih =>
    intro hd
    apply Classical.byContradiction
    intro fail
    obtain ⟨c⟩ := build A M start nd nlarge bound (by omega)
      (by omega) (by omega) T hd
      (fun u hu hdiv => ih u hu (Nat.dvd_trans hdiv hd)) fail
    exact fail (cover_of_inputs (List.nodup_range' 1) c)

#print axioms reduction_without_wide

end Erdos708.IntegralBound