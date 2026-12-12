import FinalReduction

/-!
Period reduction for the finite base range.  This does not prove BaseRange:
it removes only the infinite quantification over translations of a fixed A.
-/
namespace Erdos708.IntegralBound

private theorem product_mod_shift (T : Nat) :
    ∀ xs : List Nat,
      product (xs.map (fun x => x + T)) % T = product xs % T := by
  intro xs
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hm : (x + T) % T = x % T := by
      simp [Nat.add_mod]
    simp only [List.map_cons, product]
    calc
      ((x + T) * product (xs.map (fun y => y + T))) % T =
          ((x + T) % T * (product (xs.map (fun y => y + T)) % T)) % T :=
            Nat.mul_mod _ _ _
      _ = ((x % T) * (product xs % T)) % T := by rw [hm, ih]
      _ = (x * product xs) % T := (Nat.mul_mod _ _ _).symm

private theorem product_dvd_shift (T : Nat) (xs : List Nat)
    (h : T ∣ product xs) :
    T ∣ product (xs.map (fun x => x + T)) := by
  apply Nat.dvd_of_mod_eq_zero
  rw [product_mod_shift]
  exact Nat.mod_eq_zero_of_dvd h

private theorem range_shift (first M T : Nat) :
    (List.range' first M).map (fun x => x + T) =
      List.range' (first + T) M := by
  induction M generalizing first with
  | zero => rfl
  | succ k ih =>
    simp only [List.range'_succ, List.map_cons]
    rw [ih]
    simp [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]

theorem covered_shift_period (n T M start : Nat)
    (h : Covered n T (List.range' (start + 1) M)) :
    Covered n T (List.range' ((start + T) + 1) M) := by
  rcases h with ⟨B, hsub, hnodup, hcard, hdiv⟩
  let f : Nat → Nat := fun x => x + T
  have hmap : (B.map f).Sublist (List.range' ((start + T) + 1) M) := by
    have hs := hsub.map f
    rw [range_shift] at hs
    simpa [f, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hs
  have hnodup' : (B.map f).Nodup := by
    apply hnodup.map
    intro x y he
    intro eq
    exact he (Nat.add_right_cancel eq)
  refine ⟨B.map f, hmap, hnodup', ?_, ?_⟩
  · simpa using hcard
  · exact product_dvd_shift T B hdiv

private theorem covered_shift_multiple (n T M r k : Nat)
    (h : Covered n T (List.range' (r + 1) M)) :
    Covered n T (List.range' ((r + T * k) + 1) M) := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    have hnext := covered_shift_period n T M (r + T * k) ih
    simpa [Nat.mul_succ, Nat.add_assoc] using hnext

theorem covered_all_shifts_of_residues (n T M : Nat) (hT : 0 < T)
    (h : ∀ r : Nat, r < T → Covered n T (List.range' (r + 1) M)) :
    ∀ start : Nat, Covered n T (List.range' (start + 1) M) := by
  intro start
  have hr : start % T < T := Nat.mod_lt _ hT
  have hc := covered_shift_multiple n T M (start % T) (start / T)
    (h (start % T) hr)
  simpa only [Nat.mod_add_div] using hc

def BaseRangeResidue : Prop :=
  ∀ (A : List Nat) (M start : Nat), A.Nodup → 2 ≤ A.length →
    (∀ a ∈ A, 2 ≤ a ∧ a ≤ M) → 2 * A.length ≤ M →
    (A.length ≤ 10 ∨ M ≤ 2400) →
    start < product A →
    Covered A.length (product A) (List.range' (start + 1) M)

theorem product_positive (A : List Nat)
    (h : ∀ a ∈ A, 2 ≤ a) : 0 < product A := by
  induction A with
  | nil => simp [product]
  | cons a as ih =>
    have ha : 0 < a := by have := h a (by simp); omega
    have hs : ∀ b ∈ as, 2 ≤ b := by
      intro b hb
      exact h b (by simp [hb])
    simp only [product]
    exact Nat.mul_pos ha (ih hs)

theorem baseRange_iff_residues : BaseRange ↔ BaseRangeResidue := by
  constructor
  · intro all A M start nd hn hbound hsmall hrange hstart
    exact all A M start nd hn hbound hsmall hrange
  · intro checked A M start nd hn hbound hsmall hrange
    have hT : 0 < product A := product_positive A (fun a ha => (hbound a ha).1)
    exact covered_all_shifts_of_residues A.length (product A) M hT
      (fun r hr => checked A M r nd hn hbound hsmall hrange hr) start

#print axioms covered_shift_period
#print axioms covered_all_shifts_of_residues
#print axioms baseRange_iff_residues

end Erdos708.IntegralBound
