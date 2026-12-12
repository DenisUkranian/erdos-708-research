import IntegralBoundStart

/-! Scaled integer accounting for the 12 December 2026 integral bound.
The price denominator D also clears the fractional coordinates.
An entry represents one prime. Its two nonnegative inputs are h and δ
of Section 4. Their analytic construction is separate. -/
namespace Erdos708.IntegralBound

structure Entry where
  p : Nat
  z : Int
  stock : Int
  delta : Int

def good (D : Int) (e : Entry) : Prop :=
  0 ≤ e.z ∧ e.z ≤ D ∧ 0 ≤ e.stock ∧ 0 ≤ e.delta

def fee (D : Int) (e : Entry) : Int := D - e.z
def first (D : Int) (e : Entry) : Int := min (fee D e) e.stock
def witness (D : Int) (e : Entry) : Int := min e.delta (max (fee D e - e.stock) 0)
def residual (D : Int) (e : Entry) : Int := max (fee D e - e.stock - e.delta) 0

/-- Equation (7) summed over all primes. -/
theorem fee_split (D : Int) (ps : List Entry) (h : ∀ e ∈ ps, good D e) :
    (ps.map (fee D)).sum = (ps.map (first D)).sum +
      (ps.map (witness D)).sum + (ps.map (residual D)).sum := by
  induction ps with
  | nil => simp
  | cons e es ih =>
    have he := h e (by simp)
    have ht := ih (fun a ha => h a (by simp [ha]))
    simp only [List.map_cons, List.sum_cons]
    have head : fee D e = first D e + witness D e + residual D e := by
      unfold good at he
      unfold first witness residual fee
      omega
    omega

/-- Equation (8) for a cofactor with raw price W and capped price V.
The stock covers W-V, and delta majorizes the capped excess at V. -/
theorem residual_test (D W V : Int) (e : Entry) (he : good D e)
    (hs : e.stock ≥ W - V ∨ e.stock ≥ fee D e)
    (hd : e.delta ≥ capped D V) :
    residual D e ≤ max (2*D - e.z - W) 0 := by
  unfold good at he
  unfold capped hinge at hd
  unfold residual fee
  unfold fee at hs
  omega

/-- The rounding loss from the basis is covered by all prime fees.
The sublist orders the basis rows in the order of the full prime list. -/
theorem basis_cost (D : Int) {bs ps : List Entry} (sub : bs.Sublist ps)
    (h : ∀ e ∈ ps, good D e) :
    D * (bs.length : Int) ≤ (ps.map (fee D)).sum + (bs.map Entry.z).sum := by
  induction sub with
  | slnil => simp
  | @cons bs ps e sub ih =>
    have he := h e (by simp)
    have ht := ih (fun a ha => h a (by simp [ha]))
    have hp : 0 ≤ fee D e := by unfold good at he; unfold fee; omega
    simp only [List.map_cons, List.sum_cons]
    omega
  | @cons_cons bs ps e sub ih =>
    have ht := ih (fun a ha => h a (by simp [ha]))
    simp only [List.length_cons, Int.natCast_add, Int.ofNat_one, Int.mul_add,
      Int.mul_one, List.map_cons, List.sum_cons]
    have hp : fee D e = D - e.z := rfl
    omega

def support (I : List Nat) (x : Nat → Int) : List Nat :=
  I.filter (fun i => decide (0 < x i))

def fractional (D : Int) (I : List Nat) (x : Nat → Int) : List Nat :=
  I.filter (fun i => decide (0 < x i) && decide (x i < D))

/-- Exact cost of rounding every nonzero LP variable to one. -/
theorem rounding_identity (D : Int) (I : List Nat) (x : Nat → Int)
    (box : ∀ i ∈ I, 0 ≤ x i ∧ x i ≤ D) :
    D * ((support I x).length : Int) + ((fractional D I x).map x).sum =
    (I.map x).sum + D * ((fractional D I x).length : Int) := by
  unfold support fractional
  induction I with
  | nil => simp
  | cons i is ih =>
    have hi := box i (by simp)
    have ht := ih (fun j hj => box j (by simp [hj]))
    by_cases pos : 0 < x i <;> by_cases lt : x i < D <;>
      simp [List.filter_cons, pos, lt, Int.mul_add] <;> omega

theorem rounded_cost (D : Int) (I : List Nat) (x : Nat → Int)
    (ps bs : List Entry) (hp : ∀ e ∈ ps, good D e)
    (box : ∀ i ∈ I, 0 ≤ x i ∧ x i ≤ D) (sub : bs.Sublist ps)
    (rank : bs.length = (fractional D I x).length)
    (mass : (bs.map Entry.z).sum ≤ ((fractional D I x).map x).sum) :
    D * ((support I x).length : Int) ≤ (I.map x).sum + (ps.map (fee D)).sum := by
  have hc := basis_cost D sub hp
  rw [rank] at hc
  have hr := rounding_identity D I x box
  omega

theorem price_identity (D : Int) (rows : List Row) :
    (rows.map (fun r => 2*D - r.price)).sum =
    D * (2 * (rows.length : Int)) - (rows.map Row.price).sum := by
  induction rows with
  | nil => simp
  | cons r rs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Int.natCast_add,
      Int.ofNat_one, Int.mul_add, Int.mul_one, Int.mul_comm D 2]
    omega

end Erdos708.IntegralBound

