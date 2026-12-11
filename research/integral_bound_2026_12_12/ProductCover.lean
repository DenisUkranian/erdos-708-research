import Surplus

/-! From a fractional primal certificate to divisibility of the actual product.
No factorization library is required. The factor list can use arbitrary bases,
provided the local products divide their sites. -/
namespace Erdos708.IntegralBound

def product : List Nat → Nat
  | [] => 1
  | a :: as => a * product as

def factors (ps : List Nat) (v : Nat → Nat) : Nat :=
  product (ps.map (fun p => p ^ v p))

theorem factors_add (ps : List Nat) (a b : Nat → Nat) :
    factors ps (fun p => a p + b p) = factors ps a * factors ps b := by
  unfold factors
  induction ps with
  | nil => simp [product]
  | cons p ps ih =>
    simp only [List.map_cons, product, ih]
    rw [Nat.pow_add]
    exact Nat.mul_mul_mul_comm _ _ _ _

theorem factors_mono (ps : List Nat) (a b : Nat → Nat)
    (h : ∀ p ∈ ps, a p ≤ b p) : factors ps a ∣ factors ps b := by
  unfold factors
  induction ps with
  | nil => exact Nat.dvd_refl _
  | cons p ps ih =>
    simp only [List.map_cons, product]
    exact Nat.mul_dvd_mul (Nat.pow_dvd_pow p (h p (by simp)))
      (ih (fun q hq => h q (by simp [hq])))

theorem factors_collect (ps B : List Nat) (v : Nat → Nat → Nat)
    (local_dvd : ∀ i ∈ B, factors ps (fun p => v p i) ∣ i) :
    factors ps (fun p => (B.map (v p)).sum) ∣ product B := by
  induction B with
  | nil =>
    clear local_dvd
    suffices factors ps (fun _ => 0) = 1 by
      simp only [List.map_nil, List.sum_nil, this, product]; exact Nat.dvd_refl _
    unfold factors
    induction ps with
    | nil => rfl
    | cons p ps ih => simp only [List.map_cons, product, ih]; simp
  | cons i is ih =>
    simp only [List.map_cons, List.sum_cons, product]
    rw [factors_add ps (fun p => v p i) (fun p => (is.map (v p)).sum)]
    exact Nat.mul_dvd_mul (local_dvd i (by simp)) (ih (fun j hj => local_dvd j (by simp [hj])))

theorem round_coordinate (D : Int) (I : List Nat) (x : Nat → Int) (v : Nat → Nat)
    (box : ∀ i ∈ I, 0 ≤ x i ∧ x i ≤ D) :
    (I.map (fun i => x i * (v i : Int))).sum ≤ D * (((support I x).map v).sum : Int) := by
  unfold support
  induction I with
  | nil => simp
  | cons i is ih =>
    have hi := box i (by simp)
    have ht := ih (fun j hj => box j (by simp [hj]))
    by_cases pos : 0 < x i
    · have hv := Int.mul_le_mul_of_nonneg_right hi.2 (show 0 ≤ (v i : Int) by omega)
      simp [List.filter_cons, pos, Int.mul_add]
      omega
    · have hz : x i = 0 := by omega
      simpa [List.filter_cons, hz] using ht

/-- Divisibility after rounding, using only sitewise divisibility and
fractional valuation constraints. -/
theorem support_product (D : Int) (T : Nat) (I ps : List Nat) (x : Nat → Int)
    (v : Nat → Nat → Nat) (demand : Nat → Nat) (hD : 0 < D)
    (box : ∀ i ∈ I, 0 ≤ x i ∧ x i ≤ D)
    (goal : T ∣ factors ps demand)
    (local_dvd : ∀ i ∈ I, factors ps (fun p => v p i) ∣ i)
    (primal : ∀ p ∈ ps, D * (demand p : Int) ≤
      (I.map (fun i => x i * (v p i : Int))).sum) :
    T ∣ product (support I x) := by
  have step := factors_collect ps (support I x) v
    (fun i hi => local_dvd i (List.mem_filter.mp hi).1)
  refine Nat.dvd_trans goal (Nat.dvd_trans (factors_mono _ _ _ ?_) step)
  intro p hp
  exact Int.ofNat_le.mp (Int.le_of_mul_le_mul_left
    (Int.le_trans (primal p hp) (round_coordinate D I x (v p) box)) hD)

end Erdos708.IntegralBound

