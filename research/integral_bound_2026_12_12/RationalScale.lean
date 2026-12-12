import ScaledVertex

/-! Simultaneous denominator clearing for the primal and dual data of a rational
vertex. The same scale preserves the fractional set, tight rows and dual value. -/
namespace Erdos708.IntegralBound

def rationalPrice (ps : List Nat) (z : Nat → ℚ) (i : Nat) : ℚ :=
  (ps.map (fun p => (valuation p i : ℚ) * z p)).sum

private theorem clear_prices (qs : List ℚ) :
    ∃ d : ℤ, 0 < d ∧ ∀ q ∈ qs, ∃ k : ℤ, (k : ℚ) = (d : ℚ) * q := by
  induction qs with
  | nil => exact ⟨1, by decide, by simp⟩
  | cons q qs ih =>
    obtain ⟨d,hd,h⟩ := ih
    refine ⟨d * q.den, mul_pos hd (by exact_mod_cast q.den_pos), ?_⟩
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · refine ⟨d * a.num, ?_⟩
      simp only [Int.cast_mul, Int.cast_natCast, mul_assoc, Rat.den_mul_eq_num]
    · obtain ⟨k,hk⟩ := h a ha
      refine ⟨k * q.den, ?_⟩
      rw [Int.cast_mul, Int.cast_mul, hk]
      ring

private theorem rational_scaled_sum (I : List Nat) (d : ℤ) (f : Nat → ℚ) (g : Nat → ℤ)
    (eq : ∀ i ∈ I, (g i : ℚ) = d * f i) :
    (((I.map g).sum : ℤ) : ℚ) = d * (I.map f).sum := by
  induction I with
  | nil => simp
  | cons i I ih =>
    have hi := eq i (by simp)
    have ht := ih fun j hj => eq j (by simp [hj])
    simp only [List.map_cons, List.sum_cons, Int.cast_add, hi, ht, mul_add]

/-- Pass from an arbitrary rational LP certificate to the integer-valued
certificate used by the rounding and residual estimates. -/
theorem rational_scale (T : Nat) (I ps : List Nat) (x z : Nat → ℚ) (bs : List Nat)
    (box : ∀ i ∈ I, 0 ≤ x i ∧ x i ≤ 1)
    (zp : ∀ p ∈ ps, 0 ≤ z p ∧ z p ≤ 1)
    (primal : ∀ p ∈ ps, (T.factorization p : ℚ) ≤
      (I.map (fun i => x i * (valuation p i : ℚ))).sum)
    (sub : bs.Sublist ps)
    (rank : bs.length = (I.filter (fun i => decide (0 < x i ∧ x i < 1))).length)
    (tight : ∀ p ∈ bs, (I.map (fun i => x i * (valuation p i : ℚ))).sum =
      (T.factorization p : ℚ))
    (active : ∀ p ∈ bs, ∃ i ∈ I, (0 < x i ∧ x i < 1) ∧ 0 < valuation p i)
    (slack : ∀ i ∈ I, (0 < x i ∧ x i < 1) → rationalPrice ps z i ≤ 1)
    (dual : (I.map x).sum = rationalPrice ps z T -
      (I.map (fun i => max (rationalPrice ps z i - 1) 0)).sum) :
    Nonempty (ScaledVertex T I ps) := by
  obtain ⟨D,pos,cleared⟩ := clear_prices (I.map x ++ ps.map z)
  choose! num eq using cleared
  have hd : 0 < (D : ℚ) := by exact_mod_cast pos
  let X := fun i => num (x i)
  let Z := fun p => (num (z p)).toNat
  have hx : ∀ i ∈ I, (X i : ℚ) = (D : ℚ) * x i :=
    fun _ hi => eq _ (List.mem_append.mpr (Or.inl (List.mem_map_of_mem hi)))
  have hz : ∀ p ∈ ps, (Z p : ℚ) = (D : ℚ) * z p := by
    intro p hp
    have et := eq (z p) (List.mem_append.mpr (Or.inr (List.mem_map_of_mem hp)))
    have hpos : 0 ≤ (num (z p) : ℚ) := et.symm ▸ mul_nonneg hd.le (zp p hp).1
    have hn : 0 ≤ num (z p) := by exact_mod_cast hpos
    rw [← et, ← Int.toNat_of_nonneg hn, Int.cast_natCast]
  have val (p : Nat) :
      (↑(I.map (fun i => X i * (valuation p i : ℤ))).sum : ℚ) =
        D * (I.map (fun i => x i * (valuation p i : ℚ))).sum := by
    apply rational_scaled_sum
    intro i hi
    simp only [Int.cast_mul, Int.cast_natCast, hx i hi, mul_assoc]
  have price (i : Nat) : (totalPrice ps Z i : ℚ) = (D : ℚ) * rationalPrice ps z i := by
    unfold totalPrice rationalPrice
    apply rational_scaled_sum
    intro p hp
    simp only [Int.cast_mul, Int.cast_natCast, hz p hp, valuation]
    ring
  have frac : fractional D I X = I.filter (fun i => decide (0 < x i ∧ x i < 1)) := by
    apply List.filter_congr
    intro i hi
    rw [Bool.eq_iff_iff, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq,
      decide_eq_true_eq, ← Int.cast_lt (R := ℚ), ← Int.cast_lt (R := ℚ)]
    simp only [Int.cast_zero, hx i hi, mul_pos_iff_of_pos_left hd, mul_lt_iff_lt_one_right hd]
  refine ⟨⟨D, pos, Z, ?_, X, ?_, ?_, bs, sub, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro p hp
    rw [← Int.cast_le (R := ℚ), Int.cast_natCast, hz p hp]
    exact mul_le_of_le_one_right hd.le (zp p hp).2
  · intro i hi
    rw [← Int.cast_le (R := ℚ), ← Int.cast_le (R := ℚ), Int.cast_zero, hx i hi]
    exact ⟨mul_nonneg hd.le (box i hi).1, mul_le_of_le_one_right hd.le (box i hi).2⟩
  · intro p hp
    rw [← Int.cast_le (R := ℚ), val, Int.cast_mul, Int.cast_natCast]
    exact mul_le_mul_of_nonneg_left (primal p hp) hd.le
  · rw [frac, rank]
  · intro p hp
    apply Int.cast_injective (α := ℚ)
    rw [val, tight p hp, Int.cast_mul, Int.cast_natCast]
  · intro p hp
    obtain ⟨i,hi,hf,hv⟩ := active p hp
    rw [frac]
    exact ⟨i,List.mem_filter.mpr ⟨hi,decide_eq_true hf⟩,hv⟩
  · rw [frac]
    intro i hi
    obtain ⟨hi,hf⟩ := List.mem_filter.mp hi
    rw [← Int.cast_le (R := ℚ), price]
    exact mul_le_of_le_one_right hd.le (slack i hi (of_decide_eq_true hf))
  · apply Int.cast_injective (α := ℚ)
    rw [rational_scaled_sum I D x X hx, dual, mul_sub, Int.cast_sub, price]
    congr 1
    symm
    apply rational_scaled_sum
    intro i _
    rw [hinge, Int.cast_max, Int.cast_sub, price, Int.cast_zero,
        mul_max_of_nonneg _ _ hd.le, mul_sub, mul_one, mul_zero]

#print axioms rational_scale
end Erdos708.IntegralBound
