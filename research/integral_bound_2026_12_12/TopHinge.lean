import PriceReduction

namespace Erdos708.IntegralBound

private theorem source_upper (A : List Nat) (M : Nat) (bound : ∀ a ∈ A, a ≤ M) :
    product A ≤ M ^ A.length := by
  induction A with
  | nil => simp [product]
  | cons a as ih =>
    rw [product, List.length_cons, Nat.pow_succ']
    exact Nat.mul_le_mul (bound a List.mem_cons_self)
      (ih (fun b hb => bound b (List.mem_cons_of_mem a hb)))

/-- Distinctness makes the product bound strict already on the first two factors. -/
theorem source_strict (A : List Nat) (M T : Nat) (nd : A.Nodup) (hn : 2 ≤ A.length)
    (bound : ∀ a ∈ A, 2 ≤ a ∧ a ≤ M) (hd : T ∣ product A) : T < M^A.length := by
  apply lt_of_le_of_lt (Nat.le_of_dvd (product_positive A (fun a ha => (bound a ha).1)) hd)
  obtain ⟨a, tail, rfl⟩ := List.exists_cons_of_length_pos (show 0 < A.length by omega)
  obtain ⟨b, as, rfl⟩ := List.exists_cons_of_length_pos
    (show 0 < tail.length by simp only [List.length_cons] at hn; omega)
  have ha := bound a (by simp)
  have hb := bound b (by simp)
  have ne : a ≠ b := fun h => (List.nodup_cons.mp nd).1 (by simp [h])
  have pair : a*b < M*M := by
    by_cases h : a < M
    · exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right h (by omega))
        (Nat.mul_le_mul_left M hb.2)
    · exact lt_of_le_of_lt (Nat.mul_le_mul_right b ha.2)
        (Nat.mul_lt_mul_of_pos_left (by omega) (by omega))
  have rest : ∀ c ∈ as, 2 ≤ c ∧ c ≤ M := fun c hc => bound c (by simp [hc])
  simp only [product, List.length_cons, Nat.pow_succ', ← Nat.mul_assoc]
  exact lt_of_lt_of_le
    (Nat.mul_lt_mul_of_pos_right pair (product_positive as (fun c hc => (rest c hc).1)))
    (Nat.mul_le_mul_left (M*M) (source_upper as M (fun c hc => (rest c hc).2)))

private theorem interval_multiple (M start d : Nat) (hd : 0 < d) (le : d ≤ M) :
    ∃ i ∈ intervalList M start, i ≠ 0 ∧ d ∣ i := by
  have lower := Nat.lt_mul_div_succ start hd
  refine ⟨d * (start / d + 1), List.mem_range'_1.mpr ⟨lower, ?_⟩, by omega,
    Nat.dvd_mul_right _ _⟩
  have upper := Nat.mul_div_le start d
  rw [Nat.mul_add, Nat.mul_one]
  omega

/-- At a single site, the total excess covers the separate prime excesses. -/
theorem site_hinge (D : Int) (pos : 0 < D) (ps : List Nat) (z : Nat → Nat) (i : Nat) :
    (ps.map (fun p => hinge D ((i.factorization p : Int) * z p))).sum ≤
      hinge D (totalPrice ps z i) := by
  unfold totalPrice
  induction ps with
  | nil => simp [hinge]
  | cons p ps ih =>
    have hp : 0 ≤ (i.factorization p : Int) * z p := by positivity
    have ht : 0 ≤ (ps.map (fun p => (i.factorization p : Int) * z p)).sum := by
      apply List.sum_nonneg
      intro x hx
      obtain ⟨q, _, rfl⟩ := List.mem_map.mp hx
      positivity
    simp only [List.map_cons, List.sum_cons]
    unfold hinge at ih ⊢
    omega

/-- Each largest prime power at most M occurs at some site in the translated
interval. Collisions are covered by superadditivity of the hinge. -/
theorem top_hinge (M start : Nat) (D : Int) (ps : List Nat) (z : Nat → Nat) (pos : 0 < D)
    (pr : ∀ p ∈ ps, Nat.Prime p) (pm : ∀ p ∈ ps, p ≤ M) :
    (ps.map (fun p => hinge D ((Nat.log p M : Int) * z p))).sum ≤
      ((intervalList M start).map (fun i => hinge D (totalPrice ps z i))).sum := by
  apply matrix_bound ps (intervalList M start) _ _
    (fun p i => hinge D ((i.factorization p : Int) * z p))
  · intro p hp
    have prime := pr p hp
    have mpos := lt_of_lt_of_le prime.pos (pm p hp)
    obtain ⟨i, hi, ip, hpow⟩ := interval_multiple M start (p ^ Nat.log p M)
      (Nat.pow_pos prime.pos) (Nat.pow_log_le_self p mpos.ne')
    have he := (prime.pow_dvd_iff_le_factorization ip).mp hpow
    have hprice := Int.mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr he) (Int.natCast_nonneg (z p))
    refine le_trans (b := hinge D ((i.factorization p : Int) * z p)) ?_ ?_
    · unfold hinge
      omega
    · apply List.single_le_sum _ _ (List.mem_map_of_mem hi)
      intro x hx
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hx
      exact le_max_right _ _
  · exact fun i _ => site_hinge D pos ps z i

end Erdos708.IntegralBound
