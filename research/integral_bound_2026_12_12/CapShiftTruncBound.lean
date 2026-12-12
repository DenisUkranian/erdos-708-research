import CapShiftTrunc

/-! Seven prime-power layers with period 2520, followed by the first
layers of 11 and 13, give a pointwise upper bound. -/
namespace Erdos708.IntegralBound.CapShift

private def layers (x : Nat) := divBit 2 x + divBit 4 x + divBit 8 x +
  divBit 3 x + divBit 9 x + divBit 5 x + divBit 7 x

private theorem bit_le (p x : Nat) : divBit p x ≤ 1 := by
  unfold divBit
  split <;> omega

private theorem trunc_eq (x : Nat) : (trunc x : ℚ) / 128 = (1/2:ℚ) ^ layers x := by
  have le : layers x ≤ 7 := by
    unfold layers
    have := bit_le 2 x
    have := bit_le 4 x
    have := bit_le 8 x
    have := bit_le 3 x
    have := bit_le 9 x
    have := bit_le 5 x
    have := bit_le 7 x
    omega
  have eq : trunc x * 2 ^ layers x = 128 := Nat.div_mul_cancel (Nat.pow_dvd_pow 2 le)
  rw [one_div_pow, div_eq_div_iff (by norm_num) (by positivity),one_mul]
  exact_mod_cast eq

private theorem half_eq (p x : Nat) (f : Nat → ℚ) :
    half p f x = (1/2:ℚ)^divBit p x * f x := by
  unfold half divBit
  simp only [Nat.dvd_iff_mod_eq_zero]
  split <;> ring

private theorem prob_sum (ps : List Nat) (x : Nat) :
    prob ps x = (1/2:ℚ)^(ps.map x.factorization).sum := by
  induction ps with
  | nil => simp [prob]
  | cons p ps ih =>
    simp only [prob,List.map_cons,List.prod_cons,List.sum_cons,pow_add] at ih ⊢
    rw [ih]

private theorem layer_count (x : Nat) (hx : 0 < x) :
    divBit 13 x + (divBit 11 x + layers x) ≤
      ([2,3,5,7,11,13].map x.factorization).sum := by
  have h (p k : Nat) (pp : Nat.Prime p) :
      divBit (p^k) x ≤ 1 ∧ (divBit (p^k) x = 0 ∨ k ≤ x.factorization p) := by
    refine ⟨bit_le _ _,?_⟩
    unfold divBit
    split
    · next dv => exact .inr ((pp.pow_dvd_iff_le_factorization hx.ne').mp
        (Nat.dvd_iff_mod_eq_zero.mpr dv))
    · exact .inl rfl
  have h2 := h 2 1 Nat.prime_two
  have h4 := h 2 2 Nat.prime_two
  have h8 := h 2 3 Nat.prime_two
  have l2 : divBit 2 x + divBit 4 x + divBit 8 x ≤ x.factorization 2 := by
    norm_num at h2 h4 h8
    omega
  clear h2 h4 h8
  have h3 := h 3 1 Nat.prime_three
  have h9 := h 3 2 Nat.prime_three
  have l3 : divBit 3 x + divBit 9 x ≤ x.factorization 3 := by
    norm_num at h3 h9
    omega
  clear h3 h9
  have h5 := h 5 1 (by decide)
  have h7 := h 7 1 (by decide)
  have h11 := h 11 1 (by decide)
  have h13 := h 13 1 (by decide)
  norm_num [layers] at *
  omega

theorem trunc_bound (x p : Nat) (ps : List Nat)
    (pr : ∀ q, q ∈ ps ↔ Nat.Prime q ∧ q < p) (lo : 13 < p) (hx : 0 < x) :
    prob ps x ≤ half 13 (half 11 (fun y => (trunc y : ℚ)/128)) x := by
  have sub : [2,3,5,7,11,13] ⊆ ps := by
    intro q hq
    apply (pr q).mpr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> exact ⟨by decide,by omega⟩
  obtain ⟨l,perm,inc⟩ := List.subperm_of_subset (by decide) sub
  rw [prob_sum,half_eq,half_eq,trunc_eq,← pow_add,← pow_add]
  apply pow_le_pow_of_le_one (by norm_num) (by norm_num)
  apply (layer_count x hx).trans
  rw [← (perm.map x.factorization).sum_eq]
  exact (inc.map x.factorization).sum_le_sum (fun _ _ => Nat.zero_le _)

#print axioms trunc_bound
end Erdos708.IntegralBound.CapShift
