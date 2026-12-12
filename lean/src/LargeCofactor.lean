import RowBasics
import CofactorSizes

namespace Erdos708.IntegralBound

/-- Estimate for the complementary factor of the unique large prime in
a row. The square test permits twice the residual price budget. -/
theorem cofactor_cost (M D : Nat) (z c E : Nat → Nat) (xs : List Nat)
    (hm : 2401 ≤ M) (h : ∀ p ∈ xs, FactorOK M D z c E p)
    (size : (product xs)^2 ≤ M)
    (cap : ∀ p ∈ xs, E p * c p ≤ 2 * (D - (xs.map z).sum)) :
    (xs.map c).sum ≤ D - (xs.map z).sum := by
  have sq : ∀ p ∈ xs, p^2 ≤ M := by
    intro p hp
    have hl := base_in_product xs (fun r hr => (h r hr).pos) p hp
    exact Nat.le_trans (Nat.pow_le_pow_left hl 2) size
  by_cases ex : ∃ p ∈ xs, E p = 2
  case neg =>
    have hg : ∀ p ∈ xs, M ≤ p^(E p) := by
      intro p hp
      have h₂ := (h p hp).at_least_two (sq p hp)
      have hne : E p ≠ 2 := fun he => ex ⟨p,hp,he⟩
      exact Nat.le_of_lt ((exponent_growth p (E p) M (h p hp).parity.1 hm
        (h p hp).exponent).2.2.1 (by omega))
    have hh := product_half_mass xs c E M _ (by omega)
      (fun p hp => (h p hp).pos) hg cap size
    omega
  obtain ⟨p,hp,ep⟩ := ex
  have pp := h p hp
  have hg := (exponent_growth p (E p) M pp.parity.1 hm pp.exponent).1 ep
  let s := xs.erase p
  have perm : xs.Perm (p::s) := List.perm_cons_erase hp
  have sub : s ⊆ xs := List.erase_sublist.subset
  have hs : ∀ r ∈ s, FactorOK M D z c E r := fun r hr => h r (sub hr)
  rw [product_perm perm, product] at size
  have hsmall := remove_again M p (product s) 1 5 (by omega) (by simpa using size) hg
  have sz : product s ≤ 2 := by
    by_cases h3 : 3 ≤ product s
    · have := Nat.pow_le_pow_left h3 2
      omega
    omega
  have cp := cap p hp
  rw [ep] at cp
  rw [sum_perm_nat c perm, sum_perm_nat z perm]
  rw [sum_perm_nat z perm] at cp cap
  rcases tiny_shape s (fun r hr => (hs r hr).parity) (by omega) with hs0|hs2|hs3|hs4
  · simp [hs0] at cp ⊢
    omega
  · have h₂ := hs 2 (by simp [hs2])
    have c₂ := cap 2 (sub (by simp [hs2]))
    have e₂ := h₂.at_least_two (by omega)
    have hc := Nat.mul_le_mul_right (c 2) e₂
    simp [hs2] at c₂ cp ⊢
    by_cases cz : c 2 = 0
    · omega
    by_cases pz : c p = 0
    · omega
    have zp := pp.price_bound (sq p hp) (by omega)
    have fp := pp.fee
    rw [ep] at fp
    have := price2 h₂ hm (by omega)
    omega
  · simp [hs3,product] at sz
  · simp [hs4,product] at sz

#print axioms cofactor_cost
end Erdos708.IntegralBound
