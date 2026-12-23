import Near17

/-! # Spacing of the odd singleton primes -/

namespace Erdos708.IntegralBound.Explicit
open Finset

theorem spacing {S : Finset ℕ} {r v : ℝ} (ne : S.Nonempty) (odd : ∀ p ∈ S, Odd p)
    (low : ∀ p ∈ S, (p:ℝ) ≤ r) (high : ∀ p ∈ S, r - (p:ℝ) ≤ v) :
    ((S.card:ℝ)-1)*2 ≤ v := by
  let a := S.min' ne
  let b := S.max' ne
  have ha : a ∈ S := min'_mem _ _
  have hb : b ∈ S := max'_mem _ _
  have hab : a ≤ b := min'_le _ _ hb
  have h : S.card ≤ (Icc (a/2) (b/2)).card := by
    apply card_le_card_of_injOn (fun p => p/2)
    · intro p hp
      exact mem_Icc.mpr ⟨Nat.div_le_div_right (min'_le _ _ hp),
        Nat.div_le_div_right (le_max' _ _ hp)⟩
    · intro x hx y hy e
      obtain ⟨i,hi⟩ := odd x hx
      obtain ⟨j,hj⟩ := odd y hy
      change x/2 = y/2 at e
      omega
  rw [Nat.card_Icc] at h
  have h' : 2*S.card + a ≤ b + 2 := by
    obtain ⟨i,hi⟩ := odd a ha
    obtain ⟨j,hj⟩ := odd b hb
    omega
  have h'' : (2:ℝ)*S.card + a ≤ (b:ℝ) + 2 := by exact_mod_cast h'
  linarith [low b hb, high a ha]

end Erdos708.IntegralBound.Explicit
