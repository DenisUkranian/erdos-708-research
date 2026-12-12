import IntervalSupply

/-! The short residual products in the proof of Lemma 9. -/
namespace Erdos708.IntegralBound

private theorem small_shape (xs : List Nat) (hp : ∀ p ∈ xs, 2 ≤ p)
    (size : product xs ≤ 7) :
    xs = [] ∨ (∃ x, xs = [x]) ∨ ∃ x y, xs = [x,y] ∧ x ≤ 3 ∧ y ≤ 3 := by
  match xs with
  | [] => exact .inl rfl
  | [x] => exact .inr (.inl ⟨x, rfl⟩)
  | [x,y] =>
    simp only [List.forall_mem_cons] at hp
    simp only [product, Nat.mul_one] at size
    have := Nat.mul_le_mul_left x hp.2.1
    have := Nat.mul_le_mul_right y hp.1
    exact .inr (.inr ⟨x,y,rfl,by omega,by omega⟩)
  | x :: y :: z :: zs =>
    simp only [List.forall_mem_cons] at hp
    have hz : 1 ≤ product zs := by
      have h := hp.2.2.2
      clear hp size
      induction zs with
      | nil => exact Nat.le_refl _
      | cons w ws ih =>
        rw [product]
        exact Nat.mul_pos (by have := h w (by simp); omega)
          (ih (fun p hm => h p (by simp [hm])))
    have h8 := Nat.mul_le_mul hp.1 (Nat.mul_le_mul hp.2.1 (Nat.mul_le_mul hp.2.2.1 hz))
    simp only [product] at size
    omega

theorem small_mass (xs : List Nat) (cost : Nat → Nat) (B : Nat)
    (hp : ∀ p ∈ xs, 2 ≤ p)
    (cap : ∀ p ∈ xs, (if p = 2 then 21 else if p = 3 then 15 else 7) * cost p ≤ B)
    (size : product xs ≤ 7) : 6 * (xs.map cost).sum ≤ B := by
  rcases small_shape xs hp size with rfl | ⟨x,rfl⟩ | ⟨x,y,rfl,hx,hy⟩
  · simp
  · have h := cap x (by simp)
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    split at h
    · omega
    split at h <;> omega
  · have mid : ∀ a ∈ [x,y], a ≤ 3 → 15 * cost a ≤ B := by
      intro a ha h3
      have := hp a ha
      have h := cap a ha
      split at h
      · omega
      split at h <;> omega
    have := mid x (by simp) hx
    have := mid y (by simp) hy
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    omega

theorem tiny_shape (xs : List Nat) (hp : ∀ p ∈ xs, 2 ≤ p ∧ (p = 2 ∨ p%2 = 1))
    (size : product xs ≤ 4) : xs = [] ∨ xs = [2] ∨ xs = [3] ∨ xs = [2,2] := by
  rcases small_shape xs (fun p h => (hp p h).1) (by omega) with
    rfl | ⟨x,rfl⟩ | ⟨x,y,rfl,_,_⟩
  · exact .inl rfl
  · have := hp x (by simp)
    simp only [product, Nat.mul_one] at size
    rcases (show x = 2 ∨ x = 3 by omega) with rfl|rfl <;> simp
  · have hx := (hp x (by simp)).1
    have hy := (hp y (by simp)).1
    simp only [product, Nat.mul_one] at size
    have := Nat.mul_le_mul_left x hy
    have := Nat.mul_le_mul_right y hx
    rw [show x = 2 by omega, show y = 2 by omega]
    simp

end Erdos708.IntegralBound
