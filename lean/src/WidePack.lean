import Mathlib.Tactic

/-! Two factors whose squares lie within the capacity may share a site. -/
namespace Erdos708.IntegralBound

theorem pack_pairs (M t : ℕ) (L : List ℕ) (h : ∀ d ∈ L, 0 < d ∧ t*d^2 ≤ M) :
    ∃ B : List ℕ, (∀ d ∈ B, 0 < d ∧ t*d ≤ M) ∧ B.prod = L.prod ∧
      2*B.length ≤ L.length + 1 := by
  induction L using List.twoStepInduction with
  | nil => exact ⟨[],by simp⟩
  | singleton x =>
    obtain ⟨pos,hx⟩ := h x (by simp)
    have cap := (Nat.mul_le_mul_left t (show x ≤ x^2 by nlinarith)).trans hx
    exact ⟨[x],by simp [pos,cap]⟩
  | cons_cons x y L ih _ =>
    obtain ⟨px,hx⟩ := h x (by simp)
    obtain ⟨py,hy⟩ := h y (by simp)
    obtain ⟨B,hB,eq,len⟩ := ih (fun d hd => h d (by simp [hd]))
    have cap : t*(x*y) ≤ M := by
      rcases le_total x y with he | he
      · exact (Nat.mul_le_mul_left _ (show x*y ≤ y^2 by nlinarith)).trans hy
      · exact (Nat.mul_le_mul_left _ (show x*y ≤ x^2 by nlinarith)).trans hx
    refine ⟨(x*y)::B,?_,by simp [eq,mul_assoc],by simp only [List.length_cons]; omega⟩
    intro d hd
    rcases List.mem_cons.mp hd with rfl | hd
    · exact ⟨Nat.mul_pos px py,cap⟩
    · exact hB d hd

#print axioms pack_pairs
end Erdos708.IntegralBound
