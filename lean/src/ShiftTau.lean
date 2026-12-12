import StrictResult

/-! Translation by a multiple of the source product preserves each
cover size. Thus the starting point can be reduced to one period. -/
namespace Erdos708.IntegralBound
open Finset

private theorem shift_prod (Z : ℕ) (B : Finset ℕ) (f : ℕ → ℕ)
    (h : ∀ b ∈ B, b ≡ f b [MOD Z]) :
    (∏ b ∈ B, b) ≡ (∏ b ∈ B, f b) [MOD Z] := by
  induction B using Finset.induction_on with
  | empty => rw [prod_empty,prod_empty]
  | @insert b B hb ih =>
    rw [prod_insert hb, prod_insert hb]
    exact (h b (mem_insert_self _ _)).mul (ih fun x hx => h x (mem_insert_of_mem hx))

private theorem tau_translate (A : Finset ℕ) (M s t : ℕ)
    (bound : ∀ a ∈ A, 2 ≤ a ∧ a ≤ M)
    (eq : s ≡ t [MOD ∏ a ∈ A, a]) : tau A M t ≤ tau A M s := by
  obtain ⟨B,sub,size,dv⟩ := tau_attained A M s bound
  let f := fun x : ℕ => t + (x-s)
  have inj : Set.InjOn f (B : Set ℕ) := by
    intro x hx y hy same
    have bx := (mem_Ioc.mp (sub hx)).1
    have by' := (mem_Ioc.mp (sub hy)).1
    unfold f at same
    omega
  apply Nat.sInf_le (s := coverSizes A M t)
  refine ⟨B.image f,?_,(card_image_of_injOn inj).trans size,?_⟩
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    have bx := mem_Ioc.mp (sub hx)
    rw [mem_Ioc]
    unfold f
    omega
  · rw [prod_image inj]
    have congr := shift_prod (∏ a ∈ A, a) B f (fun b hb => by
      have lo := (mem_Ioc.mp (sub hb)).1
      simpa only [f, Nat.add_sub_of_le lo.le] using eq.add_right (b-s))
    exact (congr.dvd_iff dvd_rfl).mp dv

theorem tau_residue (A : Finset ℕ) (M s : ℕ) (bound : ∀ a ∈ A, 2 ≤ a ∧ a ≤ M) :
    tau A M s = tau A M (s % (∏ a ∈ A, a)) := by
  have eq := Nat.mod_modEq s (∏ a ∈ A, a)
  exact le_antisymm (tau_translate A M _ _ bound eq) (tau_translate A M _ _ bound eq.symm)

#print axioms tau_residue
end Erdos708.IntegralBound
