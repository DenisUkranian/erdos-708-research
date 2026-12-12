import OmegaSaving

/-! A prime row can be deleted while reducing the interval length to the
new source maximum. The same left endpoint is used for both intervals. -/
namespace Erdos708.IntegralBound
open Finset

theorem drop_prime_row (A : Finset ℕ) (M s p : ℕ) (hn : 2 ≤ A.card)
    (hp : p ∈ A) (pp : p.Prime) (bound : ∀ a ∈ A, 2 ≤ a ∧ a ≤ M) :
    ∃ (A' : Finset ℕ) (M' : ℕ), A'.card+1 = A.card ∧ M' ∈ A' ∧
      (∀ a ∈ A', 2 ≤ a ∧ a ≤ M') ∧ M' ≤ M ∧ tau A M s ≤ tau A' M' s + 1 := by
  let T := A.erase p
  have sub : T ⊆ A := erase_subset _ _
  have size : T.card + 1 = A.card := card_erase_add_one hp
  have ne : T.Nonempty := card_pos.mp (by omega)
  let m := T.max' ne
  have top : m ∈ T := T.max'_mem ne
  have small : m ≤ M := (bound m (sub top)).2
  have src : ∀ a ∈ T, 2 ≤ a ∧ a ≤ m := fun a h =>
    ⟨(bound a (sub h)).1, T.le_max' a h⟩
  refine ⟨T,m,size,top,src,small,?_⟩
  obtain ⟨C,ci,cs,d⟩ := tau_attained T m s src
  have wide : C ⊆ Ioc s (s+M) := ci.trans (Ioc_subset_Ioc_right (Nat.add_le_add_left small _))
  have nz : ∀ b ∈ Ioc s (s+M), b ≠ 0 := fun b h =>
    (Nat.zero_le s |>.trans_lt (mem_Ioc.mp h).1).ne'
  obtain ⟨B,bi,d',bs⟩ := pay_remaining _ _ _ _ nz wide (full_supply_finset A M s bound)
    (prod_dvd_prod_of_subset T A (fun a => a) sub) d
  have tn : (∏ a ∈ T, a) ≠ 0 := prod_ne_zero_iff.mpr
    (fun a h => by have := (src a h).1; omega)
  have prod : p * (∏ a ∈ T, a) = ∏ a ∈ A, a := mul_prod_erase A (fun a => a) hp
  have unit : p.primeFactorsList.length = 1 := ArithmeticFunction.cardFactors_apply_prime pp
  rw [← prod,mul_omega pp.ne_zero tn,unit] at bs
  dsimp only at bs
  exact (Nat.sInf_le (s := coverSizes A M s) (m := B.card) ⟨B,bi,rfl,d'⟩).trans (by omega)

#print axioms drop_prime_row
end Erdos708.IntegralBound
