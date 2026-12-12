import RootTransfer

namespace Erdos708.IntegralBound.Root
open Finset
noncomputable section

structure Allocation (A : Finset ℕ) (T : ℕ) (b : ℕ → ℕ) : Prop where
  divides : ∀ a ∈ A, b a ∣ a
  total : ∏ a ∈ A, b a = T

theorem allocate (A : Finset ℕ) (T : ℕ) (hd : T ∣ ∏ a ∈ A, a) :
    ∃ b, Allocation A T b := by
  induction A using Finset.induction_on generalizing T with
  | empty =>
    simp only [prod_empty,Nat.dvd_one] at hd
    exact ⟨fun _ => 1,by simp,by simp [hd]⟩
  | @insert a A ha ih =>
    rw [prod_insert ha] at hd
    obtain ⟨u,v,hu,hv,rfl⟩ := Nat.dvd_mul.mp hd
    obtain ⟨b,h⟩ := ih v hv
    refine ⟨Function.update b a u,?_,?_⟩
    · intro x hx
      rcases mem_insert.mp hx with rfl|m
      · simpa using hu
      · rw [Function.update_of_ne (show x ≠ a from fun e => ha (e ▸ m))]
        exact h.divides x m
    · rw [prod_insert ha,Function.update_self,← h.total]
      exact congrArg (u * ·) (prod_congr rfl fun x m =>
        Function.update_of_ne (show x ≠ a from fun e => ha (e ▸ m)) _ _)

theorem mass_product (A P : Finset ℕ) (z : ℕ → ℝ) (b : ℕ → ℕ)
    (pos : ∀ a ∈ A, 0 < b a) :
    mass P z (∏ a ∈ A, b a) = ∑ a ∈ A, mass P z (b a) := by
  induction A using Finset.induction_on with
  | empty => simp [mass]
  | @insert a A ha ih =>
    have tail := fun x hx => pos x (mem_insert_of_mem hx)
    rw [prod_insert ha,sum_insert ha,mass_mul P z (pos a (mem_insert_self _ _)).ne'
      (prod_pos tail).ne',ih tail]

theorem mass_mono (P : Finset ℕ) (z : ℕ → ℝ) (nn : ∀ p ∈ P, 0 ≤ z p)
    {d a : ℕ} (ap : 0 < a) (dv : d ∣ a) : mass P z d ≤ mass P z a := by
  obtain ⟨c,rfl⟩ := dv
  rw [mass_mul P z (Nat.pos_of_mul_pos_right ap).ne' (Nat.pos_of_mul_pos_left ap).ne']
  exact le_add_of_nonneg_right (sum_nonneg fun p hp => mul_nonneg (nn p hp) (by positivity))

def shortfall (A P : Finset ℕ) (z : ℕ → ℝ) (b : ℕ → ℕ) :=
  ∑ a ∈ A, max (2 - mass P z (b a)) 0

theorem Prices.budget {T M s n : ℕ} {z : ℕ → ℝ} {A : Finset ℕ} {b : ℕ → ℕ}
    (h : Prices T M s (g n) z) (alloc : Allocation A T b)
    (size : A.card = n) (sub : A ⊆ Ioc 0 M) :
    gap T.primeFactors z M s + stock T.primeFactors z M +
      shortfall A T.primeFactors z b ≤ (deficit n:ℝ) + fees T.primeFactors z := by
  let P := T.primeFactors
  have nn := fun p hp => (h.unit p hp).1
  have tr := transfer P z M s (fun _ hp => (Nat.mem_primeFactors.mp hp).1) nn h.scaled
  have ap := fun a ha => (mem_Ioc.mp (sub (a := a) ha)).1
  have tot : mass P z T = ∑ a ∈ A, mass P z (b a) := by
    rw [← alloc.total]
    exact mass_product A P z b (fun a ha => Nat.pos_of_dvd_of_pos (alloc.divides a ha) (ap a ha))
  have row (a) (ha : a ∈ A) :
      max (2 - mass P z (b a)) 0 + mass P z (b a) ≤ 2 + max (mass P z a - 2) 0 := by
    have m := mass_mono P z nn (ap a ha) (alloc.divides a ha)
    rw [← max_add_add_right]
    exact max_le (by linarith [le_max_right (mass P z a - 2) 0])
      (by linarith [le_max_left (mass P z a - 2) 0])
  have a := sum_le_sum row
  rw [sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,size,← tot] at a
  have c := sum_le_sum_of_subset_of_nonneg (f := fun i => max (mass P z i - 2) 0)
    sub (fun _ _ _ => le_max_right _ _)
  have d : 2*(n:ℝ) ≤ (deficit n:ℝ) + g n := by
    exact_mod_cast (show 2*n ≤ deficit n + g n by unfold deficit; omega)
  unfold shortfall
  unfold P at *
  linarith [h.lower]

end
end Erdos708.IntegralBound.Root
