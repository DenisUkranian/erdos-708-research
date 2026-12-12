import RootBright

namespace Erdos708.IntegralBound.Root
open Finset Filter
noncomputable section

/-- A short-interval prime count, independent of the product problem. -/
def ShortIntervals : Prop :=
  ∀ K : ℕ, ∀ᶠ C : ℕ in atTop, ∀ n R d : ℕ, C^2 < n → R ≤ 4*n →
    C*d ≤ n.sqrt → K * (window n R d).card ≤ n.sqrt

/-- Only a lower bound on the number of eligible quotients is needed.
The bound on list overlap has already been proved. -/
def RoughQuotients : Prop :=
  ∃ L : ℕ, 1 ≤ L ∧ ∀ (P : Finset ℕ) (z : ℕ → ℝ) (M s : ℕ), L ≤ M.sqrt →
    (∀ p ∈ P, p.Prime) → (∀ p ∈ P, 0 ≤ z p ∧ z p ≤ 1) → SmallMass P z M →
    L * (∑ p ∈ bright P z M, (1:ℝ)/p) ≤ 1 →
    ∃ w : Windows, width w ≤ L ∧ Abundant w P z M s L

theorem error_small (short : ShortIntervals) (K : ℕ) :
    ∀ᶠ C : ℕ in atTop, ∀ n A M s T b z D u, Record C n A M s →
      Data n A M s T b z D u → K * errorSize n M T ≤ (n.sqrt:ℝ) := by
  filter_upwards [short (6*K),eventually_ge_atTop (6*K),eventually_ge_atTop 600] with C h k hc
  intro n A M s T b z D u r a
  have v : C * deficit n ≤ n.sqrt := Nat.le_sqrt.mpr (by rw [← sq]; exact r.fails.le)
  have f : 6*K*(fringe T M).card ≤ n.sqrt := by
    by_cases e : (fringe T M).Nonempty
    · obtain ⟨p,hp⟩ := e
      have sub : fringe T M ⊆ window n M.sqrt (deficit n) :=
        fun q m => (a.in_window r hc q m).2
      exact (Nat.mul_le_mul_left _ (card_le_card sub)).trans
        (h n _ _ r.big (a.in_window r hc p hp).1 v)
    · simp [not_nonempty_iff_eq_empty.mp e]
  have v' := (Nat.mul_le_mul_right _ k).trans v
  have t : K*(deficit n+2+3*(fringe T M).card) ≤ n.sqrt := by
    have l := Nat.mul_le_mul_left K (deficit_pos n r.pos)
    nlinarith
  unfold errorSize
  exact_mod_cast t

theorem residual_of_sieves (short : ShortIntervals) (rough : RoughQuotients) :
    ResidualEstimates := by
  obtain ⟨L,lp,lists⟩ := rough
  obtain ⟨H,bound⟩ := uniform_width
  unfold ResidualEstimates
  filter_upwards [allowance_small,error_small short 2000000000,error_small short (22*L),
    error_small short (1200*(1+L^2)),eventually_ge_atTop 3000,
    eventually_ge_atTop (200*H),eventually_ge_atTop L] with C al e0 e1 e2 hc hH hL
  intro n A M s r _ T b z D u a
  have sub : A ⊆ Ioc 0 M := fun i m => mem_Ioc.mpr
    ⟨(show 0 < 2 by decide).trans_le (r.bound i m).1,(r.bound i m).2⟩
  have nm := card_le_card sub
  rw [r.size,Nat.card_Ioc,Nat.sub_zero] at nm
  have cr : C ≤ n.sqrt := Nat.le_sqrt.mpr (by rw [← sq]; exact r.big.le)
  have sr := Nat.sqrt_le_sqrt nm
  have nr := Nat.sqrt_le_self n
  have hm : 2401 ≤ M := by omega
  have pr : ∀ p ∈ T.primeFactors, Nat.Prime p := fun _ m => (Nat.mem_primeFactors.mp m).1
  obtain ⟨costLe,_,remLe,exLe⟩ := a.remainders r (by omega) hm
  specialize e0 n A M s T b z D u r a
  specialize e1 n A M s T b z D u r a
  specialize e2 n A M s T b z D u r a
  push_cast at e0 e1 e2
  have l := Nat.cast_le (α := ℝ) |>.mpr (hH.trans cr)
  push_cast at l
  have sr' := Nat.cast_le (α := ℝ) |>.mpr sr
  have nn : 0 ≤ errorSize n M T := by unfold errorSize; positivity
  let k := n.sqrt / 100
  have loc : Local T.primeFactors z M k := by
    intro p m j h
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 100)).mpr
    have a1 := bound _ z M s p j pr a.prices.unit m h
    have a2 : ((M/p^j:ℕ):ℝ)*100 ≤ n.sqrt := by linarith
    exact_mod_cast a2
  have small : k < M.sqrt := by unfold k;omega
  have cheap : 1000 * cost T.primeFactors z M s ≤ (M.sqrt:ℝ) := by linarith
  have cap : SmallMass T.primeFactors z M := fun d dp f =>
    small_mass_bound _ z M s k d pr (fun p m => (a.prices.unit p m).1) loc dp f small cheap
  have bsum := bright_sum _ z M (by omega) pr a.prices.unit cap
  have sp : 0 < (M.sqrt:ℝ) := by exact_mod_cast (by omega : 0 < M.sqrt)
  obtain ⟨w,hw,ab⟩ := lists _ z M s (by omega) pr a.prices.unit cap (by
    apply le_of_mul_le_mul_left _ sp
    have v := mul_le_mul_of_nonneg_left (bsum.trans (show _ ≤ 22 * errorSize n M T by linarith))
      (Nat.cast_nonneg (α := ℝ) L)
    linarith)
  have ls := build_lists ab
  rw [max_eq_left hw] at ls
  refine ⟨k,L,sites w M s,by unfold k;omega,fun p m j _ h => loc p m j (by linarith),ls,
    al n A M s T b z D u k r a loc small cheap,?_⟩
  have er : allowance n M T D u - shortfall A T.primeFactors z b ≤ errorSize n M T := by
    unfold allowance errorSize
    linarith [a.residual_bound r (by omega) hm]
  exact (mul_le_mul_of_nonneg_left er (by positivity)).trans e2

theorem squareRootLaw_of_sieves (short : ShortIntervals) (rough : RoughQuotients) :
    SquareRootLaw := squareRootLaw_of_balance (residual_of_sieves short rough)

end
end Erdos708.IntegralBound.Root
