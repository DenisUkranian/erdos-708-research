import SPSelect

/-! A selected set earns precisely the prime valuation credit of its product
intersected with the source product. The remaining factors are paid one
at a time, without spending that credit twice. -/
namespace Erdos708.IntegralBound.SPGraph
open Finset

private theorem min_credit (P : Finset ℕ) {D E : ℕ} (hd : D ≠ 0) (he : E ≠ 0) :
    (∑ p ∈ P, min (D.factorization p) (E.factorization p)) ≤
      (D.gcd E).primeFactorsList.length := by
  let val := (D.gcd E).factorization
  have eq (p : ℕ) : min (D.factorization p) (E.factorization p) = val p := by
    unfold val
    rw [Nat.factorization_gcd hd he]
    rfl
  rw [sum_congr rfl (fun p _ => eq p), ← ArithmeticFunction.cardFactors_apply,
    ArithmeticFunction.cardFactors_eq_sum_factorization]
  change ∑ p ∈ P, val p ≤ ∑ p ∈ val.support, val p
  calc
    _ ≤ ∑ p ∈ P ∪ val.support, val p := sum_le_sum_of_subset subset_union_left
    _ = _ := (sum_subset subset_union_right (fun p _ h => Finsupp.notMem_support_iff.mp h)).symm

theorem saving (G : SPGraph) : tau G.A G.M G.s + G.S + G.T.card ≤ 2*G.A.card := by
  obtain ⟨B,bi,credit⟩ := select G
  have src : SemiprimeSource G.A := fun a h =>
    ⟨G.p a,G.q a,G.P a h,G.Q a h,G.row a h⟩
  have nz : ∀ b ∈ Ioc G.s (G.s+G.M), b ≠ 0 := fun b h =>
    (Nat.zero_le G.s |>.trans_lt (mem_Ioc.mp h).1).ne'
  have pos : ∀ a ∈ G.A, a ≠ 0 := fun a h => by have := (G.bound a h).1; omega
  let D := ∏ a ∈ G.A, a
  let E := ∏ b ∈ B, b
  have hd : D ≠ 0 := prod_ne_zero_iff.mpr pos
  have he : E ≠ 0 := prod_ne_zero_iff.mpr (fun b h => nz b (bi h))
  have gain : G.S + G.T.card + B.card ≤ (D.gcd E).primeFactorsList.length :=
    credit.trans (min_credit G.primes hd he)
  obtain ⟨C,ci,pay,cost⟩ := pay_remaining D (D.gcd E) _ B nz bi
    (full_supply_finset G.A G.M G.s G.bound) (Nat.gcd_dvd_left D E) (Nat.gcd_dvd_right D E)
  have size : tau G.A G.M G.s ≤ C.card :=
    Nat.sInf_le (s := coverSizes G.A G.M G.s) ⟨C,ci,rfl,pay⟩
  have total : D.primeFactorsList.length = 2*G.A.card :=
    (product_omega G.A (fun a => a) pos).trans (totalOmega_semiprime G.A src)
  omega

#print axioms saving
end Erdos708.IntegralBound.SPGraph
