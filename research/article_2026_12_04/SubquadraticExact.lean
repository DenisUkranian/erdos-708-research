import PairCoverPipeline
import Mathlib.Algebra.Order.Chebyshev

namespace Erdos708.SubquadraticExact

open Finset

/-- The arithmetic margin for the composite first-factor match:
a row violating the row-sum test would have normalized parameters
in this region, where the sharper row estimate is at most 9/10. -/
theorem composite_row_margin {z a density : ℝ}
    (z₀ : 0 ≤ z) (a₀ : 0 ≤ a) (pressure : (73/100:ℝ)*z ≤ 1-a)
    (wide : (199/200:ℝ) ≤ density) :
    z*(1+(19/25)*a) ≤ (9/10)*(2*(22/25)^2*density) := by
  have zcap : z ≤ 100/73 := by linarith
  have diff : 0 ≤ (100/73-z)*(1-(1387/2500)*z) := by
    apply mul_nonneg <;> linarith
  have prod := mul_le_mul_of_nonneg_left
    (show 1+(19/25)*a ≤ 44/25-(1387/2500)*z by linarith) z₀
  have room := mul_le_mul_of_nonneg_left wide
    (show (0:ℝ) ≤ (9/10)*(2*(22/25)^2) by positivity)
  nlinarith only [prod,diff,room]

/-- No upper remaining factor divides a composite first factor. -/
theorem upper_factor_avoided {x d c M : ℕ}
    (upper : M < 2*x^2) (proper : x < d)
    (fits : d*c ≤ M) (cofactor : x ∣ d → x ≤ c) : ¬ x ∣ d := by
  intro dvd
  have hx : 0 < x := by
    by_contra! h
    have : x = 0 := by omega
    simp [this] at upper
  have long : 2*x ≤ d := by
    by_contra! h
    rw [Nat.eq_of_dvd_of_lt_two_mul (hx.trans proper).ne' dvd h] at proper
    exact (lt_irrefl _ proper)
  have huge := Nat.mul_le_mul long (cofactor dvd)
  rw [show (2*x)*x = 2*x^2 by ring] at huge
  exact (not_le_of_gt upper) (huge.trans fits)

/-- The exponential-moment exponent for a prescribed off-diagonal load. -/
theorem off_diagonal_exponent {u r n : ℝ}
    (u₀ : 0 ≤ u) (n₀ : 0 < n) (few : r ≤ (19/1250:ℝ)*n) :
    (14/5:ℝ)*(r/n)*u/7 - (1/20)*u/8 ≤ -(17/100000)*u := by
  have ratio : r/n ≤ 19/1250 := (div_le_iff₀ n₀).2 few
  have scaled := mul_le_mul_of_nonneg_right ratio u₀
  linarith only [scaled]

/-- Reserving an exterior position pays a missing slot in a singleton list,
including when the complete row uses a position in that list. -/
theorem singleton_with_exterior {n k m r ell cofactor demand supply outside used : ℕ}
    (split : r+m+ell = n) (quota : n+cofactor ≤ supply+k)
    (req : demand ≤ m+cofactor+1) (usedCap : used+outside ≤ r+1)
    (room : ell+outside ≥ k+2) : demand+used ≤ supply := by
  omega

private theorem sum_constant_on {Site : Type*} (U : Finset Site)
    (p : Site → Prop) [DecidablePred p] (c : ℝ) :
    (∑ x ∈ U, if p x then c else 0) = ((U.filter p).card:ℝ)*c := by
  rw [←sum_filter]
  simp

/-- A bound on each normalized overlap row implies Hall's condition for
individual requests, with repeated candidate lists allowed. -/
theorem matching_of_overlap_rows {Request Site : Type*}
    [Fintype Request] [DecidableEq Site] (C : Request → Finset Site)
    (nonempty : ∀ i, (C i).Nonempty)
    (row : ∀ i, (∑ j : Request, ((C i ∩ C j).card:ℝ) /
      ((C i).card*(C j).card)) ≤ 1) :
    ∃ f : Request → Site, Function.Injective f ∧ ∀ i, f i ∈ C i := by
  classical
  apply (all_card_le_biUnion_card_iff_existsInjective' C).mp
  intro S
  let U := S.biUnion C
  let N (i : Request) : ℝ := (C i).card
  let weight (i : Request) (x : Site) : ℝ := if x ∈ C i then (N i)⁻¹ else 0
  have Npos (i : Request) : 0 < N i := by
    dsimp [N]
    exact_mod_cast card_pos.mpr (nonempty i)
  have sub {i : Request} (hi : i ∈ S) : C i ⊆ U :=
    fun x hx => mem_biUnion.mpr ⟨i,hi,hx⟩
  let f (x : Site) := ∑ i ∈ S, weight i x
  have first : ∑ x ∈ U, f x = S.card := by
    unfold f
    rw [sum_comm]
    have item (i : Request) (hi : i ∈ S) : ∑ x ∈ U, weight i x = 1 := by
      have eq : U.filter (· ∈ C i) = C i := by
        ext x
        rw [mem_filter]
        exact and_iff_right_of_imp (fun hx => sub hi hx)
      rw [show (∑ x ∈ U, weight i x) = _ from sum_constant_on U (· ∈ C i) (N i)⁻¹, eq]
      exact mul_inv_cancel₀ (Npos i).ne'
    rw [sum_congr rfl item]
    simp
  have item (i j : Request) (hi : i ∈ S) (hj : j ∈ S) :
      ∑ x ∈ U, weight i x * weight j x = ((C i ∩ C j).card:ℝ) / (N i*N j) := by
    have terms (x : Site) : weight i x * weight j x =
        if x ∈ C i ∩ C j then (N i)⁻¹*(N j)⁻¹ else 0 := by
      by_cases h1 : x ∈ C i <;> by_cases h2 : x ∈ C j <;> simp [weight,h1,h2]
    have eq : U.filter (· ∈ C i ∩ C j) = C i ∩ C j := by
      ext x
      rw [mem_filter]
      exact and_iff_right_of_imp (fun hx => sub hi (mem_inter.mp hx).1)
    simp_rw [terms]
    rw [sum_constant_on,eq]
    field_simp [(Npos i).ne',(Npos j).ne']
  have second : ∑ x ∈ U, (f x)^2 ≤ S.card := by
    simp only [f,pow_two,sum_mul,mul_sum]
    rw [sum_comm]
    calc
      _ = ∑ i ∈ S, ∑ j ∈ S, ((C i ∩ C j).card:ℝ) / (N i*N j) := by
        apply sum_congr rfl
        intro i hi
        rw [sum_comm]
        exact sum_congr rfl (fun j hj => by simpa only [mul_comm (weight j _) (weight i _)] using item i j hi hj)
      _ ≤ ∑ i ∈ S, (1:ℝ) := by
        apply sum_le_sum
        intro i _
        exact (sum_le_sum_of_subset_of_nonneg (subset_univ S)
          (fun j _ _ => by positivity)).trans (row i)
      _ = S.card := by simp
  by_cases empty : S = ∅
  · simp [empty]
  have pos : (0:ℝ) < S.card := by
    exact_mod_cast card_pos.mpr (nonempty_iff_ne_empty.mpr empty)
  have cs := (sq_sum_le_card_mul_sum_sq (s:=U) (f:=f)).trans
    (mul_le_mul_of_nonneg_left second (by positivity : (0:ℝ) ≤ U.card))
  rw [first,pow_two] at cs
  change S.card ≤ U.card
  exact_mod_cast (le_of_mul_le_mul_right cs pos)

#print axioms composite_row_margin
#print axioms upper_factor_avoided
#print axioms off_diagonal_exponent
#print axioms singleton_with_exterior
#print axioms matching_of_overlap_rows

end Erdos708.SubquadraticExact
