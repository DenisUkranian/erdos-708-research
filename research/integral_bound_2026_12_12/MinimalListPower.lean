import MinimalPrimePowerBound
import WideRangeBridge

/-! Transfer the integer multiplicity estimate to the List formulation
used in NarrowBuild. The cardinality bound is exact in both directions. -/
namespace Erdos708.IntegralBound
open Finset Erdos708.MinimalPrimeLemma Erdos708.MinimalPrimePowerBound

theorem list_product_eq (xs : List ℕ) (nd : xs.Nodup) :
    (∏ x ∈ xs.toFinset, x) = product xs := by
  rw [List.prod_toFinset (fun x : ℕ => x) nd]
  suffices eq : xs.prod = product xs by simpa using eq
  clear nd
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.prod_cons, product, ih]

/-- The < 2n bound for an ordered distinct sublist is equivalent to
the Finset budget ≤ 2(n−1)+1 whenever n is positive. -/
theorem list_finset_cover_iff (n M start T : ℕ) (hn : 0 < n) :
    Covered n T (List.range' (start+1) M) ↔
      CoveredBy (2*(n-1)+1) T (Ioc start (start+M)) := by
  let I := List.range' (start+1) M
  have site (x : ℕ) : x ∈ I ↔ x ∈ Ioc start (start+M) := by
    rw [show I = _ from rfl, List.mem_range'_1, Finset.mem_Ioc]
    omega
  constructor
  · rintro ⟨B,sub,nd,size,dvd⟩
    refine ⟨B.toFinset, ?_, ?_, ?_⟩
    · intro x hx
      exact (site x).mp (sub.subset (List.mem_toFinset.mp hx))
    · rw [List.toFinset_card_of_nodup nd]
      omega
    · rwa [list_product_eq B nd]
  · rintro ⟨C,sub,size,dvd⟩
    let B := I.filter (fun x => decide (x ∈ C))
    have hB : B.Sublist I := List.filter_sublist
    have nd := hB.nodup (List.nodup_range' 1)
    have eq : B.toFinset = C := by
      ext x
      simp only [B, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
      exact ⟨And.right, fun hx => ⟨(site x).mpr (sub hx), hx⟩⟩
    refine ⟨B,hB,nd,?_,?_⟩
    · rw [← List.toFinset_card_of_nodup nd, eq]
      omega
    · rwa [← list_product_eq B nd, eq]

/-- The prime power estimate from an actual minimal failure, with
E = v_p(T) and k = |A|−1. No choice of cover or allocation is assumed. -/
theorem list_prime_power (A : List Nat) (M start T p : Nat) (nd : A.Nodup)
    (hn : 11 ≤ A.length) (bound : ∀ a ∈ A, 2 ≤ a ∧ a ≤ M)
    (hd : T ∣ product A)
    (mini : ∀ u : Nat, u < T → u ∣ T → Covered A.length u (List.range' (start+1) M))
    (bad : ¬ Covered A.length T (List.range' (start+1) M))
    (hp : p.Prime) (ht : p ∣ T) :
    M^(A.length-1) < (p*p)^(A.length-1) * (T.factorization p)^(2*(A.length-1)+1) := by
  have move := fun u => list_finset_cover_iff A.length M start u (by omega)
  refine prime_exponent_power_bound_of_minimal_failure A.toFinset M start T p
    (A.length-1) hp (fun a ha => bound a (List.mem_toFinset.mp ha)) ?_ ?_ ht
    (fun cover => bad ((move T).mpr cover)) (fun u hu du => (move u).mp (mini u hu du))
  · rw [List.toFinset_card_of_nodup nd]
    omega
  · rwa [list_product_eq A nd]

#print axioms list_finset_cover_iff
#print axioms list_prime_power
end Erdos708.IntegralBound
