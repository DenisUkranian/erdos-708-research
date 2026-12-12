import SPResult

/-!
Transfer of the sharp estimate to sources with a small total excess of prime
factors. Other rows are paid for from the unused valuation supply.
-/
namespace Erdos708.IntegralBound
open Finset Real

def pairsIn (A : Finset ℕ) := A.filter (fun a => a.primeFactorsList.length = 2)

theorem pairsIn_semiprime (A : Finset ℕ) (b : ∀ a ∈ A, 2 ≤ a) :
    SemiprimeSource (pairsIn A) := by
  intro a ha
  have h := b a (mem_filter.mp ha).1
  obtain ⟨p,q,e⟩ := List.length_eq_two.mp (mem_filter.mp ha).2
  have eq := Nat.prod_primeFactorsList (show a ≠ 0 by omega)
  rw [e] at eq
  exact ⟨p,q,Nat.prime_of_mem_primeFactorsList (n := a) (by simp [e]),
    Nat.prime_of_mem_primeFactorsList (n := a) (by simp [e]), by simpa using eq.symm⟩

theorem pairsIn_lower (A : Finset ℕ) (b : ∀ a ∈ A, 2 ≤ a) :
    3*A.card ≤ totalOmega A + 2*(A.filter Nat.Prime).card + (pairsIn A).card := by
  have row (a : ℕ) (ha : a ∈ A) :
      3 ≤ a.primeFactorsList.length + (if a.Prime then 2 else 0) +
        (if a.primeFactorsList.length = 2 then 1 else 0) := by
    have ba := b a ha
    have nz : a.primeFactorsList.length ≠ 0 := by
      intro eq
      have := (Nat.primeFactorsList_eq_nil a).mp (List.length_eq_zero_iff.mp eq)
      omega
    have one : a.primeFactorsList.length = 1 → a.Prime := by
      intro h
      obtain ⟨p,e⟩ := List.length_eq_one_iff.mp h
      have eq := Nat.prod_primeFactorsList (show a ≠ 0 by omega)
      exact Nat.prime_of_mem_primeFactorsList (n := a) (by simp [e] at eq; simp [e,eq])
    by_cases hp : a.Prime
    · rw [if_pos hp]; omega
    have ne : a.primeFactorsList.length ≠ 1 := fun h => hp (one h)
    rw [if_neg hp]
    split <;> omega
  have u := Finset.sum_le_sum row
  rw [sum_add_distrib,sum_add_distrib, ← sum_filter, ← sum_filter] at u
  simpa only [pairsIn,totalOmega,sum_const,smul_eq_mul,Nat.mul_comm,one_mul,mul_one] using u

theorem semiprime_transfer (A : Finset ℕ) (M s : ℕ) (b : ∀ a ∈ A, 2 ≤ a ∧ a ≤ M) :
    (tau A M s:ℝ) + √(6*((pairsIn A).card:ℝ)+225) ≤ (totalOmega A:ℝ) + 15 := by
  let E := pairsIn A
  have sub : E ⊆ A := filter_subset _ _
  have eb : ∀ a ∈ E, 2 ≤ a ∧ a ≤ M := fun a ha => b a (sub ha)
  have pe : SemiprimeSource E := pairsIn_semiprime A (fun a ha => (b a ha).1)
  have est := tau_semiprime_upper E M s pe eb
  obtain ⟨B,subB,eq,prod⟩ := tau_attained E M s eb
  obtain ⟨C,subC,dvd,cs⟩ := pay_remaining (∏ a ∈ A, a) (∏ a ∈ E, a) (Ioc s (s+M)) B
    (fun i hi => Nat.ne_of_gt ((Nat.zero_le s).trans_lt (mem_Ioc.mp hi).1)) subB
    (full_supply_finset A M s b) (Finset.prod_dvd_prod_of_subset _ _ _ sub) prod
  have ct : tau A M s ≤ C.card :=
    Nat.sInf_le (s := coverSizes A M s) (m := C.card) ⟨C,subC,rfl,dvd⟩
  rw [product_omega E _ (fun a ha => by have := eb a ha; omega),
      product_omega A _ (fun a ha => by have := b a ha; omega),eq] at cs
  change C.card + totalOmega E ≤ tau E M s + totalOmega A at cs
  rw [totalOmega_semiprime E pe] at cs
  have cp : (tau A M s:ℝ) + 2*(E.card:ℝ) ≤ (tau E M s:ℝ) + totalOmega A :=
    by exact_mod_cast (show tau A M s + 2*E.card ≤ tau E M s + totalOmega A by omega)
  change (tau A M s:ℝ) + √(6*(E.card:ℝ)+225) ≤ (totalOmega A:ℝ) + 15
  linarith

theorem sqrt_omega_extended (A : Finset ℕ) (M s : ℕ) (hn : 4096 ≤ A.card)
    (b : ∀ a ∈ A, 2 ≤ a ∧ a ≤ M)
    (ho : totalOmega A ≤ 2*A.card + 2*A.card.sqrt) :
    tau A M s + sqrtSaving A.card ≤ 2*A.card := by
  by_cases many : sqrtSaving A.card ≤ (A.filter Nat.Prime).card
  · exact tau_known A M s (by omega) b (Or.inr (Or.inr (Or.inl many)))
  let k := A.card.sqrt
  let t := sqrtSaving A.card
  have lo : 64 ≤ k := Nat.le_sqrt.mpr hn
  have st : 8*t ≤ k+8 := by
    have := Nat.sqrt_le_sqrt (Nat.sub_le A.card 1)
    unfold t sqrtSaving k
    omega
  have ne := pairsIn_lower A (fun a h => (b a h).1)
  have mc : A.card ≤ (pairsIn A).card + 3*k := by
    unfold t k at *
    omega
  have hsq : (2*k+t+15)^2 ≤ 6*(pairsIn A).card+225 := by
    have u := Nat.sqrt_le A.card
    change k*k ≤ A.card at u
    have v := Nat.mul_self_le_mul_self (show 8*(2*k+t+15) ≤ 17*k+128 by omega)
    nlinarith [Nat.mul_le_mul_left k lo]
  have r : 2*(k:ℝ) + t + 15 ≤ √(6*((pairsIn A).card:ℝ)+225) :=
    (Real.le_sqrt (by positivity) (by positivity)).mpr (by exact_mod_cast hsq)
  have c : (totalOmega A:ℝ) ≤ 2*(A.card:ℝ)+2*(k:ℝ) := by exact_mod_cast ho
  have endp : (tau A M s:ℝ) + t ≤ 2*(A.card:ℝ) := by linarith [semiprime_transfer A M s b]
  exact_mod_cast endp

#print axioms semiprime_transfer
#print axioms sqrt_omega_extended
end Erdos708.IntegralBound
