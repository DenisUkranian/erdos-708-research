import SquareRootLimit
import OmegaSaving
import WideFinal

/-!
The square-root saving on a union of regimes. The complement is stated
explicitly so that restricted estimates cannot be read as a global bound.
-/
namespace Erdos708.IntegralBound
open Finset Filter

def totalOmega (A : Finset ℕ) := ∑ a ∈ A, a.primeFactorsList.length

def SemiprimeSource (A : Finset ℕ) :=
  ∀ a ∈ A, ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ a = p*q

theorem totalOmega_semiprime (A : Finset ℕ) (ha : SemiprimeSource A) :
    totalOmega A = 2*A.card := by
  have row (a : ℕ) (h : a ∈ A) : a.primeFactorsList.length = 2 := by
    obtain ⟨p,q,hp,hq,rfl⟩ := ha a h
    rw [mul_omega hp.ne_zero hq.ne_zero,
      show p.primeFactorsList.length = 1 from ArithmeticFunction.cardFactors_apply_prime hp,
      show q.primeFactorsList.length = 1 from ArithmeticFunction.cardFactors_apply_prime hq]
  unfold totalOmega
  rw [sum_congr rfl row]
  simp [Nat.mul_comm]

theorem sqrtSaving_le_wide (n : ℕ) (hn : 0 < n) :
    sqrtSaving n ≤ (n.sqrt+3)/4 := by
  have h := Nat.sqrt_le_sqrt (Nat.sub_le n 1)
  have k : 1 ≤ n.sqrt := Nat.le_sqrt.mpr hn
  unfold sqrtSaving
  omega

theorem sqrtSaving_ge_requested (n : ℕ) (hn : 65 ≤ n) :
    requestedSaving n ≤ sqrtSaving n := by
  have hi := Nat.lt_succ_sqrt (n-1)
  have h : n.sqrt ≤ (n-1).sqrt+1 := by
    have t := Nat.sqrt_le n
    simp only [Nat.succ_eq_add_one] at hi
    by_contra! f
    have z := Nat.mul_self_lt_mul_self f
    omega
  have lo : 8 ≤ (n-1).sqrt := Nat.le_sqrt.mpr (by omega)
  unfold requestedSaving sqrtSaving
  omega

/-- Four sufficient conditions. All four allow arbitrary positive shifts. -/
def KnownRange (A : Finset ℕ) (M : ℕ) : Prop :=
  (2*A.card)^5 ≤ M ∨ totalOmega A ≤ 2*A.card + sqrtSaving A.card ∨
  sqrtSaving A.card ≤ (A.filter Nat.Prime).card ∨
  M + sqrtSaving A.card ≤ 2*A.card

theorem sqrt_range (A : Finset ℕ) (M s : ℕ) (hn : 0 < A.card)
    (bound : ∀ a ∈ A, 2 ≤ a ∧ a ≤ M) (h : KnownRange A M) :
    ∃ B ⊆ Ioc s (s+M), B.card + sqrtSaving A.card ≤ 2*A.card ∧
      (∏ a ∈ A, a) ∣ ∏ b ∈ B, b := by
  rcases h with hw|ho|hp|hm
  · obtain ⟨B,sub,card,dvd⟩ := sqrt_wide M s A hn bound hw
    exact ⟨B,sub,by have := sqrtSaving_le_wide A.card hn; omega,dvd⟩
  · exact omega_square_root A M s hn bound ho
  · obtain ⟨B,sub,card,dvd⟩ := prime_row_saving A M s bound
    exact ⟨B,sub,by omega,dvd⟩
  · exact ⟨_,Subset.rfl,by rw [Nat.card_Ioc]; omega,full_supply_finset A M s bound⟩

theorem tau_known (A : Finset ℕ) (M s : ℕ) (hn : 0 < A.card)
    (bound : ∀ a ∈ A, 2 ≤ a ∧ a ≤ M) (h : KnownRange A M) :
    tau A M s + sqrtSaving A.card ≤ 2*A.card := by
  obtain ⟨B,hB,sz,div⟩ := sqrt_range A M s hn bound h
  have := Nat.sInf_le (s := coverSizes A M s) (m := B.card) ⟨B,hB,rfl,div⟩
  unfold tau
  omega

theorem requested_known (A : Finset ℕ) (M s : ℕ) (hn : 65 ≤ A.card)
    (bound : ∀ a ∈ A, 2 ≤ a ∧ a ≤ M) (h : KnownRange A M) :
    tau A M s + requestedSaving A.card ≤ 2*A.card :=
  le_trans (Nat.add_le_add_left (sqrtSaving_ge_requested _ hn) _)
    (tau_known A M s (by omega) bound h)

#print axioms sqrt_range
#print axioms requested_known
end Erdos708.IntegralBound
