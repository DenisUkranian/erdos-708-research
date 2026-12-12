import StrictResult
import PairSaving

/-! A square-root saving under a bound on the total number of prime
factors, counted with multiplicity. Prime source rows can be restored
after covering all composites, with a cost of one per prime. -/
namespace Erdos708.IntegralBound
open Finset

theorem pair_of_composite {a : ℕ} (ha : 2 ≤ a) (hc : ¬ a.Prime) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p*q ∣ a := by
  obtain ⟨b,⟨d,rfl⟩,hb,hbd⟩ := (Nat.not_prime_iff_exists_dvd_lt ha).mp hc
  have hd : d ≠ 1 := by intro h; simp [h] at hbd
  exact ⟨b.minFac,d.minFac,Nat.minFac_prime (by omega),Nat.minFac_prime hd,
    Nat.mul_dvd_mul (Nat.minFac_dvd b) (Nat.minFac_dvd d)⟩

/-- Removing all prime sources saves one site per removed row against a
budget of two per row. -/
theorem prime_row_saving (A : Finset ℕ) (M s : ℕ)
    (ha : ∀ a ∈ A, 2 ≤ a ∧ a ≤ M) :
    ∃ B ⊆ Ioc s (s+M), B.card + (A.filter Nat.Prime).card ≤ 2*A.card ∧
      (∏ a ∈ A, a) ∣ ∏ b ∈ B, b := by
  let T := A.filter (fun a => ¬ a.Prime)
  have sub : T ⊆ A := filter_subset _ _
  have size : (A.filter Nat.Prime).card + T.card = A.card :=
    card_filter_add_card_filter_not _
  have core : ∃ C ⊆ Ioc s (s+M), C.card ≤ 2*T.card ∧
      (∏ a ∈ T, a) ∣ ∏ b ∈ C, b := by
    by_cases empty : T = ∅
    · exact ⟨∅, empty_subset _, by simp, by simp [empty]⟩
    obtain ⟨C,CI,cs,d⟩ := strict_cover T M s (card_pos.mpr (nonempty_iff_ne_empty.mpr empty))
      (fun a h => ha a (sub h))
    exact ⟨C,CI,cs.le,d⟩
  obtain ⟨C,CI,cs,d⟩ := core
  have nz : ∀ b ∈ Ioc s (s+M), b ≠ 0 := fun b h =>
    (Nat.zero_le s |>.trans_lt (mem_Ioc.mp h).1).ne'
  have src : ∀ a ∈ A, a ≠ 0 := fun a h => by have := (ha a h).1; omega
  obtain ⟨B,BI,d',bs⟩ := pay_remaining _ _ _ _ nz CI (full_supply_finset A M s ha)
    (prod_dvd_prod_of_subset T A (fun a => a) sub) d
  rw [product_omega _ _ (fun a h => src a (sub h)), product_omega _ _ src,
    ← sum_filter_add_sum_filter_not A Nat.Prime] at bs
  have ones : (∑ a ∈ A.filter Nat.Prime, a.primeFactorsList.length) =
      (A.filter Nat.Prime).card := by
    calc
      _ = ∑ _ ∈ A.filter Nat.Prime, 1 := sum_congr rfl (fun a h =>
        ArithmeticFunction.cardFactors_apply_prime (mem_filter.mp h).2)
      _ = _ := by simp
  rw [ones] at bs
  exact ⟨B,BI,by unfold T at *; omega,d'⟩

/-- A flexible saving. With at least t prime rows we use their full
saving. Otherwise at least (2h)² rows have prime pairs. -/
theorem omega_saving (A : Finset ℕ) (M s h t : ℕ)
    (ha : ∀ a ∈ A, 2 ≤ a ∧ a ≤ M) (fit : (2*h)^2 + t ≤ A.card + 1)
    (budget : (∑ a ∈ A, a.primeFactorsList.length) + t ≤ 2*A.card + h) :
    ∃ B ⊆ Ioc s (s+M), B.card + t ≤ 2*A.card ∧
      (∏ a ∈ A, a) ∣ ∏ b ∈ B, b := by
  by_cases many : t ≤ (A.filter Nat.Prime).card
  · obtain ⟨B,bi,bs,d⟩ := prime_row_saving A M s ha
    exact ⟨B,bi,by omega,d⟩
  let T := A.filter (fun a => ¬ a.Prime)
  have size : (A.filter Nat.Prime).card + T.card = A.card :=
    card_filter_add_card_filter_not _
  have src : A ⊆ Ioc 0 M := by
    intro a h
    have := ha a h
    exact mem_Ioc.mpr ⟨by omega,this.2⟩
  have hp : ∀ a ∈ T, ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p*q ∣ a :=
    fun a h => pair_of_composite (ha a (mem_filter.mp h).1).1 (mem_filter.mp h).2
  obtain ⟨B,bi,bs,d⟩ := pair_saving_dvd A T M s h src (filter_subset _ _) hp (by omega)
  exact ⟨B,bi,by omega,d⟩

/-- The least natural t for which n ≤ 64t², for positive n. -/
def sqrtSaving (n : ℕ) : ℕ := (Nat.sqrt (n-1) + 8) / 8

theorem sqrtSaving_spec (n : ℕ) (hn : 0 < n) (t : ℕ) :
    sqrtSaving n ≤ t ↔ n ≤ 64*t^2 := by
  rw [show 64*t^2 = (8*t)^2 by ring]
  have ht : n ≤ (8*t)^2 ↔ n-1 < (8*t)^2 := by omega
  rw [ht,← Nat.sqrt_lt']
  unfold sqrtSaving
  omega

/-- All positive lengths. The admissible total multiplicity exceeds
twice the number of source rows by the requested saving itself. -/
theorem omega_square_root (A : Finset ℕ) (M s : ℕ) (hn : 0 < A.card)
    (ha : ∀ a ∈ A, 2 ≤ a ∧ a ≤ M)
    (budget : (∑ a ∈ A, a.primeFactorsList.length) ≤ 2*A.card + sqrtSaving A.card) :
    ∃ B ⊆ Ioc s (s+M), B.card + sqrtSaving A.card ≤ 2*A.card ∧
      (∏ a ∈ A, a) ∣ ∏ b ∈ B, b := by
  let t := sqrtSaving A.card
  by_cases small : t ≤ 1
  · obtain ⟨B,bi,bs,d⟩ := strict_cover A M s hn ha
    exact ⟨B,bi,by change B.card + t ≤ _; omega,d⟩
  have hi : ¬ sqrtSaving A.card ≤ t-1 := by change ¬ t ≤ t-1; omega
  have lower := lt_of_not_ge (mt (sqrtSaving_spec A.card hn (t-1)).mpr hi)
  have fit : (2*(2*t))^2 + t ≤ A.card + 1 := by
    have h : 2 ≤ t := by omega
    obtain ⟨x,hx⟩ := Nat.exists_eq_add_of_le h
    rw [hx,show 2+x-1 = x+1 by omega] at lower
    rw [hx]
    nlinarith
  exact omega_saving A M s (2*t) t ha fit (by unfold t; omega)

#print axioms omega_square_root
end Erdos708.IntegralBound
