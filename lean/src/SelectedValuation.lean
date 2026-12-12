import ForcedReplacement

/-!
Exactness of the selected p-valuation in a minimal failing divisor.

If the selected cover is divisible by D/p but not by D, the deficit is
*exactly one p-factor*. This lemma eliminates a hypothesis that was
previously left open in the small-prime multiplicity bridge.

No coprimality is imposed on the allocated factors, and p may divide
several of them.
-/
namespace Erdos708.SelectedValuation
open Finset

private theorem allocated_product_divides_selected
    (B : Finset ℕ) (f : ℕ → ℕ)
    (h : ∀ b ∈ B, f b ∣ b) :
    (∏ b ∈ B, f b) ∣ (∏ b ∈ B, b) := by
  classical
  induction B using Finset.induction_on with
  | empty => simp
  | @insert b B hb ih =>
      have hhead := h b (by simp)
      have htail : ∀ y ∈ B, f y ∣ y := by
        intro y hy
        exact h y (by simp [hy])
      rw [Finset.prod_insert hb, Finset.prod_insert hb]
      exact Nat.mul_dvd_mul hhead (ih htail)

/-- From D = p * product(allocated) and the failure of D to divide
the selected product, obtain the exact missing exponent at p. -/
theorem exact_prime_deficit
    (B : Finset ℕ) (p D : ℕ) (hp : p.Prime)
    (f : ℕ → ℕ)
    (hBpos : ∀ b ∈ B, 0 < b)
    (hfpos : ∀ b ∈ B, 0 < f b)
    (hf : ∀ b ∈ B, f b ∣ b)
    (hfact : D = p * ∏ b ∈ B, f b)
    (hbad : ¬ D ∣ ∏ b ∈ B, b) :
    (∑ b ∈ B, b.factorization p) = D.factorization p - 1 := by
  classical
  let T := ∏ b ∈ B, f b
  let P := ∏ b ∈ B, b
  have hTpos : 0 < T := by
    dsimp [T]
    exact Finset.prod_pos hfpos
  have hPpos : 0 < P := by
    dsimp [P]
    exact Finset.prod_pos hBpos
  have hTP : T ∣ P := allocated_product_divides_selected B f hf
  obtain ⟨u, hu⟩ := hTP
  have hu0 : u ≠ 0 := by
    intro hz
    have hzero : P = 0 := by simpa [hz] using hu
    exact (Nat.ne_of_gt hPpos) hzero
  have hno : ¬ p ∣ u := by
    intro hpd
    obtain ⟨v, hv⟩ := hpd
    apply hbad
    have hDprime : D = p*T := hfact
    refine ⟨v, ?_⟩
    change P = D * v
    calc
      P = T * u := hu
      _ = T * (p * v) := by rw [hv]
      _ = (p * T) * v := by ring
      _ = D * v := by rw [hDprime]
  have hDfactor : D.factorization p = 1 + T.factorization p := by
    have hDprime : D = p*T := hfact
    rw [hDprime, Nat.factorization_mul hp.ne_zero (Nat.ne_of_gt hTpos)]
    simp [hp.factorization_self]
  have hPfactor : P.factorization p = T.factorization p + u.factorization p := by
    simp [hu, Nat.factorization_mul (Nat.ne_of_gt hTpos) hu0]
  have huFactor : u.factorization p = 0 :=
    Nat.factorization_eq_zero_of_not_dvd hno
  have hSum : (∑ b ∈ B, b.factorization p) = P.factorization p := by
    dsimp [P]
    symm
    exact Nat.factorization_prod_apply (fun b hb => (Nat.ne_of_gt (hBpos b hb)))
  calc
    (∑ b ∈ B, b.factorization p) = P.factorization p := hSum
    _ = T.factorization p := by rw [hPfactor, huFactor]; omega
    _ = D.factorization p - 1 := by omega

#print axioms exact_prime_deficit
end Erdos708.SelectedValuation
