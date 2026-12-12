import IntervalLevelCover

/-!
Uniform shifted-interval supply and the "forced multiples" count.
This is the source of the prime-exponent lower bound used in the
minimal-failing-divisor argument; the remaining replacement argument
has to be formalized separately.

All inequalities are integer inequalities, not approximations by logarithms.
-/
namespace Erdos708.ForcedMultiples

open Finset Erdos708.IntervalLevelCover

theorem forced_divisor_count
    (s M q : Nat) (hq : 0 < q)
    (B : Finset Nat)
    (forced : ∀ x ∈ Ioc s (s + M), q ∣ x → x ∈ B) :
    M / q ≤ B.card := by
  have hsub :
      ((Ioc s (s + M)).filter (fun x => q ∣ x)) ⊆ B := by
    intro x hx
    obtain ⟨hxI, hxd⟩ := mem_filter.mp hx
    exact forced x hxI hxd
  have hcard := card_le_card hsub
  rw [countMultiples s M q hq] at hcard
  have hfloor : s / q + M / q ≤ (s + M) / q := Nat.div_add_div_le_add_div
  omega

theorem forced_prime_count
    (p d s M : Nat) (hp : p.Prime) (hd : 0 < d)
    (B : Finset Nat)
    (forced : ∀ x ∈ Ioc s (s + M), p*d ∣ x → x ∈ B) :
    M / (p*d) ≤ (B.filter (fun x => p ∣ x)).card := by
  have hq : 0 < p*d := Nat.mul_pos hp.pos hd
  apply forced_divisor_count s M (p*d) hq (B.filter (fun x => p ∣ x))
  intro x hx hdvd
  apply mem_filter.mpr
  exact ⟨forced x hx hdvd, (dvd_mul_right p d).trans hdvd⟩

theorem prime_divisor_count_le_valuation
    (p s M : Nat) (hp : p.Prime)
    (B : Finset Nat) (hBI : B ⊆ Ioc s (s + M)) :
    (B.filter (fun x => p ∣ x)).card ≤
      ∑ x ∈ B, x.factorization p := by
  have point : ∀ x ∈ B,
      (if p ∣ x then 1 else 0) ≤ x.factorization p := by
    intro x hx
    by_cases hd : p ∣ x
    · have hpos : x ≠ 0 :=
        (Nat.zero_le s |>.trans_lt (mem_Ioc.mp (hBI hx)).1).ne'
      have hv : 1 ≤ x.factorization p :=
        (hp.pow_dvd_iff_le_factorization hpos).mp (by simpa using hd)
      simpa [hd] using hv
    · simp [hd]
  have id : (B.filter (fun x => p ∣ x)).card =
      ∑ x ∈ B, if p ∣ x then 1 else 0 := by
    simp
  rw [id]
  exact Finset.sum_le_sum point

theorem forced_prime_valuation_bound
    (p d s M : Nat) (hp : p.Prime) (hd : 0 < d)
    (B : Finset Nat) (hBI : B ⊆ Ioc s (s + M))
    (forced : ∀ x ∈ Ioc s (s + M), p*d ∣ x → x ∈ B) :
    M / (p*d) ≤ ∑ x ∈ B, x.factorization p := by
  exact (forced_prime_count p d s M hp hd B forced).trans
    (prime_divisor_count_le_valuation p s M hp B hBI)


/-- A direct integer form of the forced-multiplicity estimate.
If the selected sites have exactly E-1 p-factors and all p*d multiples
are forced to be selected, then floor(M/(p*d)) is strictly below E. -/
theorem forced_exponent_lower
    (E p d s M : Nat) (hp : p.Prime) (hd : 0 < d) (hE : 0 < E)
    (B : Finset Nat) (hBI : B ⊆ Ioc s (s + M))
    (forced : ∀ x ∈ Ioc s (s + M), p*d ∣ x → x ∈ B)
    (exact : (∑ x ∈ B, x.factorization p) = E - 1) :
    M / (p*d) < E := by
  have h := forced_prime_valuation_bound p d s M hp hd B hBI forced
  omega

#print axioms forced_exponent_lower

#print axioms forced_divisor_count
#print axioms forced_prime_count
#print axioms prime_divisor_count_le_valuation
#print axioms forced_prime_valuation_bound

end Erdos708.ForcedMultiples
