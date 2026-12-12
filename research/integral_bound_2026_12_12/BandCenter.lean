import Mathlib.Tactic

/-! Centers for the two prime bands. Work modulo the cube of each prime.
On the upper band the residue lies strictly inside the gap between
consecutive multiples of the square, even after moving by M/2. -/
namespace Erdos708.IntegralBound
open Finset

private theorem band_crt (S : Finset ℕ) (a : ℕ → ℕ) (pr : ∀ p ∈ S, p.Prime) :
    ∃ z : ℕ, ∀ p ∈ S, z ≡ a p [MOD p^3] := by
  induction S using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert p S h ih =>
    have pp := pr p (mem_insert_self _ _)
    have ps := fun q hq => pr q (mem_insert_of_mem hq)
    obtain ⟨b,hb⟩ := ih ps
    have cop : Nat.Coprime (p^3) (∏ q ∈ S, q^3) := by
      apply Nat.coprime_prod_right_iff.mpr
      intro q hq
      apply Nat.Coprime.pow
      apply pp.coprime_iff_not_dvd.mpr
      intro dv
      exact h (((Nat.prime_dvd_prime_iff_eq pp (ps q hq)).mp dv).symm ▸ hq)
    obtain ⟨z,hp,hz⟩ := Nat.chineseRemainder cop (a p) b
    refine ⟨z,?_⟩
    intro q hq
    rcases mem_insert.mp hq with rfl | hq
    · exact hp
    · exact (hz.of_dvd (dvd_prod_of_mem (fun p => p^3) hq)).trans (hb q hq)

private theorem band_gap (M p N x : ℕ) (sq : M+p < p^2)
    (res : N ≡ p*(p/2) [MOD p^2]) (hi : x ≤ N + M/2) (lo : N ≤ x + M/2) :
    ¬ p^2 ∣ x := by
  have lower : M/2 < p*(p/2) := by
    have h := Nat.mul_le_mul_left p (show p ≤ 2*(p/2)+1 by omega)
    nlinarith only [h, sq, show 2*(M/2) ≤ M by omega]
  have upper : p*(p/2)+M/2 < p^2 := by
    have h := Nat.mul_le_mul_left p (show 2*(p/2) ≤ p by omega)
    nlinarith only [h, sq, show 2*(M/2) ≤ M by omega, Nat.zero_le p]
  have rem : N % (p^2) = p*(p/2) := Eq.trans res (Nat.mod_eq_of_lt (by omega))
  have val := Nat.div_add_mod N (p^2)
  rw [rem] at val
  rintro ⟨b,rfl⟩
  by_cases h : b ≤ N/(p^2)
  · have := Nat.mul_le_mul_left (p^2) h
    omega
  · have hh := Nat.mul_le_mul_left (p^2) (show N/(p^2)+1 ≤ b by omega)
    rw [Nat.mul_add, Nat.mul_one] at hh
    omega

/-- Strict separation M+p < p² excludes the endpoint at distance p(p−1)/2
when the right-band prime is odd. -/
theorem band_center (L R : Finset ℕ) (M : ℕ) (dis : Disjoint L R)
    (pr : ∀ p ∈ L ∪ R, p.Prime) (sq : ∀ p ∈ R, M+p < p^2) :
    ∃ N : ℕ, M < N ∧ (∀ p ∈ L ∪ R, p ∣ N) ∧
      (∀ p ∈ L, N.factorization p = 2) ∧ (∀ p ∈ R, N.factorization p = 1) ∧
      ∀ p ∈ R, ∀ x : ℕ, x ≤ N + M/2 → N ≤ x + M/2 → ¬p^2 ∣ x := by
  let S := L ∪ R
  let a := fun p : ℕ => if p ∈ L then p^2 else p*(p/2)
  obtain ⟨z,hz⟩ := band_crt S a pr
  let K := ∏ p ∈ S, p^3
  have pos : 0 < K := Finset.prod_pos fun p hp => pow_pos (pr p hp).pos _
  let N := z + K * (M+1)
  have big : M < N := by
    have := Nat.le_mul_of_pos_left (M+1) pos
    unfold N
    omega
  have nn : N ≠ 0 := by omega
  have res (p : ℕ) (hp : p ∈ S) : N ≡ a p [MOD p^3] := by
    have dvd : p^3 ∣ K := dvd_prod_of_mem (fun p => p^3) hp
    have h := Nat.modEq_zero_iff_dvd.mpr (dvd.trans (Nat.dvd_mul_right K (M+1)))
    simpa only [Nat.add_zero] using (hz p hp).add h
  have all (p : ℕ) (hp : p ∈ S) : p ∣ N := by
    apply ((res p hp).dvd_iff (dvd_pow_self p (by decide : (3:ℕ) ≠ 0))).mpr
    unfold a
    split
    · exact dvd_pow_self p (by decide)
    · exact Nat.dvd_mul_right p _
  have gap (p : ℕ) (hp : p ∈ R) (x : ℕ) (hi : x ≤ N + M/2) (lo : N ≤ x + M/2) :
      ¬ p^2 ∣ x := by
    have hL : p ∉ L := fun h => Finset.disjoint_left.mp dis h hp
    have h := (res p (mem_union_right L hp)).of_dvd (Nat.pow_dvd_pow p (by decide : 2 ≤ 3))
    rw [show a p = p*(p/2) from if_neg hL] at h
    exact band_gap M p N x (sq p hp) h hi lo
  refine ⟨N,big,all,?_,?_,gap⟩
  · intro p hp
    have hs : p ∈ S := mem_union_left R hp
    have pp := pr p hs
    have h := res p hs
    rw [show a p = p^2 from if_pos hp] at h
    have lo : 2 ≤ N.factorization p := (pp.pow_dvd_iff_le_factorization nn).mp
      ((h.dvd_iff (Nat.pow_dvd_pow p (by decide : 2 ≤ 3))).mpr (dvd_refl _))
    have ne : ¬ 3 ≤ N.factorization p := by
      intro h3
      have dvd : p^3 ∣ p^2 := (h.dvd_iff (dvd_refl _)).mp
        ((pp.pow_dvd_iff_le_factorization nn).mpr h3)
      exact Nat.not_dvd_of_pos_of_lt (pow_pos pp.pos 2)
        (pow_lt_pow_right₀ pp.one_lt (by decide)) dvd
    omega
  · intro p hp
    have hs : p ∈ S := mem_union_right L hp
    have pp := pr p hs
    have lo := pp.factorization_pos_of_dvd nn (all p hs)
    have ne : ¬ 2 ≤ N.factorization p := fun h =>
      gap p hp N (by omega) (by omega) ((pp.pow_dvd_iff_le_factorization nn).mpr h)
    omega

#print axioms band_center
end Erdos708.IntegralBound
