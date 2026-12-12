import BandCenter

/-! Counting the total marked-prime valuation in the interval from BandCenter.
The basic valuation identities and the off-center count adapt LowerIndependent.
The two prime families have different contributions at the center. -/
namespace Erdos708.IntegralBound
open Finset

private def load (P : Finset ℕ) (a : ℕ) : ℕ :=
  ∑ p ∈ P, a.factorization p

private theorem load_mul (P : Finset ℕ) {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    load P (a * b) = load P a + load P b := by
  simp [load, Nat.factorization_mul ha hb, Finset.sum_add_distrib]

private theorem load_prod {α : Type*} (P : Finset ℕ) (S : Finset α) (f : α → ℕ)
    (h : ∀ a ∈ S, f a ≠ 0) :
    load P (∏ a ∈ S, f a) = ∑ a ∈ S, load P (f a) := by
  simp only [load, Nat.factorization_prod h, Finsupp.finsetSum_apply]
  rw [Finset.sum_comm]

private theorem load_prime (P : Finset ℕ) {p : ℕ} (hp : p.Prime) (h : p ∈ P) :
    load P p = 1 := by
  classical
  simp [load, hp.factorization, Finsupp.single_apply, h]


private theorem off_center (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime)
    {N b : ℕ} (hb : b ≠ 0) (hbc : b ≠ N) (hN : ∀ p ∈ P, p ∣ N)
    (hsq : ∀ p ∈ P, p ^ 2 ∣ N ∨ ¬ p ^ 2 ∣ b)
    (radius : ∀ p ∈ P, ∀ q ∈ P, b - N < p*q ∧ N - b < p*q) :
    load P b ≤ 1 := by
  classical
  have no_pair {p q : ℕ} (hpP : p ∈ P) (hqP : q ∈ P) : ¬ p*q ∣ b := by
    intro d
    have dc : p*q ∣ N := by
      by_cases e : p = q
      · subst q
        simpa [pow_two] using (hsq p hpP).resolve_right (not_not.mpr (by simpa [pow_two] using d))
      · exact (Nat.coprime_primes (hp p hpP) (hp q hqP) |>.2 e).mul_dvd_of_dvd_of_dvd
          (hN p hpP) (hN q hqP)
    rcases lt_or_gt_of_ne hbc with h | h
    · have h₁ := Nat.le_of_dvd (Nat.sub_pos_of_lt h) (Nat.dvd_sub dc d)
      exact (not_lt_of_ge h₁) (radius p hpP q hqP).2
    · have h₁ := Nat.le_of_dvd (Nat.sub_pos_of_lt h) (Nat.dvd_sub d dc)
      exact (not_lt_of_ge h₁) (radius p hpP q hqP).1
  have count_bounded {p : ℕ} (hpP : p ∈ P) : b.factorization p ≤ 1 := by
    by_contra! hx
    have h' : p ^ 2 ∣ b := (hp p hpP).pow_dvd_iff_le_factorization hb |>.2 (by omega)
    exact no_pair hpP hpP (by simpa [pow_two] using h')
  unfold load
  by_cases h : ∃ p ∈ P, 0 < b.factorization p
  · obtain ⟨p, hpP, hbp⟩ := h
    rw [Finset.sum_eq_single p]
    · exact count_bounded hpP
    · intro q hqP hqp
      by_contra! hq0
      have dp : p ∣ b := by
        simpa using (hp p hpP).pow_dvd_iff_le_factorization hb |>.2 (show 1 ≤ b.factorization p by omega)
      have dq : q ∣ b := by
        simpa using (hp q hqP).pow_dvd_iff_le_factorization hb |>.2 (show 1 ≤ b.factorization q by omega)
      exact no_pair hpP hqP (((Nat.coprime_primes (hp p hpP) (hp q hqP)).mpr hqp.symm).mul_dvd_of_dvd_of_dvd dp dq)
    · simp [hpP]
  · have hz : ∀ p ∈ P, b.factorization p = 0 := fun p hm =>
      Nat.eq_zero_of_not_pos (fun hf => h ⟨p, hm, hf⟩)
    simp [Finset.sum_congr rfl hz]

/-- The center costs two units per low prime and only one per high prime. -/
theorem lower_from_two_bands (L R A : Finset ℕ) (n : ℕ) (hn : 0 < n)
    (hc : A.card = n) (dis : Disjoint L R) (hp : ∀ p ∈ L ∪ R, p.Prime)
    (source : ∀ a ∈ A, ∃ p ∈ L ∪ R, ∃ q ∈ L ∪ R, a = p*q)
    (diameter : ∀ p ∈ L ∪ R, ∀ q ∈ L ∪ R, A.sup id < 2*(p*q))
    (sq : ∀ p ∈ R, A.sup id + p < p^2) :
    ∃ s : ℕ, 1 ≤ s ∧ (∀ a ∈ A, 2 ≤ a) ∧
      ∀ B : Finset ℕ, B ⊆ Ico s (s+A.sup id) →
        (∏ a ∈ A, a) ∣ (∏ b ∈ B, b) →
        2*n+1 ≤ B.card + (2*L.card + R.card) := by
  classical
  let M := A.sup id
  let P := L ∪ R
  obtain ⟨N,hN,hdiv,hL,hR,havoid⟩ := band_center L R M dis hp sq
  change M < N at hN
  let s := N - M/2
  have hs : 1 ≤ s := by dsimp [s]; omega
  have ha_pos (a : ℕ) (ha : a ∈ A) : 2 ≤ a := by
    obtain ⟨p,hpP,q,hqP,rfl⟩ := source a ha
    exact (hp p hpP).two_le.trans (Nat.le_mul_of_pos_right _ (hp q hqP).pos)
  refine ⟨s, hs, ha_pos, ?_⟩
  intro B hB dvd
  have hb_pos (b : ℕ) (hb : b ∈ B) : 0 < b := by
    have hi := mem_Ico.mp (hB hb)
    omega
  have hr (b : ℕ) (hb : b ∈ B) (hbN : b ≠ N) : load P b ≤ 1 := by
    have hi := mem_Ico.mp (hB hb)
    change s ≤ b ∧ b < s+M at hi
    dsimp [s] at hi
    apply off_center P hp (Nat.ne_of_gt (hb_pos b hb)) hbN hdiv
    · intro p hpP
      rcases mem_union.mp hpP with low|high
      · exact Or.inl (((hp p hpP).pow_dvd_iff_le_factorization (show N ≠ 0 by omega)).mpr
          (hL p low).ge)
      · exact Or.inr (havoid p high b (by omega) (by omega))
    · intro p hpP q hqP
      have hdiam : M < 2*(p*q) := diameter p hpP q hqP
      omega
  have hload (a : ℕ) (ha : a ∈ A) : load P a = 2 := by
    obtain ⟨p,hpP,q,hqP,rfl⟩ := source a ha
    rw [load_mul P (hp p hpP).ne_zero (hp q hqP).ne_zero,
      load_prime P (hp p hpP) hpP, load_prime P (hp q hqP) hqP]
  have hde : load P (∏ a ∈ A, a) = 2*n := by
    rw [load_prod P A _ (fun a ha => by have := ha_pos a ha; omega),
      Finset.sum_congr rfl hload, Finset.sum_const, nsmul_eq_mul, hc, Nat.mul_comm]
    simp
  have hAprod : (∏ a ∈ A, a) ≠ 0 :=
    prod_ne_zero_iff.mpr (fun a ha => by have := ha_pos a ha; omega)
  have hBprod : (∏ b ∈ B, b) ≠ 0 :=
    prod_ne_zero_iff.mpr (fun b hb => Nat.ne_of_gt (hb_pos b hb))
  have hfactor := (Nat.factorization_le_iff_dvd hAprod hBprod).2 dvd
  have hsum : 2*n ≤ ∑ b ∈ B, load P b := by
    rw [← hde, ← load_prod P B _ (fun b hb => Nat.ne_of_gt (hb_pos b hb))]
    exact sum_le_sum (fun p _ => hfactor p)
  have hp_ne : P.Nonempty := by
    obtain ⟨a,ha⟩ := Finset.card_pos.mp (hc ▸ hn)
    obtain ⟨p, hpP, _⟩ := source a ha
    exact ⟨p,hpP⟩
  by_cases hmem : N ∈ B
  · have htail : ∑ b ∈ B.erase N, load P b ≤ (B.erase N).card := calc
      _ ≤ ∑ _b ∈ B.erase N, 1 :=
        sum_le_sum (fun b hb => hr b (mem_of_mem_erase hb) (mem_erase.mp hb).1)
      _ = _ := by simp
    have he := Finset.sum_erase_add B (load P) hmem
    have hcard := Finset.card_erase_add_one hmem
    have hcenter : load P N = 2*L.card + R.card := by
      unfold load P
      rw [sum_union dis, sum_congr rfl hL, sum_congr rfl hR]
      simp [Nat.mul_comm]
    omega
  · have hh : ∑ b ∈ B, load P b ≤ B.card := calc
      _ ≤ ∑ _b ∈ B, 1 :=
        sum_le_sum (fun b hb => hr b hb (fun eq => hmem (eq ▸ hb)))
      _ = _ := by simp
    have hp_pos := Finset.card_pos.mpr hp_ne
    rw [show P = L ∪ R from rfl, card_union_of_disjoint dis] at hp_pos
    omega

#print axioms lower_from_two_bands
end Erdos708.IntegralBound
