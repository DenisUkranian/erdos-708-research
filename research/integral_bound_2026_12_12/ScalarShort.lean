import CapShiftFG

/-! Direct lower bounds for G on short intervals in Appendix A.
Every pair of consecutive sites has one even member. For five sites,
the first, third and fifth include a multiple of three. -/
namespace Erdos708.IntegralBound.CapShift
open Finset
open scoped Classical

private theorem short_prob_one (ps : List Nat) : prob ps 1 = 1 := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp [prob] at ih ⊢

private theorem short_prob_le (ps : List Nat) (x : Nat) : prob ps x ≤ 1 := by
  induction ps with
  | nil => exact le_rfl
  | cons p ps ih =>
    change (1/2 : ℚ)^(x.factorization p) * prob ps x ≤ 1
    exact (mul_le_of_le_one_left (prob_nn _ _) (pow_le_one₀ (by norm_num) (by norm_num))).trans ih

private theorem short_prob_prime (ps : List Nat) (q : Nat)
    (nd : ps.Nodup) (hq : Nat.Prime q) (mem : q ∈ ps) : prob ps q = 1/2 := by
  have h : prob ps q = (∏ p ∈ ps.toFinset, (1/2 : ℚ) ^ (q.factorization p)) :=
    (List.prod_toFinset _ nd).symm
  rw [h,prod_eq_single_of_mem q (List.mem_toFinset.mpr mem)]
  · rw [hq.factorization_self, pow_one]
  · intro p _ ne
    simp [hq.factorization, Ne.symm ne]

private theorem short_prob_dvd (ps : List Nat) (q x : Nat)
    (nd : ps.Nodup) (hq : Nat.Prime q) (mem : q ∈ ps) (hx : 0 < x) (dv : q ∣ x) :
    prob ps x ≤ 1/2 := by
  obtain ⟨a,rfl⟩ := dv
  have ha : 0 < a := Nat.pos_of_mul_pos_left hx
  rw [prob_mul ps q a hq.pos ha, short_prob_prime ps q nd hq mem]
  exact mul_le_of_le_one_right (by norm_num) (short_prob_le ps _)

private theorem short_pair (s : Nat) (ps : List Nat) (nd : ps.Nodup) (h2 : 2 ∈ ps) :
    prob ps (s+1) + prob ps (s+2) ≤ 3/2 := by
  have h : 2 ∣ s+1 ∨ 2 ∣ s+2 := by omega
  rcases h with h|h
  · linarith [short_prob_dvd _ _ _ nd Nat.prime_two h2 (by omega) h, short_prob_le ps (s+2)]
  · linarith [short_prob_dvd _ _ _ nd Nat.prime_two h2 (by omega) h, short_prob_le ps (s+1)]

private theorem short_five (s : Nat) (ps : List Nat) (nd : ps.Nodup) (h2 : 2 ∈ ps)
    (h3 : 3 ∈ ps) :
    prob ps (s+1) + prob ps (s+2) + prob ps (s+3) + prob ps (s+4) + prob ps (s+5) ≤ 7/2 := by
  have even (i : Nat) (hi : 0 < i) (he : 2 ∣ i) :=
    short_prob_dvd ps 2 i nd Nat.prime_two h2 hi he
  have triple (i : Nat) (hi : 0 < i) (he : 3 ∣ i) :=
    short_prob_dvd ps 3 i nd Nat.prime_three h3 hi he
  by_cases h : 2 ∣ s + 1
  · linarith [even (s+1) (by omega) h, even (s+3) (by omega) (by omega),
      even (s+5) (by omega) (by omega), short_prob_le ps (s+2), short_prob_le ps (s+4)]
  · have e2 := even (s+2) (by omega) (by omega)
    have e4 := even (s+4) (by omega) (by omega)
    have htri : 3 ∣ s+1 ∨ 3 ∣ s+3 ∨ 3 ∣ s+5 := by
      have := Nat.mod_lt s (show 0 < 3 by decide)
      interval_cases hmod : s % 3 <;> omega
    rcases htri with ht | ht | ht
    · linarith [triple (s+1) (by omega) ht, short_prob_le ps (s+3), short_prob_le ps (s+5)]
    · linarith [triple (s+3) (by omega) ht, short_prob_le ps (s+1), short_prob_le ps (s+5)]
    · linarith [triple (s+5) (by omega) ht, short_prob_le ps (s+1), short_prob_le ps (s+3)]

private theorem short_W_succ (ps : List Nat) (s n : Nat) :
    W ps s (n+1) = W ps s n + prob ps (s+(n+1)) := by
  unfold W
  rw [← Nat.add_assoc, sum_Ioc_succ_top (by omega)]

private theorem short_W_zero (ps : List Nat) (s : Nat) : W ps s 0 = 0 := by simp [W]

/-- The short shifts needed in the proof of the lower scalar recurrence. -/
theorem short_G (s N p : Nat) (ps : List Nat) (nd : ps.Nodup)
    (full : ∀ q, q ∈ ps ↔ Nat.Prime q ∧ q < p) (hp : 5 ≤ p) (hN : N < p)
    (hs : N = 1 ∨ N = 3 ∨ N = 4 ∨ N = 5) :
    (if N = 1 then 1/2 else 1 : ℚ) ≤ G ps s N := by
  have sm : B ps N = W ps 0 N := by
    unfold B W
    rw [zero_add]
    apply sum_congr rfl
    intro i hi
    obtain ⟨ip,le⟩ := mem_Ioc.mp hi
    have h : smooth ps i := fun q pq dv =>
      (full q).mpr ⟨pq, lt_of_le_of_lt ((Nat.le_of_dvd ip dv).trans le) hN⟩
    exact if_pos h
  have h2 := (full 2).mpr ⟨Nat.prime_two, by omega⟩
  have h3 := (full 3).mpr ⟨Nat.prime_three, by omega⟩
  have v1 := short_prob_one ps
  have v2 := short_prob_prime ps 2 nd Nat.prime_two h2
  have v3 := short_prob_prime ps 3 nd Nat.prime_three h3
  have v4 : prob ps 4 = 1/4 := by
    rw [show 4 = 2*2 by decide, prob_mul _ _ _ (by decide) (by decide), v2]
    norm_num
  have w1 : W ps 0 1 = 1 := by rw [short_W_succ ps 0 0, short_W_zero, zero_add, v1]
  have w3 : W ps 0 3 = 2 := by
    rw [short_W_succ ps 0 2, short_W_succ ps 0 1, w1]
    norm_num [v2, v3]
  have w4 : W ps 0 4 = 9/4 := by
    rw [short_W_succ ps 0 3, w3]
    norm_num [v4]
  have t2 := short_pair s ps nd h2
  have t4 : prob ps (s+3) + prob ps (s+4) ≤ 3/2 := short_pair (s+2) ps nd h2
  rw [G,sm]
  rcases hs with rfl|rfl|rfl|rfl
  · rw [w1, short_W_succ ps s 1, short_W_succ ps s 0, short_W_zero,
        if_pos rfl]
    linarith
  · rw [w3, short_W_succ ps s 3, short_W_succ ps s 2,
        short_W_succ ps s 1, short_W_succ ps s 0, short_W_zero,
        if_neg (by decide : (3 : Nat) ≠ 1)]
    linarith
  · rw [w4, short_W_succ ps s 4, short_W_succ ps s 3, short_W_succ ps s 2,
        short_W_succ ps s 1, short_W_succ ps s 0, short_W_zero,
        if_neg (by decide : (4 : Nat) ≠ 1)]
    linarith [short_five s ps nd h2 h3]
  · have v5 := short_prob_prime ps 5 nd (by decide) ((full 5).mpr ⟨by decide, hN⟩)
    have w5 : W ps 0 5 = 11/4 := by
      rw [short_W_succ ps 0 4, w4]
      norm_num [v5]
    have t6 : prob ps (s+5) + prob ps (s+6) ≤ 3/2 := short_pair (s+4) ps nd h2
    rw [w5, short_W_succ ps s 5, short_W_succ ps s 4, short_W_succ ps s 3, short_W_succ ps s 2,
        short_W_succ ps s 1, short_W_succ ps s 0, short_W_zero,
        if_neg (by decide : (5 : Nat) ≠ 1)]
    linarith

#print axioms short_G
end Erdos708.IntegralBound.CapShift
