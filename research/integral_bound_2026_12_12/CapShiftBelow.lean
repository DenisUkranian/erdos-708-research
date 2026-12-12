import CapShiftFG

namespace Erdos708.IntegralBound.CapShift
open Finset
open scoped Classical

def below : Nat → List Nat
  | 0 => []
  | r+1 => if Nat.Prime r then r :: below r else below r

theorem mem_below (p r : Nat) : p ∈ below r ↔ Nat.Prime p ∧ p < r := by
  induction r with
  | zero => simp [below]
  | succ r ih =>
    rw [below]
    by_cases h : Nat.Prime r
    · rw [if_pos h, List.mem_cons, ih]
      constructor
      · rintro (rfl | ⟨pr,lt⟩)
        · exact ⟨h,by omega⟩
        · exact ⟨pr,by omega⟩
      · rintro ⟨pr,lt⟩
        by_cases he : p = r
        · exact .inl he
        · exact .inr ⟨pr,by omega⟩
    · rw [if_neg h, ih]
      exact ⟨fun ⟨pr,le⟩ => ⟨pr,by omega⟩, fun ⟨pr,le⟩ =>
        ⟨pr, by have : p ≠ r := fun eq => h (eq ▸ pr); omega⟩⟩

theorem below_nd (r : Nat) : (below r).Nodup := by
  induction r with
  | zero => simp [below]
  | succ r ih =>
    rw [below]
    split
    · simp [mem_below,ih]
    · exact ih

theorem source_eq (ps : List Nat) (r N : Nat)
    (full : ∀ p, p ∈ ps ↔ Nat.Prime p ∧ p < r) :
    (∑ i ∈ Ioc 0 N, mask (large r) (prob ps) i) = W ps 0 N - B ps N := by
  unfold W B
  rw [zero_add, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  have iff : smooth ps i ↔ ¬ large r i := by
    constructor
    · rintro sm ⟨p,pp,le,div⟩
      have := ((full p).mp (sm p pp div)).2
      omega
    · intro h p pp div
      exact (full p).mpr ⟨pp,lt_of_not_ge fun ge => h ⟨p,pp,ge,div⟩⟩
  by_cases h : large r i <;> simp [mask, iff, h]

theorem prob_le_one (ps : List Nat) (i : Nat) : prob ps i ≤ 1 := by
  induction ps with
  | nil => exact le_rfl
  | cons p ps ih =>
    change (1/2 : ℚ) ^ (i.factorization p) * prob ps i ≤ 1
    exact mul_le_one₀ (pow_le_one₀ (by norm_num) (by norm_num)) (prob_nn _ _) ih

theorem G_zero (ps : List Nat) (s : Nat) : -1 ≤ G ps s 0 := by
  have eq : Ioc s (s+1) = ({s+1} : Finset Nat) := by
    ext i
    simp only [mem_Ioc,mem_singleton]
    omega
  simp [G, B, W, eq, prob_le_one]

theorem W_empty (s N : Nat) : W [] s N = N := by
  simp [W, prob, Nat.card_Ioc]

theorem B_empty (N : Nat) (hN : 0 < N) : B [] N = 1 := by
  have eq : (Ioc 0 N).filter (smooth []) = ({1} : Finset Nat) := by
    ext i
    rw [mem_filter, mem_Ioc, mem_singleton]
    constructor
    · rintro ⟨_,s⟩
      by_contra ne
      obtain ⟨p,pp,div⟩ := Nat.exists_prime_and_dvd ne
      simpa using s p pp div
    · rintro rfl
      exact ⟨⟨by decide,hN⟩,fun _ hp div => (hp.not_dvd_one div).elim⟩
  unfold B mask
  rw [← sum_filter, eq, sum_singleton]
  rfl

theorem F_empty (s N : Nat) (hN : 0 < N) : F [] s N = 1 := by
  rw [F, B_empty N hN, W_empty, W_empty]
  ring

theorem G_empty (s N : Nat) (hN : 0 < N) : G [] s N = 0 := by
  rw [G, B_empty N hN, W_empty, W_empty]
  push_cast
  ring

end Erdos708.IntegralBound.CapShift
