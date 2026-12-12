import ScalarLargeTrim

/-! Above the cutoff N/3, every nonsmooth integer in the initial
interval is a prime or its double. Each such term also saves at
least one exponent from the allowance for the shifted interval. -/
namespace Erdos708.IntegralBound.CapShift
open Finset
open scoped Classical

theorem scalarPrimes_mem {N p : Nat} :
    p ∈ scalarPrimes N ↔ p.Prime ∧ p ≤ N := by
  simp only [scalarPrimes,mem_filter,mem_range,Nat.lt_succ_iff,and_comm]

def above (N : Nat) (ps : List Nat) := scalarPrimes N \ ps.toFinset

variable {ps : List Nat} {r : Nat}

theorem above_mem (seg : ∀ p, p ∈ ps ↔ Nat.Prime p ∧ p < r) {N p : Nat} :
    p ∈ above N ps ↔ p.Prime ∧ r ≤ p ∧ p ≤ N := by
  rw [above,mem_sdiff,scalarPrimes_mem,List.mem_toFinset,seg]
  exact ⟨fun h => ⟨h.1.1,le_of_not_gt (fun lt => h.2 ⟨h.1.1,lt⟩),h.1.2⟩,
    fun h => ⟨⟨h.1,h.2.2⟩, fun m => h.2.1.not_gt m.2⟩⟩

theorem above_card (N : Nat) (nd : ps.Nodup)
    (seg : ∀ p, p ∈ ps ↔ Nat.Prime p ∧ p < r) :
    (above N ps).card = (scalarPrimes N).card - ps.length := by
  rw [above, ← List.toFinset_card_of_nodup nd]
  by_cases hr : r ≤ N
  · apply card_sdiff_of_subset
    intro p hp
    obtain ⟨pp,lt⟩ := (seg p).mp (List.mem_toFinset.mp hp)
    exact scalarPrimes_mem.mpr ⟨pp,by omega⟩
  · have inc : scalarPrimes N ⊆ ps.toFinset := by
      intro p hp
      obtain ⟨pp,le⟩ := scalarPrimes_mem.mp hp
      exact List.mem_toFinset.mpr ((seg p).mpr ⟨pp,by omega⟩)
    rw [sdiff_eq_empty_iff_subset.mpr inc,card_empty,Nat.sub_eq_zero_of_le (card_le_card inc)]

private theorem prob_even {i : Nat} (nd : ps.Nodup) (two : 2 ∈ ps)
    (pos : 0 < i) (he : 2 ∣ i) : prob ps i ≤ 1/2 := by
  have one : 1 ≤ i.factorization 2 :=
    (Nat.prime_two.pow_dvd_iff_le_factorization pos.ne').mp (by simpa using he)
  have le : 1 ≤ smallExps ps i := one.trans
    (single_le_sum (f := fun p => i.factorization p) (fun _ _ => Nat.zero_le _)
      (List.mem_toFinset.mpr two))
  rw [prob_exponent ps i nd]
  simpa only [pow_one] using pow_le_pow_of_le_one
    (by norm_num : 0 ≤ (1/2 : ℚ)) (by norm_num) le

private theorem sum_indicator (N : Nat) (S : Finset Nat) :
    (∑ i ∈ Ioc 0 N, if i ∈ S then (1 : ℚ) else 0) ≤ (S.card : ℚ) := by
  rw [sum_boole]
  exact_mod_cast (card_le_card (show {x ∈ Ioc 0 N | x ∈ S} ⊆ S from
    fun _ h => (mem_filter.mp h).2))

theorem large_source (N : Nat) (nd : ps.Nodup)
    (seg : ∀ p, p ∈ ps ↔ Nat.Prime p ∧ p < r)
    (big : 9 ≤ N) (high : N/3 < r) :
    (∑ i ∈ Ioc 0 N, mask (large r) (prob ps) i) ≤
      ((above N ps).card : ℚ) + (↑(above (N/2) ps).card : ℚ) / 2 := by
  let S := (above (N/2) ps).image (fun i => 2*i)
  have bound (i : Nat) (hi : i ∈ Ioc 0 N) :
      mask (large r) (prob ps) i ≤
        (if i ∈ above N ps then (1 : ℚ) else 0) + (if i ∈ S then (1 : ℚ) else 0)/2 := by
    rw [mask]
    split
    · next h =>
      obtain ⟨p,pp,pr,d⟩ := h
      obtain ⟨lo,up⟩ := mem_Ioc.mp hi
      obtain ⟨a,eq⟩ := d
      have small : a < 3 := by
        by_contra! ge
        have := Nat.mul_le_mul_left p ge
        omega
      have pos : 0 < a := Nat.pos_of_mul_pos_left (eq ▸ lo : 0 < p*a)
      interval_cases a
      · simp only [mul_one] at eq
        have mem : i ∈ above N ps := (above_mem seg).mpr (by rw [eq]; exact ⟨pp,pr,by omega⟩)
        rw [if_pos mem,prob_exponent ps i nd]
        exact (pow_le_one₀ (by norm_num) (by norm_num)).trans (le_add_of_nonneg_right
          (by split <;> norm_num))
      · have mem : i ∈ S := mem_image.mpr ⟨p,(above_mem seg).mpr ⟨pp,pr,by omega⟩,by omega⟩
        rw [if_pos mem]
        have two := (seg 2).mpr ⟨Nat.prime_two,by omega⟩
        exact (prob_even nd two lo ⟨p,by omega⟩).trans (le_add_of_nonneg_left
          (by split <;> norm_num))
    · split_ifs <;> norm_num
  have h := sum_le_sum bound
  rw [sum_add_distrib,← sum_div] at h
  have le : (S.card : ℚ) ≤ (↑(above (N/2) ps).card : ℚ) := by
    exact_mod_cast (card_image_le : S.card ≤ (above (N/2) ps).card)
  exact h.trans (add_le_add (sum_indicator _ _) (div_le_div_of_nonneg_right
    ((sum_indicator N S).trans le) (by norm_num)))

private theorem prime_saving {p N : Nat} (pp : p.Prime) (le : p ≤ N) :
    1 + (if p ≤ N/2 then 1 else 0) ≤ ∑ i ∈ Ioc 0 N, i.factorization p := by
  have single : 1 ≤ p.factorization p :=
    (pp.pow_dvd_iff_le_factorization pp.ne_zero).mp (by simp)
  have mem : p ∈ Ioc 0 N := mem_Ioc.mpr ⟨pp.pos, le⟩
  split
  · next h =>
    have pos := pp.pos
    have twice : 1 ≤ (2*p).factorization p :=
      (pp.pow_dvd_iff_le_factorization (by omega : 2*p ≠ 0)).mp (by simp)
    have inc : ({p,2*p} : Finset Nat) ⊆ Ioc 0 N := by
      exact insert_subset mem (singleton_subset_iff.mpr (mem_Ioc.mpr ⟨by omega,by omega⟩))
    apply le_trans _ (sum_le_sum_of_subset inc)
    rw [sum_pair (by omega : p ≠ 2*p)]
    exact Nat.add_le_add single twice
  · rw [add_zero]
    exact single.trans (single_le_sum (f := fun i : Nat => i.factorization p)
      (fun _ _ => Nat.zero_le _) mem)

theorem exponent_allowance (N : Nat)
    (seg : ∀ p, p ∈ ps ↔ Nat.Prime p ∧ p < r) (cut : r ≤ N) :
    (∑ p ∈ ps.toFinset, ∑ i ∈ Ioc 0 N, i.factorization p) +
      (above N ps).card + (above (N/2) ps).card ≤ scalarOmega N := by
  have inc : ps.toFinset ⊆ scalarPrimes N := by
    intro p hp
    obtain ⟨pp,lt⟩ := (seg p).mp (List.mem_toFinset.mp hp)
    exact scalarPrimes_mem.mpr ⟨pp,by omega⟩
  have saving : ∀ p ∈ above N ps,
      1 + (if p ≤ N/2 then 1 else 0) ≤ ∑ i ∈ Ioc 0 N, i.factorization p := by
    intro p hp
    obtain ⟨pp,_,le⟩ := (above_mem seg).mp hp
    exact prime_saving pp le
  have sm := sum_le_sum saving
  have eq : (above N ps).filter (fun p => p ≤ N/2) = above (N/2) ps := by
    ext p
    rw [mem_filter,above_mem seg,above_mem seg]
    exact ⟨fun h => ⟨h.1.1,h.1.2.1,h.2⟩, fun ⟨hp,hr,le⟩ => ⟨⟨hp,hr,by omega⟩,le⟩⟩
  rw [sum_add_distrib,sum_boole,eq,sum_const,smul_eq_mul,mul_one,Nat.cast_id] at sm
  rw [scalarOmega, ← sum_sdiff inc, add_assoc, add_comm]
  exact Nat.add_le_add_right sm _

#print axioms large_source
#print axioms exponent_allowance
end Erdos708.IntegralBound.CapShift
