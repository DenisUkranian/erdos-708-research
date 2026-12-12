import CapShiftScalar

/-! Deleting at most one maximal multiple per prime controls all
remaining valuation layers by those of the initial interval. -/
namespace Erdos708.IntegralBound.CapShift
open Finset IntervalLevelCover

def scalarPrimes (N : Nat) := (range (N+1)).filter Nat.Prime

/-- Total number of prime factors of N!, counted with multiplicity. -/
def scalarOmega (N : Nat) :=
  ∑ p ∈ scalarPrimes N, ∑ i ∈ Ioc 0 N, i.factorization p

def smallExps (ps : List Nat) (i : Nat) := ∑ p ∈ ps.toFinset, i.factorization p

private theorem valuation_layers (I : Finset Nat) (L p : Nat) (pp : Nat.Prime p)
    (bound : ∀ i ∈ I, 0 < i ∧ i ≤ L) :
    (∑ i ∈ I, i.factorization p) =
    ∑ j ∈ range L, (I.filter (fun i => p^(j+1) ∣ i)).card := by
  have point (i : Nat) (hi : i ∈ I) :
      i.factorization p = ∑ j ∈ range L, if p^(j+1) ∣ i then 1 else 0 := by
    obtain ⟨lo,up⟩ := bound i hi
    have eq : (range L).filter (fun j => p^(j+1) ∣ i) = range (i.factorization p) := by
      ext j
      rw [mem_filter,mem_range,mem_range,pp.pow_dvd_iff_le_factorization lo.ne']
      have := Nat.factorization_lt p lo.ne'
      omega
    rw [sum_boole,eq,card_range,Nat.cast_id]
  rw [sum_congr rfl point,sum_comm]
  simp only [sum_boole,Nat.cast_id]

private theorem div_upper (s N d : Nat) (pos : 0 < d) :
    (s+N)/d - s/d ≤ N/d + 1 := by
  rw [Nat.sub_le_iff_le_add]
  suffices h : (s+N)/d < s/d + N/d + 2 by omega
  rw [Nat.div_lt_iff_lt_mul pos]
  have hs := Nat.div_add_mod s d
  have hN := Nat.div_add_mod N d
  have us := Nat.mod_lt s pos
  have uN := Nat.mod_lt N pos
  nlinarith

private theorem trimmed_layers (s N p x : Nat) (U : Finset Nat) (pp : Nat.Prime p)
    (inc : U ⊆ Ioc s (s+N)) (mem : x ∈ Ioc s (s+N)) (removed : x ∉ U)
    (maximal : ∀ y ∈ Ioc s (s+N), y.factorization p ≤ x.factorization p) :
    (∑ i ∈ U, i.factorization p) ≤ ∑ i ∈ Ioc 0 N, i.factorization p := by
  have u (i : Nat) (hi : i ∈ U) : 0 < i ∧ i ≤ s+N := by
    obtain ⟨lo,up⟩ := mem_Ioc.mp (inc hi)
    omega
  have v (i : Nat) (hi : i ∈ Ioc 0 N) : 0 < i ∧ i ≤ s+N := by
    obtain ⟨lo,up⟩ := mem_Ioc.mp hi
    omega
  rw [valuation_layers U (s+N) p pp u, valuation_layers (Ioc 0 N) (s+N) p pp v]
  refine sum_le_sum (fun j _ => ?_)
  let d := p^(j+1)
  have dp : 0 < d := pow_pos pp.pos _
  let R := U.filter (fun i => d ∣ i)
  by_cases ne : R.Nonempty
  · obtain ⟨y,hy⟩ := ne
    obtain ⟨yu,yd⟩ := mem_filter.mp hy
    have posx := (mem_Ioc.mp mem).1
    have xd : d ∣ x := (pp.pow_dvd_iff_le_factorization (by omega : x ≠ 0)).mpr
      (((pp.pow_dvd_iff_le_factorization (u y yu).1.ne').mp yd).trans (maximal y (inc yu)))
    have cnt : R.card + 1 ≤ ((Ioc s (s+N)).filter (fun i => d ∣ i)).card := by
      rw [← card_insert_of_notMem (s := R) (a := x) (fun h => removed (mem_filter.mp h).1)]
      exact card_le_card (insert_subset (mem_filter.mpr ⟨mem,xd⟩) (filter_subset_filter _ inc))
    rw [countMultiples s N d dp] at cnt
    have cap := div_upper s N d dp
    have eq := countMultiples 0 N d dp
    simp only [zero_add, Nat.zero_div,Nat.sub_zero] at eq
    rw [eq]
    change R.card ≤ _
    omega
  · change R.card ≤ _
    rw [not_nonempty_iff_eq_empty.mp ne, card_empty]
    exact Nat.zero_le _

theorem trim (s N : Nat) (ps : List Nat) (pos : 0 < N)
    (pr : ∀ p ∈ ps, Nat.Prime p) :
    ∃ U ⊆ Ioc s (s+N), N ≤ U.card + ps.length ∧
      (∑ i ∈ U, smallExps ps i) ≤ ∑ p ∈ ps.toFinset, ∑ i ∈ Ioc 0 N, i.factorization p := by
  let J := Ioc s (s+N)
  have ne : J.Nonempty := ⟨s+1,mem_Ioc.mpr ⟨by omega,by omega⟩⟩
  choose x mem maximal using fun p : Nat => exists_max_image J (fun i => i.factorization p) ne
  let R := ps.toFinset.image x
  let U := J \ R
  have inc : U ⊆ J := sdiff_subset
  refine ⟨U,inc,?_,?_⟩
  · have len : J.card = N := by simp [J]
    have h := card_le_card_sdiff_add_card (s := J) (t := R)
    have r : R.card ≤ ps.length := card_image_le.trans (List.toFinset_card_le ps)
    rw [len] at h
    exact h.trans (Nat.add_le_add_left r _)
  · unfold smallExps
    rw [sum_comm]
    refine sum_le_sum (fun p hp => ?_)
    exact trimmed_layers s N p (x p) U (pr p (List.mem_toFinset.mp hp)) inc
      (mem p) (fun h => (mem_sdiff.mp h).2 (mem_image_of_mem x hp)) (maximal p)

theorem prob_exponent (ps : List Nat) (i : Nat) (nd : ps.Nodup) :
    prob ps i = (1/2 : ℚ) ^ smallExps ps i := by
  rw [prob, smallExps, ← List.prod_toFinset _ nd, prod_pow_eq_pow_sum]

/-- The line through the two adjacent integer points k and k+1
lies below the discrete exponential at every natural input. -/
theorem integer_tangent (k d : Nat) :
    (k : ℚ) + 2 ≤ d + 2^(k+1) * (1/2 : ℚ)^d := by
  by_cases h : d ≤ k+1
  · have e : (2 : ℚ)^(k+1) * (1/2 : ℚ)^d = 2^(k+1-d) := by
      rw [one_div,inv_pow,← pow_sub₀ _ (by norm_num : (2 : ℚ) ≠ 0) h]
    have l : k+2 ≤ d + 2^(k+1-d) := by
      have := Nat.lt_two_pow_self (n := k+1-d)
      omega
    rw [e]
    exact_mod_cast l
  have t : (k : ℚ)+2 ≤ d := by exact_mod_cast (show k+2 ≤ d by omega)
  exact t.trans (le_add_of_nonneg_right (by positivity))

theorem weight_lower (s N k : Nat) (ps : List Nat) (pos : 0 < N)
    (nd : ps.Nodup) (pr : ∀ p ∈ ps, Nat.Prime p) :
    ((k : ℚ) + 2) * ((N : ℚ) - ps.length) ≤
      (↑(∑ p ∈ ps.toFinset, ∑ i ∈ Ioc 0 N, i.factorization p) : ℚ) +
      2^(k+1) * ∑ i ∈ Ioc s (s+N), prob ps i := by
  obtain ⟨U,inc,len,exps⟩ := trim s N ps pos pr
  have sz : (N : ℚ) - ps.length ≤ U.card := sub_le_iff_le_add.mpr (by exact_mod_cast len)
  have pay (i : Nat) :
      (k : ℚ) + 2 ≤ (smallExps ps i : ℚ) + 2^(k+1) * prob ps i := by
    rw [prob_exponent ps i nd]
    exact integer_tangent _ _
  have step := sum_le_sum (s := U) (fun i _ => pay i)
  rw [sum_const,nsmul_eq_mul,mul_comm (U.card : ℚ),sum_add_distrib,
      ← Nat.cast_sum, ← mul_sum] at step
  exact (mul_le_mul_of_nonneg_left sz (by positivity : 0 ≤ (k : ℚ) + 2)).trans
    (step.trans (add_le_add (by exact_mod_cast exps)
      (mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg inc
        (fun i _ _ => prob_nn ps i)) (by positivity))))

#print axioms weight_lower
end Erdos708.IntegralBound.CapShift
