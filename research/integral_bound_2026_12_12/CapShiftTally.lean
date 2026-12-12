import CapShiftCoin

/-! Sums over shifted multiples and the one-dimensional input to the comparison. -/
namespace Erdos708.IntegralBound.CapShift
open Finset
open scoped Classical

def multiples (s M d : Nat) := (Ioc s (s+M)).filter (fun x => d ∣ x)

def tally (s M d : Nat) (g : Nat → ℚ) := ∑ i ∈ multiples s M d, g i

noncomputable def mask (P : Nat → Prop) (g : Nat → ℚ) (i : Nat) := if P i then g i else 0

theorem tally_add (s M d : Nat) (f g : Nat → ℚ) :
    tally s M d (fun i => f i + g i) = tally s M d f + tally s M d g :=
  sum_add_distrib

theorem tally_mono (s M d : Nat) {f g : Nat → ℚ} (le : ∀ i, f i ≤ g i) :
    tally s M d f ≤ tally s M d g := sum_le_sum fun i _ => le i

theorem tally_one (s M : Nat) (g : Nat → ℚ) :
    tally s M 1 g = ∑ i ∈ Ioc s (s+M), g i := by
  simp [tally, multiples]

theorem tally_levels (s M d p L : Nat) (hi : s + M ≤ L)
    (pp : Nat.Prime p) (cp : d.Coprime p) (f : Nat → Nat → ℚ) :
    tally s M d (fun i => f i (i.factorization p)) =
      tally s M d (fun i => f i 0) +
      ∑ j ∈ range L, tally s M (d*p^(j+1)) (fun i => f i (j+1) - f i j) := by
  have point (i : Nat) (hm : i ∈ multiples s M d) :
      f i (i.factorization p) = f i 0 +
        ∑ j ∈ range L, if d*p^(j+1) ∣ i then f i (j+1) - f i j else 0 := by
    obtain ⟨hi',hd⟩ := mem_filter.mp hm
    obtain ⟨lo,le⟩ := mem_Ioc.mp hi'
    have nn : i ≠ 0 := by omega
    have eq : (range L).filter (fun j => d*p^(j+1) ∣ i) = range (i.factorization p) := by
      ext j
      rw [mem_filter, mem_range, mem_range]
      have iff : d*p^(j+1) ∣ i ↔ j+1 ≤ i.factorization p := by
        rw [← pp.pow_dvd_iff_le_factorization nn]
        exact ⟨fun h => dvd_of_mul_left_dvd h,
          fun h => (cp.pow_right (j+1)).mul_dvd_of_dvd_of_dvd hd h⟩
      rw [iff]
      have := Nat.factorization_lt p nn
      omega
    rw [← sum_filter, eq, sum_range_sub]
    ring
  unfold tally
  rw [sum_congr rfl point, sum_add_distrib, sum_comm (s := multiples s M d)]
  congr 1
  apply sum_congr rfl
  intro j _
  rw [← sum_filter]
  have eq : (multiples s M d).filter (fun i => d*p^(j+1) ∣ i) = multiples s M (d*p^(j+1)) := by
    ext i
    simp only [multiples, mem_filter]
    exact ⟨fun h => ⟨h.1.1,h.2⟩, fun h => ⟨⟨h.1,dvd_of_mul_right_dvd h.2⟩,h.2⟩⟩
  rw [eq]

theorem quotient_lower (s M d : Nat) (pos : 0 < d) (g : Nat → ℚ) (nn : ∀ i, 0 ≤ g i) :
    (∑ i ∈ Ioc (s/d) (s/d + M/d), g (d*i)) ≤ tally s M d g := by
  let J := Ioc (s/d) (s/d + M/d)
  have incl : J.image (fun i => d*i) ⊆ multiples s M d := by
    intro y hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
    obtain ⟨lo,up⟩ := mem_Ioc.mp hi
    apply mem_filter.mpr
    refine ⟨mem_Ioc.mpr ⟨?_,?_⟩, dvd_mul_right d i⟩
    · rw [mul_comm, ← Nat.div_lt_iff_lt_mul pos]
      exact lo
    · have h := Nat.mul_le_mul_left d up
      rw [Nat.mul_add] at h
      exact h.trans (Nat.add_le_add (Nat.mul_div_le s d) (Nat.mul_div_le M d))
  have h := sum_le_sum_of_subset_of_nonneg incl (fun i _ _ => nn i)
  rw [sum_image (by intro a _ b _ e; exact Nat.eq_of_mul_eq_mul_left pos e :
    Set.InjOn (fun i => d*i) ↑J)] at h
  exact h

theorem quotient_source (M d : Nat) (pos : 0 < d) (g : Nat → ℚ) :
    tally 0 M d g = ∑ i ∈ Ioc 0 (M/d), g (d*i) := by
  have eq : multiples 0 M d = (Ioc 0 (M/d)).image (fun i => d*i) := by
    ext y
    simp only [multiples, mem_filter, mem_Ioc, zero_add, mem_image]
    constructor
    · rintro ⟨⟨lo,up⟩,i,rfl⟩
      refine ⟨i,⟨Nat.pos_of_mul_pos_left lo, (Nat.le_div_iff_mul_le pos).mpr ?_⟩,rfl⟩
      rwa [mul_comm]
    · rintro ⟨i,⟨lo,up⟩,rfl⟩
      refine ⟨⟨Nat.mul_pos pos lo, ?_⟩, dvd_mul_right d i⟩
      rw [mul_comm]
      exact (Nat.le_div_iff_mul_le pos).mp up
  rw [tally, eq, sum_image (by intro a _ b _ e; exact Nat.eq_of_mul_eq_mul_left pos e :
    Set.InjOn (fun i => d*i) ↑(Ioc 0 (M/d)))]

theorem constant_transfer (s M d : Nat) (pos : 0 < d) (c : ℚ) (nn : 0 ≤ c) :
    tally 0 M d (fun _ => c) ≤ tally s M d (fun _ => c) := by
  rw [quotient_source _ _ pos]
  apply le_trans _ (quotient_lower s M d pos _ (fun _ => nn))
  simp

/-- The probability of one specified outcome at bases in ps. -/
def prob (ps : List Nat) (i : Nat) : ℚ :=
  (ps.map (fun p => (1/2 : ℚ) ^ (i.factorization p))).prod

def large (r i : Nat) := ∃ q, Nat.Prime q ∧ r ≤ q ∧ q ∣ i

/-- A scalar, price-independent form of the shifted comparison. -/
def Scalar : Prop :=
  ∀ (s N r : Nat) (ps : List Nat), ps.Nodup →
    (∀ p ∈ ps, Nat.Prime p ∧ p < r) →
    (∑ i ∈ Ioc 0 N, mask (large r) (prob ps) i) ≤
      ∑ i ∈ Ioc s (s+N), prob ps i

theorem prob_nn (ps : List Nat) (i : Nat) : 0 ≤ prob ps i := by
  induction ps with
  | nil => exact zero_le_one
  | cons p ps ih =>
    change 0 ≤ (1/2 : ℚ)^(i.factorization p) * prob ps i
    positivity

theorem prob_mul (ps : List Nat) (a b : Nat) (ha : 0 < a) (hb : 0 < b) :
    prob ps (a*b) = prob ps a * prob ps b := by
  induction ps with
  | nil => simp [prob]
  | cons p ps ih =>
    simp only [prob, List.map_cons, List.prod_cons] at ih ⊢
    rw [Nat.factorization_mul ha.ne' hb.ne', Finsupp.add_apply, pow_add] at *
    rw [ih]
    ring

end Erdos708.IntegralBound.CapShift
