import SiftShort
namespace Erdos708.IntegralBound.Root
open Finset Filter Real
noncomputable section
open scoped Classical

def reciprocals (S : Finset ℕ) := ∑ p ∈ S, (1:ℝ)/p

theorem rec_cover (S T U : Finset ℕ) (sub : S ⊆ T ∪ U) :
    reciprocals S ≤ reciprocals T + reciprocals U := by
  unfold reciprocals
  refine (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity)).trans ?_
  have h := sum_union_inter (s₁ := T) (s₂ := U) (f := fun p : ℕ => (1:ℝ)/p)
  linarith [sum_nonneg (s := T ∩ U) (f := fun p : ℕ => (1:ℝ)/p) (fun _ _ => by positivity)]

theorem band_constant (D : ℕ) : ∃ B : ℕ, ∀ Z T : ℕ, 1 ≤ Z → T < (Z+1)^D →
    reciprocals (Nat.primesLE T \ Nat.primesLE Z) ≤ B := by
  obtain ⟨b,h⟩ := eventually_atTop.mp harmonic_tail
  obtain ⟨c,hc⟩ := exists_nat_gt (reciprocals (Nat.primesLE b))
  refine ⟨c+1+D,?_⟩
  intro Z T zp hi
  let t := max b (Z+1)
  have tp : 1 ≤ t := by unfold t; omega
  have v (i : ℕ) : reciprocals (Nat.primesLE (t^(i+1)) \ Nat.primesLE Z) ≤ (c:ℝ)+1+i := by
    induction i with
    | zero =>
      rw [pow_one]
      refine (rec_cover _ (Nat.primesLE b) {Z+1} ?_).trans ?_
      · intro p m
        obtain ⟨a,o⟩ := mem_sdiff.mp m
        obtain ⟨l,pr⟩ := Nat.mem_primesLE.mp a
        have no : ¬ p ≤ Z := fun le => o (Nat.mem_primesLE.mpr ⟨le,pr⟩)
        rw [mem_union,mem_singleton]
        unfold t at l
        by_cases e : p ≤ b
        · exact Or.inl (Nat.mem_primesLE.mpr ⟨e,pr⟩)
        exact Or.inr (by omega)
      simp only [reciprocals,sum_singleton,Nat.cast_zero,add_zero] at *
      exact add_le_add hc.le (div_le_self (by norm_num) (by exact_mod_cast Nat.succ_pos Z))
    | succ i ih =>
      let u := t^(i+1)
      have tu : t ≤ u := Nat.le_self_pow (by omega) _
      have r := h u ((le_max_left _ _).trans tu)
      refine (rec_cover _ (Nat.primesLE u \ Nat.primesLE Z)
        (Nat.primesLE (u*u) \ Nat.primesLE u) ?_).trans ?_
      · intro p m
        obtain ⟨l,o⟩ := mem_sdiff.mp m
        obtain ⟨pz,pr⟩ := Nat.mem_primesLE.mp l
        rw [pow_succ] at pz
        by_cases e : p ∈ Nat.primesLE u
        · exact mem_union.mpr (Or.inl (mem_sdiff.mpr ⟨e,o⟩))
        exact mem_union.mpr (Or.inr (mem_sdiff.mpr
          ⟨Nat.mem_primesLE.mpr ⟨pz.trans (Nat.mul_le_mul_left u tu),pr⟩,e⟩))
      push_cast
      unfold reciprocals at *
      linarith
  have e := hi.le.trans ((Nat.pow_le_pow_left (le_max_right b (Z+1)) D).trans
    (Nat.pow_le_pow_right tp (Nat.le_succ D)))
  refine (sum_le_sum_of_subset_of_nonneg (f := fun p : ℕ => (1:ℝ)/p)
    (t := Nat.primesLE (t^(D+1)) \ Nat.primesLE Z) ?_ (fun _ _ _ => by positivity)).trans ?_
  · intro p m
    obtain ⟨l,o⟩ := mem_sdiff.mp m
    exact mem_sdiff.mpr ⟨Nat.mem_primesLE.mpr ⟨(Nat.mem_primesLE.mp l).1.trans e,
      (Nat.mem_primesLE.mp l).2⟩,o⟩
  push_cast
  exact v D

end
end Erdos708.IntegralBound.Root
