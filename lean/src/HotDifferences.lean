import Mathlib.Data.Finset.Prod
import Mathlib.Order.Interval.Finset.Nat

/-! Counting source rows by the gaps between consecutive multiples in a marked set. -/

namespace Erdos708.IntegralBound
open Finset

private theorem count_increasing_pairs (H : Finset ℕ) :
    2 * (H.offDiag.filter fun x => x.1 < x.2).card ≤ H.card * H.card - H.card := by
  let P := H.offDiag.filter fun x => x.1 < x.2
  have sub : P ∪ P.image Prod.swap ⊆ H.offDiag := by
    intro x hx
    rcases mem_union.mp hx with h | h
    · exact (mem_filter.mp h).1
    · obtain ⟨y,hy,rfl⟩ := mem_image.mp h
      obtain ⟨left,right,ne⟩ := mem_offDiag.mp (mem_filter.mp hy).1
      exact mem_offDiag.mpr ⟨right,left,ne.symm⟩
  have sep : Disjoint P (P.image Prod.swap) := by
    refine disjoint_left.mpr ?_
    intro x hx h
    obtain ⟨y,hy,rfl⟩ := mem_image.mp h
    exact (mem_filter.mp hy).2.not_gt (mem_filter.mp hx).2
  have count := card_le_card sub
  rw [card_union_of_disjoint sep, card_image_of_injective _ Prod.swap_injective,
      offDiag_card, ← Nat.two_mul] at count
  exact count

/-- Every positive multiple of a marked divisor after the first can be encoded
by two consecutive marked sites. Their difference recovers the divisor, and
the second site recovers the original multiple after undoing the shift.
There is no restriction on the overlap between different sets of multiples. -/
theorem hot_differences (A H : Finset ℕ) (M s : ℕ) (ha : A ⊆ Ioc 0 M)
    (hot : ∀ a ∈ A, ∃ d : ℕ, 0 < d ∧ d < a ∧ d ∣ a ∧
      ∀ x ∈ Ioc s (s+M), d ∣ x → x ∈ H) :
    2 * A.card ≤ H.card * H.card - H.card := by
  let decode := fun x : ℕ × ℕ => x.2 - (x.2 - x.1) * (s / (x.2 - x.1))
  apply le_trans _ (count_increasing_pairs H)
  apply Nat.mul_le_mul_left
  apply card_le_card_of_surjOn decode
  intro a h
  obtain ⟨d,hd,lt,dv,marked⟩ := hot a h
  have le := (mem_Ioc.mp (ha h)).2
  have gap := Nat.le_of_dvd (Nat.sub_pos_of_lt lt) (Nat.dvd_sub dv (dvd_refl d))
  have rem := Nat.mod_lt s hd
  have eq := Nat.mod_add_div s d
  let y := d * (s / d) + a
  have dvd : d ∣ y := Nat.dvd_add (Nat.dvd_mul_right d _) dv
  have yH : y ∈ H := marked y (mem_Ioc.mpr (by unfold y; omega)) dvd
  have xH : y - d ∈ H := marked _ (mem_Ioc.mpr (by unfold y; omega))
    (Nat.dvd_sub dvd (dvd_refl d))
  have step : y - d < y := by unfold y; omega
  refine ⟨(y-d,y), mem_filter.mpr ⟨mem_offDiag.mpr ⟨xH,yH,step.ne⟩,step⟩, ?_⟩
  change y - (y - (y-d)) * (s / (y - (y-d))) = a
  rw [show y - (y-d) = d by unfold y; omega]
  unfold y
  omega

#print axioms hot_differences
end Erdos708.IntegralBound
