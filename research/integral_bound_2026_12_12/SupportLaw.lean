import SupportRange

/-! The square-root law for the support conditions. The lower witnesses
are inherited from KnownRange, and the upper bound uses tau_support. -/
namespace Erdos708.IntegralBound
open Finset Asymptotics Filter Real

theorem support_bounds (n : ℕ) (hn : 2^128 ≤ n) :
    2*(n:ℝ) - √(6*(n:ℝ)) + 1/2 < (gOn SupportRange n:ℝ) ∧
      gOn SupportRange n + n.sqrt/256 ≤ 2*n := by
  have hu : 2*n - n.sqrt/256 ∈ upperBounds (valuesOn SupportRange n) := by
    rintro k ⟨A,M,s,c,_,b,h,rfl⟩
    have cost := tau_support A M s (c.symm ▸ hn) b h
    rw [c] at cost
    change tau A M s ≤ 2*n - n.sqrt/256
    omega
  have hi : gOn SupportRange n ≤ 2*n - n.sqrt/256 := csSup_le' hu
  have mono : gOn KnownRange n ≤ gOn SupportRange n := by
    apply csSup_le'
    rintro k ⟨A,M,s,c,m,b,h,rfl⟩
    exact le_csSup (s := valuesOn SupportRange n) ⟨_,hu⟩
      ⟨A,M,s,c,m,b,Or.inl h,rfl⟩
  refine ⟨(known_bounds n (by omega)).1.trans_le (Nat.cast_le.mpr mono),?_⟩
  have := Nat.sqrt_le_self n
  omega

theorem squareRootLaw_support : SquareRootLawOn SupportRange := by
  have two (n : ℕ) (hn : 2^128 ≤ n) :
      √(n:ℝ) ≤ 512 * ‖2*(n:ℝ) - (gOn SupportRange n:ℝ)‖ ∧
      ‖2*(n:ℝ) - (gOn SupportRange n:ℝ)‖ ≤ √6 * √(n:ℝ) := by
    obtain ⟨lo,hi⟩ := support_bounds n hn
    have hs : 256 ≤ n.sqrt := Nat.le_sqrt.mpr (by omega)
    have fit : n.sqrt.succ ≤ 512*(n.sqrt/256) := by omega
    have sq : n ≤ (512*(n.sqrt/256))^2 :=
      ((Nat.lt_succ_sqrt n).le.trans (Nat.mul_le_mul fit fit)).trans_eq (pow_two _).symm
    let t := n.sqrt/256
    have cost : (gOn SupportRange n:ℝ) + t ≤ 2*(n:ℝ) := by exact_mod_cast hi
    have root : √(n:ℝ) ≤ 512*(t:ℝ) :=
      Real.sqrt_le_iff.mpr ⟨by positivity,by exact_mod_cast sq⟩
    rw [Real.norm_of_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) t] :
      0 ≤ 2*(n:ℝ) - (gOn SupportRange n:ℝ)), ← Real.sqrt_mul (by norm_num)]
    constructor <;> linarith
  constructor
  · apply IsBigO.of_bound √6
    filter_upwards [eventually_ge_atTop (2^128)] with n hn
    rw [Real.norm_of_nonneg (sqrt_nonneg _)]
    exact (two n hn).2
  · apply IsBigO.of_bound 512
    filter_upwards [eventually_ge_atTop (2^128)] with n hn
    rw [Real.norm_of_nonneg (sqrt_nonneg _)]
    exact (two n hn).1

#print axioms squareRootLaw_support
end Erdos708.IntegralBound
