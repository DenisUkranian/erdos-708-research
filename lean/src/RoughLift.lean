import RoughSites
namespace Erdos708.IntegralBound.Root
open Finset Filter Real
noncomputable section
open scoped Classical

theorem lift_sites (w : Windows) (P : Finset ℕ) (M s d k a L Z T D B : ℕ)
    (pr : ∀ q ∈ P, Nat.Prime q) (sv : SieveRange L)
    (dp : 0 < d) (dr : d ≤ M.sqrt) (lab : w.label d = k)
    (cut : w.cut k = Z) (top : w.top k = T) (j : w.J = D+32*B)
    (ka : d = k*a) (ap : 0 < a) (sm : a < (Z+1)^D)
    (smooth : ∀ p ∈ a.primeFactors, p ≤ T)
    (avoid : ∀ p ∈ middleSet Z T, ¬ p ∣ k)
    (zp : 1 ≤ Z) (lp : 1 ≤ L) (fit : Z^L ≤ M.sqrt) (size : T*Z^L ≤ M.sqrt)
    (G : reciprocals (middleSet Z T) ≤ B)
    (F : Finset ℕ) (f : ∀ p ∈ F, Nat.Prime p ∧ Z < p ∧ p*Z^L ≤ M.sqrt)
    (rf : reciprocals F ≤ 1/32)
    (sel : ∀ y, divHits F y = 0 → k = 1 ∨ k = w.select (d*y)) :
    (fiber P M d).card ≤ 8*(sites w M s d).card := by
  let N := lengthQ s M d
  have r : M.sqrt ≤ M/d := (Nat.le_div_iff_mul_le dp).mpr
    ((Nat.mul_le_mul_left _ dr).trans (Nat.sqrt_le M))
  have u : M/d ≤ N := (lengthQ_bounds s M d dp).1
  have rn := r.trans u
  have z := (Nat.le_self_pow (by omega : L ≠ 0) Z).trans fit
  have h := sift_fiber_bound P M d L Z sv pr zp z dp (fit.trans r)
  let Q := (sift Z (s/d) N).filter fun y => d*y ∈ sites w M s d
  have sub : Q.image (fun y => d*y) ⊆ sites w M s d := by
    intro x m
    obtain ⟨y,l,rfl⟩ := mem_image.mp m
    exact (mem_filter.mp l).2
  have card := card_le_card sub
  rw [card_image_of_injOn (fun _ _ _ _ e => Nat.eq_of_mul_eq_mul_left dp e)] at card
  have v : (N:ℝ)*volume Z ≤ 4*Q.card := by
    refine many_good L Z (s/d) N B sv zp (fit.trans rn) F (middleSet Z T)
      (fun p m => ⟨(f p m).1,(f p m).2.1,(f p m).2.2.trans rn⟩) ?_ rf G Q ?_
    · intro p m
      obtain ⟨pm,l,b⟩ := mid_mem.mp m
      exact ⟨pm,l,((Nat.mul_le_mul_right _ b).trans size).trans rn⟩
    intro y m ok few
    refine mem_filter.mpr ⟨m,mem_filter.mpr ⟨?_,?_⟩⟩
    · have eq : s/d + N = (s+M)/d := Nat.add_sub_of_le (Nat.div_le_div_right (by omega : s ≤ s+M))
      have i := mem_Ioc.mp (mem_filter.mp m).1
      rw [eq,Nat.div_lt_iff_lt_mul dp,Nat.le_div_iff_mul_le dp] at i
      rw [mul_comm]
      exact mem_Ioc.mpr i
    unfold eligible
    rw [lab]
    dsimp only
    refine ⟨sel y ok,?_,a,y,ka,rfl,?_,?_,?_⟩
    · rw [j]
      exact band_estimate w d y k a Z T D B cut top ka ap sm avoid few
    · rw [cut,j]
      exact sm.trans_le (Nat.pow_le_pow_right (by omega) (by omega))
    · rwa [top]
    rw [cut]
    intro p pm
    obtain ⟨pp,dv,_⟩ := Nat.mem_primeFactors.mp pm
    exact lt_of_not_ge fun le => (mem_filter.mp m).2 p (Nat.mem_primesLE.mpr ⟨le,pp⟩) dv
  have q := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr u : (↑(M/d:ℕ):ℝ) ≤ N) (vol_pos Z).le
  have t : ((fiber P M d).card:ℝ) ≤ 8*(Q.card:ℝ) := by linarith
  exact (show (fiber P M d).card ≤ 8*Q.card by exact_mod_cast t).trans (Nat.mul_le_mul_left _ card)

end
end Erdos708.IntegralBound.Root
