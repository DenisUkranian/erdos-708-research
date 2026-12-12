import RoughBand
namespace Erdos708.IntegralBound.Root
open Finset Filter Real
noncomputable section
open scoped Classical

def divHits (S : Finset ℕ) (y : ℕ) := (S.filter (fun p => p ∣ y)).card

theorem hit_bound (L Z s N : ℕ) (sv : SieveRange L) (zp : 1 ≤ Z) (S : Finset ℕ)
    (ok : ∀ p ∈ S, Nat.Prime p ∧ Z < p ∧ p*Z^L ≤ N) :
    (∑ y ∈ sift Z s N, (divHits S y:ℝ)) ≤ 4*N*volume Z*reciprocals S := by
  have eq : ∀ y, (divHits S y:ℝ) = ∑ p ∈ S, if p ∣ y then (1:ℝ) else 0 := by
    intro y
    rw [← sum_filter]
    simp [divHits]
  simp_rw [eq]
  rw [sum_comm,reciprocals,mul_sum]
  apply sum_le_sum
  intro p m
  obtain ⟨pr,l,h⟩ := ok p m
  rw [← sum_filter,sift_mul _ _ _ _ pr l,sum_const,nsmul_eq_mul,mul_one]
  have e := (Nat.le_div_iff_mul_le pr.pos).mpr (by rw [mul_comm];exact h : Z^L*p ≤ N)
  have v := (sv Z (s/p) (lengthQ s N p) zp (e.trans (lengthQ_bounds s N p pr.pos).1)).2
  have u : (1:ℝ) ≤ (N:ℝ)/p := by
    rw [le_div_iff₀ (by have := pr.pos; positivity),one_mul]
    exact_mod_cast (Nat.le_mul_of_pos_right p (pow_pos zp L)).trans h
  have b : (lengthQ s N p:ℝ) ≤ 2*((N:ℝ)/p) := by
    linarith [(abs_le.mp (lengthQ_real s N p pr.pos)).2]
  refine (Nat.cast_le.mpr card_image_le).trans (v.trans ?_)
  linarith [mul_le_mul_of_nonneg_right b (vol_pos Z).le,show (N:ℝ)/p=N*(1/(p:ℝ)) by ring,
    show 2*((N:ℝ)/p)*volume Z=2*N*volume Z*(1/(p:ℝ)) by ring]

theorem many_good (L Z s N B : ℕ) (sv : SieveRange L) (zp : 1 ≤ Z) (n : Z^L ≤ N)
    (F G : Finset ℕ) (f : ∀ p ∈ F, Nat.Prime p ∧ Z < p ∧ p*Z^L ≤ N)
    (g : ∀ p ∈ G, Nat.Prime p ∧ Z < p ∧ p*Z^L ≤ N)
    (rf : reciprocals F ≤ 1/32) (rg : reciprocals G ≤ B)
    (Q : Finset ℕ) (keep : ∀ y ∈ sift Z s N, divHits F y = 0 → divHits G y ≤ 32*B → y ∈ Q) :
    (N:ℝ)*volume Z ≤ 4*Q.card := by
  let X := sift Z s N
  let c : ℝ := 32*(B:ℝ)+1
  have cp : 0 < c := by unfold c; positivity
  have h : (∑ _y ∈ X, c) ≤ ∑ y ∈ X,
      ((if y ∈ Q then c else 0) + c*(divHits F y:ℝ) + divHits G y) := by
    apply sum_le_sum
    intro y m
    by_cases q : y ∈ Q
    · rw [if_pos q]
      linarith [mul_nonneg cp.le (Nat.cast_nonneg (α := ℝ) (divHits F y))]
    rw [if_neg q]
    by_cases a : divHits F y = 0
    · have b : 32*B+1 ≤ divHits G y := by
        by_contra! bad
        exact q (keep y m a (by omega))
      have d : 32*(B:ℝ)+1 ≤ divHits G y := by exact_mod_cast b
      unfold c
      rw [a,Nat.cast_zero]
      linarith
    have v : (1:ℝ) ≤ divHits F y := by exact_mod_cast (show 1 ≤ divHits F y by omega)
    linarith [mul_le_mul_of_nonneg_left v cp.le]
  rw [sum_const,nsmul_eq_mul,sum_add_distrib,sum_add_distrib,← sum_filter,sum_const,
    nsmul_eq_mul,← mul_sum] at h
  have u : ((X.filter (· ∈ Q)).card:ℝ) ≤ Q.card := by
    exact_mod_cast card_le_card (show X.filter (· ∈ Q) ⊆ Q from fun _ m => (mem_filter.mp m).2)
  have v := vol_pos Z
  have r := (hit_bound L Z s N sv zp F f).trans (mul_le_mul_of_nonneg_left rf (by positivity))
  have w := (hit_bound L Z s N sv zp G g).trans (mul_le_mul_of_nonneg_left rg (by positivity))
  have d : 4*N*volume Z*B ≤ (N:ℝ)*volume Z*c/8 := by
    unfold c
    linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) N) v.le]
  apply le_of_mul_le_mul_right _ cp
  unfold X at *
  linarith [mul_le_mul_of_nonneg_right (sv Z s N zp n).1 cp.le,
    mul_le_mul_of_nonneg_left r cp.le,mul_le_mul_of_nonneg_right u cp.le]

end
end Erdos708.IntegralBound.Root
