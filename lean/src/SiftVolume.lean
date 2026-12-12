import SiftMain
namespace Erdos708.IntegralBound.Root
open Finset Filter Real
noncomputable section
open scoped Classical

def SieveRange (L : ℕ) := ∀ z s N : ℕ, 1 ≤ z → z^L ≤ N →
  (N:ℝ)*volume z/2 ≤ (sift z s N).card ∧ ((sift z s N).card:ℝ) ≤ 2*N*volume z

theorem sieve_range : ∃ L : ℕ, 1 ≤ L ∧ SieveRange L := by
  obtain ⟨A,a,h⟩ := uniform_error
  obtain ⟨L,l⟩ := exists_nat_gt (2*A)
  have b : (1:ℝ) ≤ L := by linarith
  refine ⟨L,by exact_mod_cast b,?_⟩
  intro z s N hz n
  by_cases e : z = 1
  · subst z
    have eq : Nat.primesLE 1 = ∅ := by
      ext p
      simp only [Nat.mem_primesLE,notMem_empty,iff_false]
      exact fun ⟨m,hp⟩ => (by have := hp.two_le; omega)
    simp [sift,avoids,eq,volume]
    linarith
  have r := abs_le.mp (h z (by omega) L s N (by exact_mod_cast b) n)
  have u : A/(L:ℝ)^10 ≤ 1/2 := by
    rw [div_le_iff₀ (by positivity)]
    linarith [le_self_pow₀ b (by decide : (10:ℕ) ≠ 0)]
  have v := mul_le_mul_of_nonneg_right u (mul_nonneg (Nat.cast_nonneg (α := ℝ) N) (vol_pos z).le)
  unfold errorCap at r
  constructor <;> linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) N) (vol_pos z).le]

def recSum (t z : ℕ) := ∑ x ∈ sift t 0 z, 1/(x:ℝ)

theorem rec_lower (t z : ℕ) : volume t * recSum 0 z ≤ recSum t z := by
  induction t with
  | zero => simp [volume]
  | succ t ih =>
    by_cases pr : (t+1).Prime
    · have split : sift (t+1) 0 z = (sift t 0 z).filter fun x => ¬ (t+1) ∣ x := by
        ext x
        simp [sift,avoids,Nat.primesLE_succ,pr,and_comm,and_left_comm]
      have eq := sum_filter_add_sum_filter_not (sift t 0 z) (fun x => (t+1) ∣ x) (fun x => 1/(x:ℝ))
      rw [← split,sift_mul _ _ _ _ pr (by omega),sum_image (by
        intro i _ j _ e
        exact Nat.eq_of_mul_eq_mul_right pr.pos e)] at eq
      simp only [Nat.zero_div,zero_add,lengthQ,tsub_zero,Nat.cast_mul] at eq
      have sub : sift t 0 (z/(t+1)) ⊆ sift t 0 z := by
        intro x m
        simp only [sift,mem_filter,mem_Ioc,zero_add] at *
        exact ⟨⟨m.1.1,m.1.2.trans (Nat.div_le_self _ _)⟩,m.2⟩
      have l := sum_le_sum_of_subset_of_nonneg (f := fun x : ℕ => 1/(x:ℝ)) sub (fun _ _ _ => by positivity)
      have o : (1:ℝ)/↑(t+1:ℕ) ≤ 1 := div_le_self (by norm_num) (by exact_mod_cast (Nat.succ_pos t))
      have u := mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr o)
      rw [vol_step t pr]
      unfold recSum at *
      simp only [one_div,mul_inv_rev,← Finset.mul_sum] at eq l u ⊢
      linarith [mul_le_mul_of_nonneg_left l (by positivity : 0 ≤ (↑(t+1:ℕ):ℝ)⁻¹)]
    · simpa [volume,recSum,sift,avoids,Nat.primesLE_succ,pr] using ih



theorem rec_log (z : ℕ) : log ((z:ℝ)+1) ≤ recSum 0 z := by
  have eq (n : ℕ) : sift 0 0 n = Ioc 0 n := by simp [sift,avoids]
  unfold recSum
  simp only [eq]
  induction z with
  | zero => simp
  | succ z ih =>
    rw [sum_Ioc_succ_top (Nat.zero_le z),Nat.cast_succ]
    have a : 0 < (z:ℝ)+1 := by positivity
    have b := log_le_sub_one_of_pos (show 0 < ((z:ℝ)+1+1)/(z+1) by positivity)
    rw [log_div (by positivity) a.ne',add_div,div_self a.ne'] at b
    linarith

theorem vol_log (z : ℕ) (hz : 1 ≤ z) : volume z * log z ≤ 1 := by
  have sub : sift z 0 z ⊆ {1} := by
    intro x h
    obtain ⟨l,u⟩ := mem_filter.mp h
    obtain ⟨a,b⟩ := mem_Ioc.mp l
    rw [zero_add] at b
    rw [mem_singleton]
    by_contra ne
    obtain ⟨p,hp,d⟩ := Nat.exists_prime_and_dvd ne
    exact u p (Nat.mem_primesLE.mpr ⟨(Nat.le_of_dvd a d).trans b,hp⟩) d
  have t := sum_le_sum_of_subset_of_nonneg (f := fun x : ℕ => 1/(x:ℝ)) sub (fun _ _ _ => by positivity)
  refine (mul_le_mul_of_nonneg_left ((log_le_log (by positivity) (by linarith : (z:ℝ) ≤ z+1)).trans
    (rec_log z)) (vol_pos z).le).trans ((rec_lower z z).trans ?_)
  simpa [recSum] using t

end
end Erdos708.IntegralBound.Root
