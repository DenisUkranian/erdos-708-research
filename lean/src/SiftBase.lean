import SiftBlocks

namespace Erdos708.IntegralBound.Root
open Finset Filter Real
noncomputable section

theorem vol_sqrt : ∀ᶠ z : ℕ in atTop, 2 ≤ z.sqrt ∧ z.sqrt < z ∧ volume z.sqrt ≤ 200 * volume z := by
  obtain ⟨B,h⟩ := eventually_atTop.mp harmonic_tail
  filter_upwards [eventually_ge_atTop (B*B),eventually_ge_atTop 40000] with z zb big
  let t := z.sqrt
  have two : 200 ≤ t := Nat.le_sqrt.mpr big
  have b : B ≤ t := Nat.le_sqrt.mpr zb
  have e := Nat.sqrt_le z
  change t*t ≤ z at e
  have gt : t < z := by nlinarith
  refine ⟨by exact (show 2 ≤ 200 by decide).trans two,gt,?_⟩
  let S := Nat.primesLE ((t+1)*(t+1)) \ Nat.primesLE (t+1)
  have sub : Nat.primesLE z \ Nat.primesLE t ⊆ insert (t+1) S := by
    intro p m
    obtain ⟨l,u⟩ := mem_sdiff.mp m
    obtain ⟨pz,pr⟩ := Nat.mem_primesLE.mp l
    have q : ¬ p ≤ t := fun a => u (Nat.mem_primesLE.mpr ⟨a,pr⟩)
    have tt : z < (t+1)*(t+1) := Nat.lt_succ_sqrt z
    by_cases a : p = t+1
    · exact mem_insert.mpr (Or.inl a)
    exact mem_insert.mpr (Or.inr (mem_sdiff.mpr ⟨Nat.mem_primesLE.mpr ⟨by omega,pr⟩,
      fun m => (by omega : ¬ p ≤ t+1) (Nat.mem_primesLE.mp m).1⟩))
  have out : t+1 ∉ S := fun m => (mem_sdiff.mp m).2
    (Nat.mem_primesLE.mpr ⟨le_rfl,(Nat.mem_primesLE.mp (mem_sdiff.mp m).1).2⟩)
  have l := sum_le_sum_of_subset_of_nonneg (f := fun p : ℕ => 1/(p:ℝ))
    sub (fun _ _ _ => by positivity)
  rw [sum_insert out] at l
  have a : (1:ℝ)/↑(t+1:ℕ) ≤ 1/200 :=
    one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast (show 200 ≤ t+1 by omega))
  have v := (vol_diff t z gt.le).trans
    (mul_le_mul_of_nonneg_left (l.trans (add_le_add a (h _ (b.trans (Nat.le_succ t))))) (vol_pos t).le)
  change volume t ≤ _
  linarith

theorem sift_anti (t z s N : ℕ) (h : t ≤ z) :
    (sift z s N).card ≤ (sift t s N).card := by
  classical
  apply card_le_card
  intro x m
  obtain ⟨i,l⟩ := mem_filter.mp m
  exact mem_filter.mpr ⟨i,fun p hp => l p (Nat.mem_primesLE.mpr
    ⟨(Nat.mem_primesLE.mp hp).1.trans h,(Nat.mem_primesLE.mp hp).2⟩)⟩

def errorCap (A : ℝ) (k z N : ℕ) := A / (k:ℝ)^10 * N * volume z

theorem small_k (A : ℝ) (k z s N : ℕ) (kp : 1 ≤ k) (b : 400 * (k:ℝ)^10 ≤ A)
    (vol : volume z.sqrt ≤ 200 * volume z)
    (ih : err z.sqrt s N ≤ errorCap A (2*k) z.sqrt N) :
    err z s N ≤ errorCap A k z N := by
  have y : 400 ≤ A/(k:ℝ)^10 := (le_div_iff₀ (by positivity)).mpr b
  have eq : A / ((2*k:ℕ):ℝ)^10 = (A / (k:ℝ)^10)/1024 := by
    push_cast
    rw [mul_pow]
    ring
  unfold err errorCap at *
  rw [eq] at ih
  have l := (abs_le.mp ih).2
  have u := mul_le_mul_of_nonneg_left vol (Nat.cast_nonneg (α := ℝ) N)
  have v := mul_le_mul_of_nonneg_left u (show 0 ≤ A / (k:ℝ)^10 by linarith)
  have w := mul_le_mul_of_nonneg_right y (mul_nonneg (Nat.cast_nonneg (α := ℝ) N) (vol_pos z).le)
  have a := Nat.cast_le (α := ℝ) |>.mpr (sift_anti _ _ s N (Nat.sqrt_le_self z))
  have c := Nat.cast_nonneg (α := ℝ) (sift z s N).card
  have d := mul_nonneg (Nat.cast_nonneg (α := ℝ) N) (vol_pos z).le
  apply abs_le.mpr
  constructor <;> linarith

theorem growth_constants :
    ∃ K : ℕ, 200 ≤ K ∧ ∀ k ≥ K, 10 * (k:ℝ)^10 ≤ (2:ℝ)^k := by
  have t := tendsto_pow_const_div_const_pow_of_one_lt 10 (by norm_num : (1:ℝ) < 2)
  obtain ⟨B,h⟩ := eventually_atTop.mp (t.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/10)))
  refine ⟨max B 200,by omega,?_⟩
  intro k hk
  have l : (k:ℝ)^10/2^k < 1/10 := h k (by omega)
  linarith [(div_lt_iff₀ (by positivity : (0:ℝ) < 2^k)).mp l]

end
end Erdos708.IntegralBound.Root
