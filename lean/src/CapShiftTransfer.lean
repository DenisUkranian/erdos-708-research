import CapShiftCross

namespace Erdos708.IntegralBound.CapShift
open Finset
open scoped Classical

theorem drop_sub (D : Int) (z : Nat → Nat) (x : Nat) (ps : List Nat) (f g : Int → ℚ) :
    drop D z x ps (fun s => f s - g s) = drop D z x ps f - drop D z x ps g := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    by_cases h : p ∣ x <;> simp [drop, h, avg_sub, ih]

/-- Successive full increments are differences of two translated hinges. -/
theorem delta_rising (D v w : Int) (le : v ≤ w) :
    Monotone (fun t => inc D w t - inc D v t) ∧ 0 ≤ inc D w 0 - inc D v 0 := by
  constructor
  · intro a b ab
    have e : incr D w a - incr D v a ≤ incr D w b - incr D v b := by
      unfold incr hinge
      omega
    dsimp only [inc]
    exact_mod_cast e
  · have e : 0 ≤ incr D w 0 - incr D v 0 := by unfold incr hinge; omega
    unfold inc
    exact_mod_cast e

theorem first_layer (h : Scalar) (s M : Nat) (D : Int) (z : Nat → Nat)
    (hd : 0 ≤ D) (ps : List Nat) (nd : ps.Nodup) (pr : ∀ q ∈ ps, Nat.Prime q)
    (ord : ps.Pairwise (· > ·)) (p : Nat) (pp : Nat.Prime p)
    (big : ∀ q ∈ ps, q < p) (P : Nat → Prop)
    (out : ∀ i, P i → ∃ q, Nat.Prime q ∧ p < q ∧ q ∣ i) :
    tally 0 M 1 (fun i => if P i then avg D z i ps (inc D (weight D z i p))
      else drop D z i ps (inc D (weight D z i p))) ≤
    tally s M 1 (fun i => avg D z i ps (inc D (weight D z i p))) := by
  let v := fun n => inc D (block D (z p) n)
  let F := fun i j => avg D z i ps (v j)
  let G := fun i j => if P i then F i j else drop D z i ps (v j)
  apply compare_levels s M 1 p pp (by simp) G F
  · have vz : v 0 = fun _ => 0 := by funext t; simp [v, block, hd, inc, incr]
    have d0 (i : Nat) : drop D z i ps (v 0) = 0 := by
      simpa only [v, block, Int.natCast_zero, zero_mul, min_eq_right hd] using
        drop_zero D z i ps
    simp only [G, d0]
    simp only [F, vz, avg_const, ite_self]
    exact constant_transfer s M 1 (by decide) _ le_rfl
  · intro j
    let f := fun t => v (j+1) t - v j t
    have rise : Monotone f ∧ 0 ≤ f 0 := delta_rising D _ _ (block_mono D (z p) (Nat.le_succ j))
    have cop : ∀ q ∈ ps, ¬ q ∣ p^(j+1) := by
      intro q hq div
      exact (big q hq).ne ((Nat.prime_dvd_prime_iff_eq (pr q hq) pp).mp
        ((pr q hq).dvd_of_dvd_pow div))
    have outs : ∀ a ∈ ps, Outside P (a+1) (p^(j+1)) := by
      intro a ha i hi
      obtain ⟨q,pq,lq,dq⟩ := out i hi
      have al := big a ha
      refine ⟨q,pq,by omega,dq,?_⟩
      intro div
      exact lq.ne ((Nat.prime_dvd_prime_iff_eq pq pp).mp (pq.dvd_of_dvd_pow div)).symm
    have pay := cross h s M D z ps nd pr ord f rise.1 rise.2 _ (pow_pos pp.pos _) cop P outs
    have eq : (fun i => G i (j+1) - G i j) =
        fun i => if P i then avg D z i ps f else drop D z i ps f := by
      funext i
      by_cases hi : P i <;> simp [G, hi, F, f, avg_sub, drop_sub]
    rw [eq,one_mul]
    simpa only [f, F, avg_sub] using pay

/-- Delete the interaction of the top two present bases in the source.
The suffix gets a new external witness when the current base divides i. -/
theorem compare_sample (h : Scalar) (s M : Nat) (D : Int) (z : Nat → Nat)
    (hd : 0 ≤ D) (ps : List Nat) (nd : ps.Nodup) (pr : ∀ q ∈ ps, Nat.Prime q)
    (ord : ps.Pairwise (· > ·)) (P : Nat → Prop)
    (out : ∀ p ∈ ps, ∀ i, P i → ∃ q, Nat.Prime q ∧ p < q ∧ q ∣ i) :
    tally 0 M 1 (fun i => if P i then sample D z i ps else cut D z i ps) ≤
      tally s M 1 (fun i => sample D z i ps) := by
  induction ps generalizing P with
  | nil =>
    simp only [sample, cut, ite_self]
    exact constant_transfer s M 1 (by decide) _ le_rfl
  | cons p ps ih =>
    have pp := pr p List.mem_cons_self
    obtain ⟨_,nd'⟩ := List.nodup_cons.mp nd
    obtain ⟨big,ord'⟩ := List.pairwise_cons.mp ord
    have pr' := fun q hq => pr q (List.mem_cons_of_mem p hq)
    let P' := fun i => P i ∨ p ∣ i
    have out' : ∀ q ∈ ps, ∀ i, P' i → ∃ a, Nat.Prime a ∧ q < a ∧ a ∣ i := by
      intro q hq i hi
      rcases hi with hi | hi
      · exact out q (List.mem_cons_of_mem p hq) i hi
      · exact ⟨p,pp,big q hq,hi⟩
    have tail := ih nd' pr' ord' P' out'
    have head := first_layer h s M D z hd ps nd' pr' ord' p pp big P
      (out p List.mem_cons_self)
    have both := add_le_add head tail
    rw [← tally_add, ← tally_add] at both
    have eq : (fun i => if P i then sample D z i (p::ps) else cut D z i (p::ps)) =
        fun i => (if P i then avg D z i ps (inc D (weight D z i p))
          else drop D z i ps (inc D (weight D z i p))) +
          @ite ℚ (P' i) (Classical.propDecidable _) (sample D z i ps) (cut D z i ps) := by
      funext i
      by_cases hi : P i <;> simp [P', hi, sample, cut]
    rw [eq]
    exact both

#print axioms compare_sample
end Erdos708.IntegralBound.CapShift
