import CapShiftDistribution
import CapShiftEdges

/-! A comparison at a fixed ordered pair of prime-power layers.
The predicate P records the presence of an earlier (larger) base.
A contribution absent from the lower estimate is charged only on the
target side, by monotonicity of the first full increment. -/
namespace Erdos708.IntegralBound.CapShift
open Finset
open scoped Classical

theorem compare_levels (s M d p : Nat) (pp : Nat.Prime p) (cp : d.Coprime p)
    (f g : Nat → Nat → ℚ)
    (base : tally 0 M d (fun i => f i 0) ≤ tally s M d (fun i => g i 0))
    (step : ∀ j, tally 0 M (d*p^(j+1)) (fun i => f i (j+1) - f i j) ≤
      tally s M (d*p^(j+1)) (fun i => g i (j+1) - g i j)) :
    tally 0 M d (fun i => f i (i.factorization p)) ≤
      tally s M d (fun i => g i (i.factorization p)) := by
  rw [tally_levels 0 M d p (s+M) (by omega) pp cp f, tally_levels _ _ _ _ _ le_rfl pp cp g]
  exact add_le_add base (sum_le_sum fun j _ => step j)

theorem cross (scalar : Scalar) (s M : Nat) (D : Int) (z : Nat → Nat)
    (ps : List Nat) (nd : ps.Nodup) (pr : ∀ p ∈ ps, Nat.Prime p)
    (ord : ps.Pairwise (· > ·)) (f : Int → ℚ) (hf : Monotone f) (h0 : 0 ≤ f 0)
    (d : Nat) (hd : 0 < d) (cop : ∀ p ∈ ps, ¬ p ∣ d)
    (P : Nat → Prop) (out : ∀ p ∈ ps, Outside P (p+1) d) :
    tally 0 M d (fun i => if P i then avg D z i ps f else drop D z i ps f) ≤
      tally s M d (fun i => avg D z i ps f) := by
  induction ps generalizing P with
  | nil =>
    simp only [avg, drop, ite_self]
    exact constant_transfer s M d hd _ h0
  | cons p ps ih =>
    have pp := pr p List.mem_cons_self
    have pd := cop p List.mem_cons_self
    obtain ⟨_,nd'⟩ := List.nodup_cons.mp nd
    obtain ⟨lt,ord'⟩ := List.pairwise_cons.mp ord
    have pr' := fun q hq => pr q (List.mem_cons_of_mem p hq)
    have cop' := fun q hq => cop q (List.mem_cons_of_mem p hq)
    let F := fun i j => avg D z i ps (coin D (z p) j f)
    let G := fun i j => if P i then F i j else
      if p ∣ i then avg D z i ps f else drop D z i ps f
    apply compare_levels s M d p pp (pp.coprime_iff_not_dvd.mpr pd).symm G F
    · let P' := fun i => P i ∨ p ∣ i
      have out' : ∀ q ∈ ps, Outside P' (q+1) d := by
        intro q hq i hi
        rcases hi with hi|hi
        · exact out q (List.mem_cons_of_mem p hq) i hi
        · exact ⟨p, pp, lt q hq, hi, pd⟩
      have e : (fun i => G i 0) =
          fun i => @ite ℚ (P' i) (Classical.propDecidable _) (avg D z i ps f) (drop D z i ps f) := by
        funext i
        by_cases h : P i <;> simp [h, G, F, P', coin]
      rw [e]
      exact ih nd' pr' ord' cop' P' out'
    · intro j
      let g := fun t => coin D (z p) (j+1) f t - coin D (z p) j f t
      have hg : ∀ t, 0 ≤ g t := fun t => sub_nonneg.mpr (coin_inc D _ hf j t)
      have op : Outside P p (d*p^(j+1)) := by
        intro i hi
        obtain ⟨q,pq,lq,dq,nq⟩ := out p List.mem_cons_self i hi
        refine ⟨q,pq,by omega,dq,?_⟩
        intro div
        have qp := pq.dvd_of_dvd_pow ((pq.dvd_mul.mp div).resolve_left nq)
        have eq := (Nat.prime_dvd_prime_iff_eq pq pp).mp qp
        omega
      have cc : ∀ q ∈ ps, ¬ q ∣ d*p^(j+1) := by
        intro q hq div
        have qp := (pr' q hq).dvd_of_dvd_pow
          (((pr' q hq).dvd_mul.mp div).resolve_left (cop' q hq))
        exact (lt q hq).ne ((Nat.prime_dvd_prime_iff_eq (pr' q hq) pp).mp qp)
      have mov := distribute scalar s M p D z ps nd'
        (fun q hq => ⟨pr' q hq, lt q hq⟩) g hg _ (Nat.mul_pos hd (pow_pos pp.pos _)) P op cc
      have source : (fun i => G i (j+1) - G i j) = mask P (fun i => avg D z i ps g) := by
        funext i
        by_cases h : P i <;> simp [G, F, g, mask, h, avg_sub]
      rw [source]
      simpa only [Moves, F, g, avg_sub] using mov

end Erdos708.IntegralBound.CapShift
