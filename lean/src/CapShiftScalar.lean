import CapShift

/-!
Only the scalar comparison for the complete initial segment of primes
is required. Missing primes can be removed by expanding the compensating
power of two in nonnegative valuation layers.
-/
namespace Erdos708.IntegralBound.CapShift
open Finset
open scoped Classical

/-- Shifted scalar bound from Appendix A, expressed with the strict cutoff r.
Here prob ps i is the product over primes p < r of 2^(-v_p(i)).
The source keeps exactly the integers with a prime factor at least r. -/
def Cutoff : Prop :=
  ∀ (s N r : Nat) (ps : List Nat), ps.Nodup →
    (∀ p, p ∈ ps ↔ Nat.Prime p ∧ p < r) →
    (∑ i ∈ Ioc 0 N, mask (large r) (prob ps) i) ≤
      ∑ i ∈ Ioc s (s+N), prob ps i

theorem moves_scale {s M d : Nat} {P : Nat → Prop} {g : Nat → ℚ}
    (h : Moves s M d P g) (c : ℚ) (hc : 0 ≤ c) :
    Moves s M d P (fun i => g i * c) := by
  have pay := mul_le_mul_of_nonneg_right h hc
  unfold Moves tally mask at *
  rw [sum_mul,sum_mul] at pay
  simpa only [ite_mul, zero_mul] using pay

theorem remove_bases (s M r : Nat) (ps us : List Nat)
    (nd : us.Nodup) (pr : ∀ p ∈ us, Nat.Prime p ∧ p < r)
    (all : AllMoves s M r (prob (ps ++ us)))
    (d : Nat) (hd : 0 < d) (P : Nat → Prop) (out : Outside P r d)
    (cop : ∀ p ∈ us, ¬ p ∣ d) :
    Moves s M d P (prob ps) := by
  induction us generalizing ps d with
  | nil =>
    rw [List.append_nil] at all
    exact all d hd P out
  | cons p us ih =>
    obtain ⟨miss,nd'⟩ := List.nodup_cons.mp nd
    obtain ⟨pp,lt⟩ := pr p List.mem_cons_self
    have tail := fun q hq => pr q (List.mem_cons_of_mem p hq)
    have ct := fun q hq => cop q (List.mem_cons_of_mem p hq)
    have h : AllMoves s M r (prob ((ps ++ [p]) ++ us)) := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using all
    have prefixmove := ih (ps ++ [p]) nd' tail h
    let F := fun i (j : Nat) => prob (ps ++ [p]) i * 2^j
    have eq : prob ps = fun i => F i (i.factorization p) := by
      funext i
      simp only [F, prob, List.map_append, List.prod_append, List.map_cons, List.map_nil,
        List.prod_cons, List.prod_nil, mul_one, mul_assoc, ← mul_pow]
      norm_num
    rw [eq]
    apply move_levels pp (pp.coprime_iff_not_dvd.mpr (cop p List.mem_cons_self)).symm F
    · simpa only [F,pow_zero,mul_one] using prefixmove d hd out ct
    · intro j
      have oc : Outside P r (d*p^(j+1)) := by
        intro i hi
        obtain ⟨q,pq,rq,dq,nq⟩ := out i hi
        refine ⟨q,pq,rq,dq,?_⟩
        intro div
        have qp := (Nat.prime_dvd_prime_iff_eq pq pp).mp
          (pq.dvd_of_dvd_pow ((pq.dvd_mul.mp div).resolve_left nq))
        omega
      have cc : ∀ q ∈ us, ¬ q ∣ d*p^(j+1) := by
        intro q hq div
        have pq := (tail q hq).1
        have qp := (Nat.prime_dvd_prime_iff_eq pq pp).mp
          (pq.dvd_of_dvd_pow ((pq.dvd_mul.mp div).resolve_left (ct q hq)))
        exact miss (qp ▸ hq)
      have low := prefixmove _ (Nat.mul_pos hd (pow_pos pp.pos _)) oc cc
      have nn : (0 : ℚ) ≤ 2^(j+1) - 2^j := by rw [pow_succ]; linarith [show (0:ℚ) ≤ 2^j by positivity]
      simpa only [F, mul_sub] using moves_scale low _ nn

theorem scalar_of_cutoff (h : Cutoff) : Scalar := by
  intro s N r ps nd pr
  let us := ((range r).filter (fun p => Nat.Prime p ∧ p ∉ ps)).toList
  have mem (p : Nat) : p ∈ us ↔ p < r ∧ Nat.Prime p ∧ p ∉ ps := by
    simp [us]
  have full : ∀ p, p ∈ ps ++ us ↔ Nat.Prime p ∧ p < r := by
    intro p
    rw [List.mem_append, mem p]
    by_cases hp : p ∈ ps
    · exact iff_of_true (.inl hp) (pr p hp)
    · simp [hp, and_comm]
  have un : us.Nodup := nodup_toList _
  have unique : (ps ++ us).Nodup := List.nodup_append.mpr
    ⟨nd,un,fun _ hp q hq eq => (mem q |>.mp hq).2.2 (eq ▸ hp)⟩
  have all := prob_all_of s N r (ps ++ us) (fun a m => h a m r _ unique full)
  have tp : ∀ q ∈ us, Nat.Prime q ∧ q < r :=
    fun q hq => (full q).mp (List.mem_append_right ps hq)
  have out : Outside (large r) r 1 := by
    intro i hi
    obtain ⟨q,pq,ge,dq⟩ := hi
    exact ⟨q,pq,ge,dq,pq.not_dvd_one⟩
  have a := remove_bases s N r ps us un tp all 1 (by decide) _ out
    (fun p hp => (tp p hp).1.not_dvd_one)
  simpa only [Moves, tally_one, zero_add] using a

theorem capped_of_cutoff (h : Cutoff) : CappedGap :=
  capped_of_scalar (scalar_of_cutoff h)

#print axioms capped_of_cutoff
end Erdos708.IntegralBound.CapShift
