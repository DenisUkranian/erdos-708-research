import CapShiftTally

/-! From a scalar comparison to arbitrary nonnegative tests of the retained
layers. The layer expansion is recursive, so no enumeration of outcomes
or of their least common multiples is required. -/
namespace Erdos708.IntegralBound.CapShift
open Finset
open scoped Classical

/-- A source test witnessed by a prime outside the denominator. -/
def Outside (P : Nat → Prop) (r d : Nat) : Prop :=
  ∀ i, P i → ∃ q, Nat.Prime q ∧ r ≤ q ∧ q ∣ i ∧ ¬ q ∣ d

def Moves (s M d : Nat) (P : Nat → Prop) (g : Nat → ℚ) : Prop :=
  tally 0 M d (mask P g) ≤ tally s M d g

def AllMoves (s M r : Nat) (g : Nat → ℚ) : Prop :=
  ∀ d, 0 < d → ∀ P, Outside P r d → Moves s M d P g

theorem prob_all_of (s M r : Nat) (ps : List Nat)
    (h : ∀ a N, (∑ i ∈ Ioc 0 N, mask (large r) (prob ps) i) ≤
      ∑ i ∈ Ioc a (a+N), prob ps i) : AllMoves s M r (prob ps) := by
  intro d hd P out
  unfold Moves
  rw [quotient_source _ _ hd]
  refine le_trans ?_ (quotient_lower _ _ _ hd _ (prob_nn ps))
  have low := mul_le_mul_of_nonneg_left (h (s/d) (M/d)) (prob_nn ps d)
  rw [mul_sum, mul_sum] at low
  refine le_trans ?_ (le_trans low ?_)
  · apply sum_le_sum
    intro i hi
    have lo := (mem_Ioc.mp hi).1
    unfold mask
    split
    · next hpi =>
      obtain ⟨q,pq,hq,div,ndiv⟩ := out _ hpi
      have hl : large r i := ⟨q,pq,hq,(pq.dvd_mul.mp div).resolve_left ndiv⟩
      rw [if_pos hl, prob_mul _ _ _ hd lo]
    · split
      · exact mul_nonneg (prob_nn _ _) (prob_nn _ _)
      · simp
  · apply sum_le_sum
    intro i hi
    rw [prob_mul _ _ _ hd ((Nat.zero_le _).trans_lt (mem_Ioc.mp hi).1)]

theorem prob_all (h : Scalar) (s M r : Nat) (ps : List Nat) (nd : ps.Nodup)
    (hp : ∀ p ∈ ps, Nat.Prime p ∧ p < r) : AllMoves s M r (prob ps) :=
  prob_all_of s M r ps (fun a N => h a N r ps nd hp)

theorem move_levels {s M d p : Nat} {P : Nat → Prop}
    (pp : Nat.Prime p) (cp : d.Coprime p) (f : Nat → Nat → ℚ)
    (base : Moves s M d P (fun i => f i 0))
    (step : ∀ j, Moves s M (d*p^(j+1)) P (fun i => f i (j+1) - f i j)) :
    Moves s M d P (fun i => f i (i.factorization p)) := by
  let F := fun i j => if P i then f i j else 0
  change tally 0 M d (fun i => F i (i.factorization p)) ≤ _
  rw [tally_levels _ _ _ _ (s+M) (by omega) pp cp F,
      tally_levels _ _ _ _ (s+M) le_rfl pp cp f]
  apply add_le_add base
  apply sum_le_sum
  intro j _
  have eq : (fun i => F i (j+1) - F i j) = mask P (fun i => f i (j+1) - f i j) := by
    funext i
    simp only [F, mask]
    split <;> simp
  rw [eq]
  exact step j

private theorem coin_mul (D : Int) (w n : Nat) (f : Int → ℚ) (a : ℚ) :
    coin D w n (fun s => a * f s) = fun s => a * coin D w n f s := by
  induction n with
  | zero => rfl
  | succ n ih => funext t; simp only [coin, ih]; ring

theorem avg_mul (D : Int) (z : Nat → Nat) (x : Nat) (ps : List Nat) (f : Int → ℚ) (a : ℚ) :
    avg D z x ps (fun s => a * f s) = a * avg D z x ps f := by
  induction ps generalizing f with
  | nil => rfl
  | cons p ps ih => rw [avg, coin_mul, ih, avg]

/-- Unnormalized sum over the outcomes of one block. -/
def countPay (D : Int) (w n : Nat) (f : Int → ℚ) (t : Int) :=
  (2 : ℚ)^n * coin D w n f t

theorem countPay_increasing (D : Int) (w n : Nat) (f : Int → ℚ)
    (hf : ∀ t, 0 ≤ f t) (t : Int) :
    countPay D w n f t ≤ countPay D w (n+1) f t := by
  let u := t + (block D w (n+1) - block D w n)
  have nn := coin_mono D w n hf u
  rw [coin_const] at nn
  unfold countPay
  rw [pow_succ,coin]
  have := mul_nonneg (show (0:ℚ) ≤ 2^n by positivity) nn
  dsimp only [u] at this
  linarith

theorem distribute_aux (s M r : Nat) (D : Int) (z : Nat → Nat)
    (ps : List Nat) (nd : ps.Nodup) (hp : ∀ p ∈ ps, Nat.Prime p ∧ p < r)
    (b : Nat → ℚ) (h : AllMoves s M r (fun i => b i * prob ps i))
    (f : Int → ℚ) (hf : ∀ t, 0 ≤ f t)
    (d : Nat) (hd : 0 < d) (P : Nat → Prop) (out : Outside P r d)
    (cop : ∀ p ∈ ps, ¬ p ∣ d) :
    Moves s M d P (fun i => b i * avg D z i ps f) := by
  induction ps generalizing b f d with
  | nil =>
    have low := mul_le_mul_of_nonneg_right (h d hd P out) (hf 0)
    unfold Moves tally mask at *
    simp only [prob, List.map_nil, List.prod_nil, mul_one, avg] at low ⊢
    rw [sum_mul,sum_mul] at low
    simpa only [ite_mul, zero_mul] using low
  | cons p ps ih =>
    obtain ⟨pr,lt⟩ := hp p List.mem_cons_self
    obtain ⟨miss,nd'⟩ := List.nodup_cons.mp nd
    let b' := fun i : Nat => b i * (1/2 : ℚ)^(i.factorization p)
    have hb : AllMoves s M r (fun i => b' i * prob ps i) := by
      simp only [b', mul_assoc]
      exact h
    have tpr := fun q hq => hp q (List.mem_cons_of_mem p hq)
    have tcop := fun q hq => cop q (List.mem_cons_of_mem p hq)
    let F := fun i n => b' i * avg D z i ps (countPay D (z p) n f)
    have eq : (fun i => b i * avg D z i (p::ps) f) =
        fun i => F i (i.factorization p) := by
      funext i
      dsimp only [F, b']
      unfold countPay
      rw [avg, avg_mul, ← mul_assoc, mul_assoc (b i), ← mul_pow]
      norm_num
    rw [eq]
    apply move_levels pr (pr.coprime_iff_not_dvd.mpr (cop p List.mem_cons_self)).symm F
    · have ez : countPay D (z p) 0 f = f := by funext i; simp [countPay,coin]
      simp only [F, ez]
      exact ih nd' tpr b' hb f hf d hd out tcop
    · intro j
      let g := fun t => countPay D (z p) (j+1) f t - countPay D (z p) j f t
      have hg : ∀ t, 0 ≤ g t := fun t => sub_nonneg.mpr (countPay_increasing _ _ _ _ hf t)
      have hcop : ∀ q ∈ ps, ¬ q ∣ d*p^(j+1) := by
        intro q hq hdiv
        have hq' := (tpr q hq).1
        have qa := hq'.dvd_of_dvd_pow ((hq'.dvd_mul.mp hdiv).resolve_left (tcop q hq))
        have qp := (Nat.prime_dvd_prime_iff_eq hq' pr).mp qa
        exact miss (qp ▸ hq)
      have outside : Outside P r (d*p^(j+1)) := by
        intro i hi
        obtain ⟨q,hq,rq,qi,qd⟩ := out i hi
        refine ⟨q,hq,rq,qi,?_⟩
        intro div
        have qp := hq.dvd_of_dvd_pow ((hq.dvd_mul.mp div).resolve_left qd)
        have := (Nat.prime_dvd_prime_iff_eq hq pr).mp qp
        omega
      have hl := ih nd' tpr b' hb g hg _ (Nat.mul_pos hd (pow_pos pr.pos _)) outside hcop
      simpa only [g, F, avg_sub, mul_sub] using hl

theorem distribute (h : Scalar) (s M r : Nat) (D : Int) (z : Nat → Nat)
    (ps : List Nat) (nd : ps.Nodup) (hp : ∀ p ∈ ps, Nat.Prime p ∧ p < r)
    (f : Int → ℚ) (hf : ∀ t, 0 ≤ f t)
    (d : Nat) (hd : 0 < d) (P : Nat → Prop) (out : Outside P r d)
    (cop : ∀ p ∈ ps, ¬ p ∣ d) :
    Moves s M d P (fun i => avg D z i ps f) := by
  have H : AllMoves s M r (fun i => 1 * prob ps i) := by
    simp only [one_mul]
    exact prob_all h s M r ps nd hp
  simpa only [one_mul] using distribute_aux s M r D z ps nd hp (fun _ => 1) H f hf d hd P out cop

end Erdos708.IntegralBound.CapShift
