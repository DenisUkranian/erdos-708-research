import StrictResult

/-!
# The layer comparison and the large-prime counting argument

Weights are in units of 1/D.  We use the recursive, exact rational
expectation of the underlying interval proof.  In particular, a layer
with zero weight still has its own independent coin.

The theorem `peel_comparison` treats the deletion of one layer in
Section 4 of the supplement.  Deleting a whole block of layers of the
largest prime would give a weaker statement.
-/
namespace Erdos708.IntegralBound.CapShift.Explicit

open Finset
open scoped Classical

/-- Delete the final layer of the largest present prime, where the
list of eligible primes is written in decreasing order. -/
def peel (D : ℤ) (z : ℕ → ℕ) (i : ℕ) : List ℕ → (ℤ → ℚ) → ℚ
  | [], f => f 0
  | p :: ps, f =>
    if p ∣ i then avg D z i ps (coin D (z p) (i.factorization p - 1) f)
    else peel D z i ps f

private theorem avg_strip {e i : ℕ} (he : 0 < e) (hi : 0 < i)
    (D : ℤ) (z : ℕ → ℕ) (ps : List ℕ) (cop : ∀ p ∈ ps, ¬ p ∣ e) (f : ℤ → ℚ) :
    avg D z (e*i) ps f = avg D z i ps f := by
  induction ps generalizing f with
  | nil => rfl
  | cons p ps ih =>
      have fact : (e*i).factorization p = i.factorization p := by
        rw [Nat.factorization_mul he.ne' hi.ne', Finsupp.add_apply,
          Nat.factorization_eq_zero_of_not_dvd (cop p List.mem_cons_self), zero_add]
      rw [avg, avg, fact]
      exact ih (fun q hq => cop q (List.mem_cons_of_mem p hq)) _

/-- Compare the contribution of one increment on multiples of e.
Passing to the quotient allows a witness prime to divide e, provided
one copy still occurs in the quotient. -/
private theorem move_layer (scalar : Scalar) (s M r e : ℕ) (he : 0 < e)
    (D : ℤ) (z : ℕ → ℕ) (ps : List ℕ) (nd : ps.Nodup)
    (hp : ∀ q ∈ ps, Nat.Prime q ∧ q < r) (cop : ∀ q ∈ ps, ¬ q ∣ e)
    (f : ℤ → ℚ) (hf : ∀ t, 0 ≤ f t)
    (P : ℕ → Prop) (out : ∀ i, P i → large r i)
    (a : ℕ → ℚ)
    (ha : ∀ i, 0 < i → a (e*i) = if P i then avg D z (e*i) ps f else 0) :
    tally 0 M e a ≤ tally s M e (fun i => avg D z i ps f) := by
  have w : Outside P r 1 := by
    intro i hi
    obtain ⟨q,hq,hr,hd⟩ := out i hi
    exact ⟨q,hq,hr,hd,hq.not_dvd_one⟩
  have step := distribute scalar (s/e) (M/e) r D z ps nd hp f hf 1
    (by decide) P w (fun q hq => (hp q hq).1.not_dvd_one)
  unfold Moves at step
  rw [tally_one, tally_one, zero_add] at step
  rw [quotient_source _ _ he]
  refine le_trans ?_ (quotient_lower _ _ _ he _ (fun i => avg_nonneg D z i ps hf))
  refine le_trans (le_trans ?_ step) ?_
  · apply le_of_eq
    apply sum_congr rfl
    intro i hi
    have hi' := (mem_Ioc.mp hi).1
    rw [ha i hi', avg_strip he hi' D z ps cop f]
    rfl
  · apply le_of_eq
    apply sum_congr rfl
    intro i hi
    have hi' : 0 < i := (Nat.zero_le _).trans_lt (mem_Ioc.mp hi).1
    exact (avg_strip he hi' D z ps cop f).symm

/-- The more general induction statement retains *all* layers on rows
with an external witness above every prime in ps. -/
theorem peel_with_witness (scalar : Scalar) (s M : ℕ) (D : ℤ) (z : ℕ → ℕ)
    (ps : List ℕ) (nd : ps.Nodup) (pr : ∀ p ∈ ps, Nat.Prime p)
    (ord : ps.Pairwise (· > ·)) (f : ℤ → ℚ) (hf : Monotone f) (h0 : 0 ≤ f 0)
    (P : ℕ → Prop) (out : ∀ p ∈ ps, ∀ i, P i → large (p+1) i) :
    tally 0 M 1 (fun i => if P i then avg D z i ps f else peel D z i ps f) ≤
      tally s M 1 (fun i => avg D z i ps f) := by
  induction ps generalizing P with
  | nil =>
    simp only [avg, peel, ite_self]
    exact constant_transfer s M 1 (by decide) _ h0
  | cons p ps ih =>
    have pp := pr p List.mem_cons_self
    obtain ⟨_,nd'⟩ := List.nodup_cons.mp nd
    obtain ⟨lt,ord'⟩ := List.pairwise_cons.mp ord
    have pr' := fun q hq => pr q (List.mem_cons_of_mem p hq)
    let F := fun i j => avg D z i ps (coin D (z p) j f)
    let G := fun (i j : ℕ) => if P i then F i j else
      if p ∣ i then F i (min j (i.factorization p - 1)) else peel D z i ps f
    have goalEq : (fun i => if P i then avg D z i (p::ps) f else peel D z i (p::ps) f) =
        fun i => G i (i.factorization p) := by
      funext i
      simp only [G, F, avg, peel, min_eq_right (Nat.sub_le (i.factorization p) 1)]
    rw [goalEq]
    apply compare_levels s M 1 p pp (by simp) G F
    · let P' := fun i => P i ∨ p ∣ i
      have out' : ∀ q ∈ ps, ∀ i, P' i → large (q+1) i := by
        intro q hq i hi
        rcases hi with hi|hi
        · exact out q (List.mem_cons_of_mem p hq) i hi
        · exact ⟨p, pp, lt q hq, hi⟩
      have eq : (fun i => G i 0) =
          fun i => @ite ℚ (P' i) (Classical.propDecidable _)
            (avg D z i ps f) (peel D z i ps f) := by
        funext i
        by_cases h : P i <;> simp [h, G, F, P', coin]
      rw [eq]
      exact ih nd' pr' ord' P' out'
    · intro j
      let e := p^(j+1)
      have he : 0 < e := pow_pos pp.pos _
      let g := fun t => coin D (z p) (j+1) f t - coin D (z p) j f t
      have hg : ∀ t, 0 ≤ g t := fun t => sub_nonneg.mpr (coin_inc D _ hf j t)
      let Q := fun i => P (e*i) ∨ p ∣ i
      have outQ : ∀ i, Q i → large p i := by
        intro i hi
        rcases hi with hi|hi
        · obtain ⟨q,hq,gt,div⟩ := out p List.mem_cons_self (e*i) hi
          refine ⟨q,hq,by omega,(hq.dvd_mul.mp div).resolve_left ?_⟩
          intro h
          have hqp := (Nat.prime_dvd_prime_iff_eq hq pp).mp (hq.dvd_of_dvd_pow h)
          omega
        · exact ⟨p,pp,le_rfl,hi⟩
      have cop : ∀ q ∈ ps, ¬ q ∣ e := by
        intro q hq h
        exact (lt q hq).ne ((Nat.prime_dvd_prime_iff_eq (pr' q hq) pp).mp
          ((pr' q hq).dvd_of_dvd_pow h))
      have eq : (fun i => F i (j+1) - F i j) = fun i => avg D z i ps g := by
        funext i
        simp only [g, F, avg_sub]
      rw [eq, one_mul]
      apply move_layer scalar s M p e he D z ps nd'
        (fun q hq => ⟨pr' q hq,lt q hq⟩) cop g hg Q outQ
      intro i hi
      have hd : p ∣ e*i := dvd_mul_of_dvd_left (dvd_pow_self _ (by omega : j+1 ≠ 0)) _
      have value : (e*i).factorization p = j+1+i.factorization p := by
        rw [Nat.factorization_mul he.ne' hi.ne', Finsupp.add_apply]
        simp [e, Nat.Prime.factorization_pow pp]
      by_cases hP : P (e*i)
      · simp [G, Q, hP, F, g, avg_sub]
      by_cases hp : p ∣ i
      · have hp' : 1 ≤ i.factorization p := by
          rw [← pp.pow_dvd_iff_le_factorization hi.ne', pow_one]
          exact hp
        have h1 : min (j+1) ((e*i).factorization p - 1) = j+1 := by omega
        have h2 : min j ((e*i).factorization p - 1) = j := by omega
        simp only [G, Q, if_neg hP, if_pos hd, if_pos (Or.inr hp : P (e*i) ∨ p ∣ i),
          h1, h2, F, g, avg_sub]
      · have hp' := Nat.factorization_eq_zero_of_not_dvd hp
        have h1 : min (j+1) ((e*i).factorization p - 1) = j := by omega
        have h2 : min j ((e*i).factorization p - 1) = j := by omega
        simp [G, Q, hP, hd, hp, h1, h2]

/-- Lemma 4 in the units of the scaled dual prices. -/
theorem peel_comparison (scalar : Scalar) (s M : ℕ) (D : ℤ) (z : ℕ → ℕ)
    (ps : List ℕ) (nd : ps.Nodup) (pr : ∀ p ∈ ps, Nat.Prime p)
    (ord : ps.Pairwise (· > ·)) (f : ℤ → ℚ) (hf : Monotone f) (h0 : 0 ≤ f 0) :
    (∑ i ∈ Ioc 0 M, peel D z i ps f) ≤
      ∑ i ∈ Ioc s (s+M), avg D z i ps f := by
  have h := peel_with_witness scalar s M D z ps nd pr ord f hf h0
    (fun _ => False) (fun _ _ _ h => h.elim)
  simpa only [tally_one, zero_add, if_false] using h


/-- Truncated payoff, expressed in units of the common denominator D. -/
def clip (E ε : ℤ) (v : ℤ) : ℚ := (min E (hinge ε v) : ℤ)

theorem clip_mono (E ε : ℤ) : Monotone (clip E ε) := by
  intro a b hab
  unfold clip
  exact_mod_cast (show min E (hinge ε a) ≤ min E (hinge ε b) by unfold hinge; omega)

theorem clip_nonneg {E : ℤ} (he : 0 ≤ E) (ε t : ℤ) : 0 ≤ clip E ε t := by
  unfold clip
  exact_mod_cast (show 0 ≤ min E (hinge ε t) by unfold hinge; omega)

private theorem clip_complements {E ε v a : ℤ} (he : 0 ≤ E) (ha : a ≤ E) (hv : 2*ε+a ≤ v) (t : ℤ) :
    (a : ℚ) ≤ clip E ε t + clip E ε (v-t) := by
  unfold clip
  exact_mod_cast (show a ≤ min E (hinge ε t) + min E (hinge ε (v-t)) by
    unfold hinge
    omega)

/-- Equation (11), with the exact uniform average of independent layer coins. -/
theorem symmetry {D : ℤ} (hd : 0 ≤ D) (z : ℕ → ℕ) (x : ℕ) (ps : List ℕ)
    {E ε a : ℤ} (he : 0 ≤ E) (ha : a ≤ E) (hv : 2*ε+a ≤ siteCap D ps z x) :
    (a : ℚ) ≤ 2 * avg D z x ps (clip E ε) := by
  let f := clip E ε
  have h := avg_pair hd z x ps (fun s => 0-f s) (fun s => 0-f s) (-(a:ℚ))
    (fun s _ _ => by
      have hs : (a:ℚ) ≤ f s + f (siteCap D ps z x - s) := clip_complements he ha hv s
      linarith)
  rw [avg_sub, avg_const] at h
  dsimp only [f] at h
  linarith

/-- Complement pairing also proves the upper chord bound, retaining the
truncation at twice the height of the test. -/
theorem chord {D ε : ℤ} (hd : 0 ≤ D) (z : ℕ → ℕ) (x : ℕ) (ps : List ℕ)
    (E : ℤ) (hε : 0 ≤ ε) :
    2 * avg D z x ps (clip E ε) ≤
      (min (2*E) (hinge ε (siteCap D ps z x)) : ℤ) := by
  rw [two_mul]
  apply avg_pair hd
  intro s hs hv
  let v := siteCap D ps z x
  have hh : min E (hinge ε s) + min E (hinge ε (v-s)) ≤ min (2*E) (hinge ε v) := by
    change s ≤ v at hv
    unfold hinge
    omega
  unfold clip
  exact_mod_cast hh

/-- Total available weight on the source *after* deleting one layer. -/
def remaining (D : ℤ) (z : ℕ → ℕ) (i : ℕ) : List ℕ → ℤ
  | [] => 0
  | p :: ps =>
    if p ∣ i then block D (z p) (i.factorization p - 1) + siteCap D ps z i
    else remaining D z i ps

def lastWeight (D : ℤ) (z : ℕ → ℕ) (i : ℕ) (ps : List ℕ) : ℤ :=
  siteCap D ps z i - remaining D z i ps

private theorem peel_pair {D : ℤ} (hd : 0 ≤ D) (z : ℕ → ℕ) (i : ℕ) (ps : List ℕ)
    (f : ℤ → ℚ) (C : ℚ)
    (h : ∀ t, f t + f (remaining D z i ps - t) ≤ C) :
    2 * peel D z i ps f ≤ C := by
  induction ps with
  | nil => simpa [remaining, peel, two_mul] using h 0
  | cons p ps ih =>
    by_cases hp : p ∣ i
    · rw [peel, if_pos hp, two_mul]
      rw [remaining, if_pos hp] at h
      apply avg_pair hd
      intro t _ _
      apply coin_pair hd
      intro s _ _
      rw [show siteCap D ps z i-t+(block D (z p) (i.factorization p-1)-s) =
        block D (z p) (i.factorization p-1)+siteCap D ps z i-(t+s) by omega]
      exact h _
    · rw [peel, if_neg hp]
      rw [remaining, if_neg hp] at h
      exact ih h

theorem peel_symmetry {D : ℤ} (hd : 0 ≤ D) (z : ℕ → ℕ) (x : ℕ) (ps : List ℕ)
    {E ε a : ℤ} (he : 0 ≤ E) (ha : a ≤ E) (hv : 2*ε+a ≤ remaining D z x ps) :
    (a : ℚ) ≤ 2 * peel D z x ps (clip E ε) := by
  let f := clip E ε
  have h := peel_pair hd z x ps (fun s => -f s) (-(a:ℚ))
    (fun s => by
      have hs : (a:ℚ) ≤ f s + f (remaining D z x ps - s) := clip_complements he ha hv s
      linarith)
  have neg : ∀ qs : List ℕ, peel D z x qs (fun s => -f s) = -peel D z x qs f := by
    intro qs
    induction qs with
    | nil => rfl
    | cons p qs ih =>
      by_cases hp : p ∣ x
      · rw [peel, if_pos hp, peel, if_pos hp]
        have lin : ∀ k, coin D (z p) k (fun s => -f s) =
            fun s => -coin D (z p) k f s := by
          intro k
          induction k with
          | zero => rfl
          | succ n ih' => funext t; simp only [coin, ih']; ring
        rw [lin]
        have hh := avg_sub D z x qs (fun _ => 0) (coin D (z p) (x.factorization p - 1) f)
        simpa only [avg_const, zero_sub] using hh
      · simp only [peel, if_neg hp, ih]
  rw [neg] at h
  dsimp only [f] at h
  linarith

theorem peel_nonneg (D : ℤ) (z : ℕ → ℕ) (x : ℕ) (ps : List ℕ)
    {f : ℤ → ℚ} (hf : ∀ t, 0 ≤ f t) : 0 ≤ peel D z x ps f := by
  induction ps with
  | nil => exact hf 0
  | cons p ps ih =>
    rw [peel]
    split
    · apply avg_nonneg
      intro s
      have h := coin_mono D (z p) (x.factorization p - 1) hf s
      rwa [coin_const] at h
    · exact ih

/-- The part of T_q for which the last layer has weight at most w=z_q. -/
def firstPart (D : ℤ) (z : ℕ → ℕ) (ps : List ℕ) (w : ℤ) (i : ℕ) : ℚ :=
  if lastWeight D z i ps ≤ w then (hinge (2*D-w) (siteCap D ps z i) : ℚ) else 0

theorem firstPart_le {D E w : ℤ} (hd : 0 ≤ D) (he : 0 ≤ E) (hw : w ≤ D)
    (z : ℕ → ℕ) (ps : List ℕ) (i : ℕ) (hcut : siteCap D ps z i ≤ D+E) :
    firstPart D z ps w i ≤ 2 * peel D z i ps (clip E (D-w)) := by
  have nn := mul_nonneg (by norm_num : (0:ℚ) ≤ 2)
    (peel_nonneg D z i ps (clip_nonneg he (D-w)))
  unfold firstPart
  split
  · next hlast =>
      by_cases h : siteCap D ps z i ≤ 2*D-w
      · rw [show hinge (2*D-w) (siteCap D ps z i) = 0 by unfold hinge; omega, Int.cast_zero]
        exact nn
      unfold lastWeight at hlast
      apply peel_symmetry hd z i ps he
      · unfold hinge
        omega
      · unfold hinge
        omega
  · exact nn


theorem price_scalar : Scalar :=
  scalar_of_cutoff (cutoff_of_scored scalarBelow weighted_proved scored_proved)

/-- Lemma 4 with the comparison from the strict-bound proof discharged. -/
theorem drop_one_layer (s M : ℕ) (D : ℤ) (z : ℕ → ℕ)
    (ps : List ℕ) (nd : ps.Nodup) (pr : ∀ p ∈ ps, Nat.Prime p)
    (ord : ps.Pairwise (· > ·)) (f : ℤ → ℚ) (hf : Monotone f) (h0 : 0 ≤ f 0) :
    (∑ i ∈ Ioc 0 M, peel D z i ps f) ≤
      ∑ i ∈ Ioc s (s+M), avg D z i ps f :=
  peel_comparison price_scalar s M D z ps nd pr ord f hf h0

/-- Contribution of one target multiple to L_q. -/
def target (D w : ℤ) (B : ℕ → ℤ) (x : ℕ) : ℚ := (min w (hinge (D-w) (B x)) : ℤ)

/-- Sum over a full quotient interval, retaining only the guaranteed
multiples of q, which can be fewer than the actual number. -/
private theorem on_quotients (s M q : ℕ) (hq : 0 < q) (f : ℕ → ℚ)
    (nn : ∀ x, 0 ≤ f x) :
    (∑ i ∈ Ioc (s/q) (s/q+M/q), f i) ≤ tally s M q (fun x => f (x/q)) := by
  have h := quotient_lower s M q hq (fun x => f (x/q)) (fun x => nn (x/q))
  simpa only [Nat.mul_div_cancel_left _ hq] using h

/-- First class in Lemma 5. A single witness with contribution at
least b reserves b - 2E for the prime q. The statement allows a zero
reserve if no witness is claimed. -/
theorem first_class (s M q : ℕ) (hq : 0 < q) {D E w : ℤ}
    (hd : 0 ≤ D) (he : 0 ≤ E) (hw : w ≤ D) (hle : 2*E ≤ w)
    (z : ℕ → ℕ) (ps : List ℕ) (nd : ps.Nodup)
    (pr : ∀ p ∈ ps, Nat.Prime p) (ord : ps.Pairwise (· > ·))
    (cut : ∀ i ∈ Ioc 0 (M/q), siteCap D ps z i ≤ D+E)
    (B : ℕ → ℤ) (up : ∀ x ∈ multiples s M q, siteCap D ps z (x/q) ≤ B x)
    (r : ℚ) (witness : r = 0 ∨ ∃ x ∈ multiples s M q,
      r + 2 * (E:ℚ) ≤ target D w B x) :
    (∑ i ∈ Ioc 0 (M/q), firstPart D z ps w i) + r ≤ tally s M q (target D w B) := by
  let f := clip E (D-w)
  let A := fun i => avg D z i ps f
  have nn := fun i => avg_nonneg D z i ps (clip_nonneg he (D-w))
  have h₁ := sum_le_sum (s := Ioc 0 (M/q))
    (fun i hi => firstPart_le hd he hw z ps i (cut i hi))
  rw [← mul_sum] at h₁
  have cmp := drop_one_layer (s/q) (M/q) D z ps nd pr ord f
    (clip_mono _ _) (clip_nonneg he _ _)
  have h₂ : (∑ i ∈ Ioc 0 (M/q), firstPart D z ps w i) ≤
      2 * tally s M q (fun x => A (x/q)) :=
    h₁.trans (mul_le_mul_of_nonneg_left (cmp.trans (on_quotients s M q hq A nn)) (by norm_num))
  have point : ∀ x ∈ multiples s M q, 2*A (x/q) ≤ target D w B x := by
    intro x hx
    refine (chord hd z (x/q) ps E (sub_nonneg.mpr hw)).trans ?_
    have h := up x hx
    unfold target
    exact_mod_cast (show min (2*E) (hinge (D-w) (siteCap D ps z (x/q))) ≤
      min w (hinge (D-w) (B x)) by unfold hinge; omega)
  apply le_trans (add_le_add_left h₂ r)
  unfold tally
  rw [mul_sum]
  rcases witness with rfl | ⟨x,hx,hb⟩
  · rw [add_zero]
    exact sum_le_sum point
  · have bound : 2*A (x/q) ≤ 2*(E:ℚ) := by
      refine (chord hd z (x/q) ps E (sub_nonneg.mpr hw)).trans ?_
      exact_mod_cast (min_le_left (2*E) (hinge (D-w) (siteCap D ps z (x/q))))
    have h : (∑ y ∈ (multiples s M q).erase x, 2*A (y/q)) ≤
        ∑ y ∈ (multiples s M q).erase x, target D w B y :=
      sum_le_sum fun y hy => point y (mem_of_mem_erase hy)
    rw [← sum_erase_add _ _ hx, ← sum_erase_add _ (target D w B) hx]
    linarith

/-- The elementary overlap bound k 2^(1-k) ≤ 1, including the
empty case. -/
theorem overlap (k : ℕ) : (k:ℚ) * (2 * (1/2 : ℚ)^k) ≤ 1 := by
  have h : 2*k ≤ (2:ℕ)^k := by
    cases k with
    | zero => decide
    | succ n =>
      rw [pow_succ]
      have := Nat.lt_two_pow_self (n := n)
      omega
  have hh : 2*(k:ℚ) ≤ (2:ℚ)^k := by exact_mod_cast h
  rw [one_div, inv_pow, ← mul_assoc, mul_comm (k:ℚ), ← div_eq_mul_inv]
  exact (div_le_one (by positivity)).mpr hh

private theorem prob_at_prime (H : List ℕ) (nd : H.Nodup) (p : ℕ)
    (hp : p ∈ H) (pp : Nat.Prime p) : prob H p = 1/2 := by
  have h : smallExps H p = 1 := by
    unfold smallExps
    rw [sum_eq_single_of_mem p (List.mem_toFinset.mpr hp)]
    · simp [pp.factorization]
    · intro q _ hq
      simp [pp.factorization,hq]
  rw [prob_exponent H p nd, h, pow_one]

/-- The probabilities that all other heavy layers were discarded
sum to at most one, even when a heavy prime occurs repeatedly. -/
theorem overlap_at (H : List ℕ) (nd : H.Nodup) (pr : ∀ p ∈ H, Nat.Prime p)
    (x : ℕ) (hx : 0 < x) :
    (∑ p ∈ H.toFinset with p ∣ x, prob H (x/p)) ≤ 1 := by
  let U := H.toFinset.filter (fun p => p ∣ x)
  have h : ∀ p ∈ U, prob H (x/p) = 2*prob H x := by
    intro p hp
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hp
    have h₃ := List.mem_toFinset.mp h₁
    have pp := pr p h₃
    have pos : 0 < x/p := Nat.div_pos (Nat.le_of_dvd hx h₂) pp.pos
    have hh := prob_mul H p (x/p) pp.pos pos
    rw [Nat.mul_div_cancel' h₂,prob_at_prime H nd p h₃ pp] at hh
    linarith
  have cnt : U.card ≤ smallExps H x := by
    have h' : (∑ _p ∈ U, 1 : ℕ) ≤ ∑ p ∈ U, x.factorization p := by
      apply sum_le_sum
      intro p hp
      obtain ⟨h₁,h₂⟩ := mem_filter.mp hp
      have pp := pr p (List.mem_toFinset.mp h₁)
      rwa [← pp.pow_dvd_iff_le_factorization hx.ne', pow_one]
    simpa using h'.trans (sum_le_sum_of_subset (filter_subset _ H.toFinset))
  rw [sum_congr rfl h, sum_const, nsmul_eq_mul]
  apply le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr cnt)
    (mul_nonneg (by norm_num : (0:ℚ) ≤ 2) (prob_nn H x)))
  rw [prob_exponent H x nd]
  exact overlap _


/-- Keeping none of the heavy layers contributes the factor prob H.
The light layers are still sampled independently. -/
private theorem masked_shift (s M r : ℕ) (D : ℤ) (z : ℕ → ℕ)
    (H L : List ℕ) (nd : (H ++ L).Nodup)
    (pr : ∀ p ∈ H ++ L, Nat.Prime p ∧ p < r)
    (f : ℤ → ℚ) (hf : ∀ t, 0 ≤ f t) (U : Finset ℕ)
    (inc : U ⊆ Ioc 0 M) (out : ∀ i ∈ U, large r i)
    (miss : ∀ i ∈ U, ∀ p ∈ H, ¬ p ∣ i) :
    (∑ i ∈ U, avg D z i L f) ≤
      ∑ i ∈ Ioc s (s+M), prob H i * avg D z i L f := by
  have mov : AllMoves s M r (fun i => prob H i * prob L i) := by
    have cmp := prob_all price_scalar s M r (H ++ L) nd pr
    have eq : prob (H ++ L) = fun i => prob H i * prob L i := by
      funext i
      simp only [prob, List.map_append, List.prod_append]
    rwa [eq] at cmp
  have small := fun p hp => pr p (List.mem_append_right H hp)
  have w : Outside (fun i => i ∈ U) r 1 := by
    intro i hi
    obtain ⟨q,hq,hr,hd⟩ := out i hi
    exact ⟨q,hq,hr,hd,hq.not_dvd_one⟩
  have h := distribute_aux s M r D z L (List.nodup_append.mp nd).2.1 small (prob H)
    mov f hf 1 (by decide) (fun i => i ∈ U) w (fun q hq => (small q hq).1.not_dvd_one)
  unfold Moves at h
  rw [tally_one, tally_one, zero_add] at h
  refine le_trans (le_of_eq ?_) h
  rw [← sum_subset inc (fun i _ hi => by simp [mask, hi])]
  apply sum_congr rfl
  intro i hi
  simp only [mask, if_pos hi]
  have clean : prob H i = 1 := by
    apply List.prod_eq_one
    intro v hv
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hv
    rw [Nat.factorization_eq_zero_of_not_dvd (miss i hi q hq),pow_zero]
  rw [clean, one_mul]

private theorem second_row (s M r p : ℕ) (pp : Nat.Prime p) {D E : ℤ}
    (hd : 0 ≤ D) (he : 0 ≤ E) (hle : 2*E ≤ D) (z : ℕ → ℕ) (hw : (z p:ℤ) ≤ D)
    (H L : List ℕ) (nd : (H ++ L).Nodup)
    (pr : ∀ t ∈ H ++ L, Nat.Prime t ∧ t < r)
    (B : ℕ → ℤ) (up : ∀ x ∈ multiples s M p, siteCap D L z (x/p) + z p ≤ B x)
    (U : Finset ℕ) (inc : U ⊆ Ioc 0 (M/p)) (out : ∀ i ∈ U, large r i)
    (miss : ∀ i ∈ U, ∀ t ∈ H, ¬ t ∣ i)
    (a : ℕ → ℤ) (mass : ∀ i ∈ U, a i ≤ E ∧ 2*(D - z p)+a i ≤ siteCap D L z i) :
    (∑ i ∈ U, (a i:ℚ)) ≤
      tally s M p (fun x => prob H (x/p) * (capped D (B x) : ℚ)) := by
  let f := clip E (D - z p)
  let A := fun i => prob H i * avg D z i L f
  have nn : ∀ i, 0 ≤ A i := fun i => mul_nonneg (prob_nn _ _)
    (avg_nonneg D z i L (clip_nonneg he _))
  have lower := sum_le_sum (s := U) (fun i hi =>
    symmetry hd z i L he (mass i hi).1 (mass i hi).2)
  rw [← mul_sum] at lower
  have step := masked_shift (s/p) (M/p) r D z H L nd pr f (clip_nonneg he _) U inc out miss
  have cmp := step.trans (on_quotients s M p pp.pos A nn)
  refine lower.trans ((mul_le_mul_of_nonneg_left cmp (by norm_num : (0:ℚ) ≤ 2)).trans ?_)
  unfold tally
  rw [mul_sum]
  apply sum_le_sum
  intro x hx
  have hb := up x hx
  dsimp only [A, f]
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (prob_nn _ _)
  refine (chord hd z (x/p) L E (sub_nonneg.mpr hw)).trans ?_
  exact_mod_cast (show min (2*E) (hinge (D - z p) (siteCap D L z (x/p))) ≤
    capped D (B x) by unfold capped hinge; omega)

/-- Second class in Lemma 5, parametrized by the source sets of
quotients qu and their weights a. The bound counts each target site
only once, independently of how many heavy primes divide it. -/
theorem second_class (s M r : ℕ) {D E : ℤ}
    (hd : 0 ≤ D) (he : 0 ≤ E) (hle : 2*E ≤ D) (z : ℕ → ℕ)
    (H L : List ℕ) (nd : (H ++ L).Nodup)
    (pr : ∀ t ∈ H ++ L, Nat.Prime t ∧ t < r) (hw : ∀ p ∈ H, (z p:ℤ) ≤ D)
    (B : ℕ → ℤ)
    (up : ∀ p ∈ H, ∀ x ∈ multiples s M p, siteCap D L z (x/p) + z p ≤ B x)
    (U : ℕ → Finset ℕ) (inc : ∀ p ∈ H, U p ⊆ Ioc 0 (M/p))
    (out : ∀ p ∈ H, ∀ i ∈ U p, large r i)
    (miss : ∀ p ∈ H, ∀ i ∈ U p, ∀ t ∈ H, ¬ t ∣ i)
    (a : ℕ → ℕ → ℤ)
    (mass : ∀ p ∈ H, ∀ i ∈ U p, a p i ≤ E ∧ 2*(D - z p)+a p i ≤ siteCap D L z i) :
    (∑ p ∈ H.toFinset, ∑ i ∈ U p, (a p i:ℚ)) ≤
      ∑ x ∈ Ioc s (s+M), (capped D (B x) : ℚ) := by
  have ph : ∀ p ∈ H, Nat.Prime p := fun p hp => (pr p (List.mem_append_left L hp)).1
  have h := sum_le_sum (s := H.toFinset) (fun p hp =>
    let h' := List.mem_toFinset.mp hp
    second_row s M r p (ph p h') hd he hle z (hw p h') H L nd pr B (up p h')
      (U p) (inc p h') (out p h') (miss p h') (a p) (mass p h'))
  refine h.trans ?_
  simp only [tally,multiples,sum_filter]
  rw [sum_comm]
  apply sum_le_sum
  intro x hx
  rw [← sum_filter, ← sum_mul]
  have hx' : 0 < x := (Nat.zero_le _).trans_lt (mem_Ioc.mp hx).1
  have nn : (0:ℚ) ≤ capped D (B x) := by
    exact_mod_cast (show 0 ≤ capped D (B x) by unfold capped hinge; omega)
  exact mul_le_of_le_one_left nn (overlap_at H (List.nodup_append.mp nd).1 ph x hx')


/-- Each eligible large prime forces an unused contribution of 7D/8 - 2E. -/
def reserve (D E : ℤ) : ℚ := 7*(D:ℚ)/8 - 2*(E:ℚ)

/-- The last aggregation in Lemma 5. The first two input inequalities
are the increase of the hinge and the allocation of the source terms
to the two classes, respectively. The remaining data specify the
actual sampling rows, tests and available weights for these classes. -/
theorem partner_bound (s M r : ℕ) {D E : ℤ}
    (hd : 0 ≤ D) (he : 0 ≤ E) (hle : 3*E ≤ D)
    (z : ℕ → ℕ) (ps H L : List ℕ) (B : ℕ → ℤ)
    (J Q : Finset ℕ) (sub : Q ⊆ J)
    (unit : ∀ q ∈ J, Nat.Prime q ∧ 7*D ≤ 8*(z q:ℤ) ∧ (z q:ℤ) ≤ D)
    (nd : ps.Nodup) (pr : ∀ p ∈ ps, Nat.Prime p) (ord : ps.Pairwise (· > ·))
    (nd' : (H ++ L).Nodup) (pr' : ∀ t ∈ H ++ L, Nat.Prime t ∧ t < r)
    (hw : ∀ p ∈ H, (z p:ℤ) ≤ D)
    (cut : ∀ q ∈ J, ∀ i ∈ Ioc 0 (M/q), siteCap D ps z i ≤ D+E)
    (up₁ : ∀ q ∈ J, ∀ x ∈ multiples s M q, siteCap D ps z (x/q) ≤ B x)
    (witness : ∀ q ∈ Q, ∃ x ∈ multiples s M q, 15*D ≤ 8*(B x+z q))
    (up₂ : ∀ p ∈ H, ∀ x ∈ multiples s M p, siteCap D L z (x/p) + z p ≤ B x)
    (U : ℕ → Finset ℕ) (inc : ∀ p ∈ H, U p ⊆ Ioc 0 (M/p))
    (out : ∀ p ∈ H, ∀ i ∈ U p, large r i)
    (miss : ∀ p ∈ H, ∀ i ∈ U p, ∀ t ∈ H, ¬ t ∣ i)
    (a : ℕ → ℕ → ℤ)
    (mass : ∀ p ∈ H, ∀ i ∈ U p, a p i ≤ E ∧ 2*(D - z p)+a p i ≤ siteCap D L z i)
    (F F₀ T : ℚ)
    (increase : (∑ q ∈ J, tally s M q (target D (z q) B)) - T ≤ F - F₀)
    (split : T ≤ (∑ q ∈ J, ∑ i ∈ Ioc 0 (M/q), firstPart D z ps (z q) i) +
      ∑ p ∈ H.toFinset, ∑ i ∈ U p, (a p i:ℚ))
    (gap₀ : (∑ x ∈ Ioc s (s+M), (capped D (B x) : ℚ)) ≤ 2*F₀)
    (gap : (∑ x ∈ Ioc s (s+M), (capped D (B x) : ℚ)) ≤ 2*F) :
    reserve D E * Q.card ≤ 2*F := by
  have h₁ : ∀ q ∈ J,
      (∑ i ∈ Ioc 0 (M/q), firstPart D z ps (z q) i) +
        (if q ∈ Q then reserve D E else 0) ≤ tally s M q (target D (z q) B) := by
    intro q hq
    obtain ⟨pq,low,high⟩ := unit q hq
    apply first_class s M q pq.pos hd he high (by omega) z ps nd pr ord
      (cut q hq) B (up₁ q hq)
    by_cases h : q ∈ Q
    · obtain ⟨x,hx,hpay⟩ := witness q h
      refine Or.inr ⟨x,hx,?_⟩
      have h' : (7:ℚ)*D ≤ 8*(min (z q:ℤ) (hinge (D-z q) (B x)) : ℤ) := by
        exact_mod_cast (show 7*D ≤ 8*(min (z q:ℤ) (hinge (D-z q) (B x))) by
          unfold hinge; omega)
      rw [if_pos h]
      unfold reserve target
      linarith
    · left
      exact if_neg h
  have first := sum_le_sum h₁
  rw [sum_add_distrib, ← sum_filter, show J.filter (fun q => q ∈ Q) = Q by
      ext q; exact mem_filter.trans ⟨fun h => h.2, fun h => ⟨sub h,h⟩⟩,
    sum_const, nsmul_eq_mul, mul_comm (Q.card:ℚ)] at first
  have second := second_class s M r hd he (by omega) z H L nd' pr' hw B up₂ U inc out miss a mass
  linarith only [first, second, increase, split, gap₀, gap]


/-- The two sums defining F in the supplement. -/
def intervalGap (s M : ℕ) (D : ℤ) (v : ℕ → ℤ) : ℚ :=
  (∑ x ∈ Ioc s (s+M), (hinge D (v x) : ℚ)) -
    ∑ i ∈ Ioc 0 M, (hinge (2*D) (v i) : ℚ)

theorem gap_bound (s M : ℕ) {D : ℤ} (hd : 0 ≤ D) (z : ℕ → ℕ)
    (P : List ℕ) (nd : P.Nodup) (pr : ∀ p ∈ P, Nat.Prime p)
    (ord : P.Pairwise (· > ·)) :
    (∑ x ∈ Ioc s (s+M), (capped D (siteCap D P z x) : ℚ)) ≤
      2 * intervalGap s M D (siteCap D P z) := by
  have h := capped_sorted price_scalar s M D z hd P nd pr ord
  rw [show List.range' 1 M = intervalList M 0 by rfl, cap_interval_sum,
    cap_interval_sum, cap_interval_sum, zero_add] at h
  unfold intervalGap
  rw [← Int.cast_sum, ← Int.cast_sum, ← Int.cast_sum]
  have h' := (Int.cast_le (R := ℚ)).mpr h
  rw [Int.cast_add, Int.cast_mul, Int.cast_mul, Int.cast_ofNat] at h'
  unfold siteWeight at h'
  unfold hinge at h' ⊢
  linarith

def zeroed (J : Finset ℕ) (z : ℕ → ℕ) (p : ℕ) : ℕ := if p ∈ J then 0 else z p

private theorem cap_gain (P : List ℕ) (nd : P.Nodup) (J : Finset ℕ)
    (inc : J ⊆ P.toFinset) {D : ℤ} (hd : 0 ≤ D) (z : ℕ → ℕ)
    (unit : ∀ q ∈ J, Nat.Prime q ∧ (z q:ℤ) ≤ D) (x : ℕ) (hx : 0 < x) :
    siteCap D P (zeroed J z) x + (∑ q ∈ J with q ∣ x, (z q:ℤ)) ≤ siteCap D P z x := by
  have eq (u : ℕ → ℕ) :
      siteCap D P u x = ∑ p ∈ P.toFinset, block D (u p) (x.factorization p) :=
    (List.sum_toFinset _ nd).symm
  rw [eq, eq, ← le_sub_iff_add_le', ← sum_sub_distrib]
  have ge (p : ℕ) : 0 ≤ block D (z p) (x.factorization p) -
      block D (zeroed J z p) (x.factorization p) := by
    by_cases h : p ∈ J
    · simp only [zeroed,if_pos h,block,Int.natCast_zero,mul_zero,min_eq_right hd,sub_zero]
      exact block_nonneg hd _ _
    · simp only [zeroed,if_neg h,sub_self,le_refl]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg ((filter_subset (fun q => q ∣ x) J).trans inc)
    (fun p _ _ => ge p))
  apply sum_le_sum
  intro p hp
  obtain ⟨h₁,h₂⟩ := mem_filter.mp hp
  obtain ⟨pp,ub⟩ := unit _ h₁
  have lo : 1 ≤ x.factorization p := by
    rwa [← pp.pow_dvd_iff_le_factorization hx.ne',pow_one]
  have low := block_mono D (z p) lo
  simpa only [zeroed,if_pos h₁,block,Int.natCast_zero,mul_zero,min_eq_right hd,sub_zero,
    Int.natCast_one,one_mul,min_eq_right ub] using low

private theorem hinge_gain (D : ℤ) (z : ℕ → ℕ) (B : ℕ → ℤ) (x : ℕ) (S : Finset ℕ) :
    (∑ q ∈ S, target D (z q) B x) ≤
      (hinge D (B x + ∑ q ∈ S, (z q:ℤ)) : ℚ) - hinge D (B x) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hp ih =>
    rw [sum_insert hp, sum_insert hp]
    have step : min (z p:ℤ) (hinge (D-z p) (B x)) ≤
        hinge D (B x+((z p:ℤ) + ∑ q ∈ S, (z q:ℤ))) - hinge D (B x+∑ q ∈ S, (z q:ℤ)) := by
      have nn : 0 ≤ ∑ q ∈ S, (z q:ℤ) := sum_nonneg fun _ _ => Int.natCast_nonneg _
      unfold hinge
      omega
    have st := (Int.cast_le (R := ℚ)).mpr step
    rw [Int.cast_sub] at st
    unfold target at *
    linarith

def sourceDiff (D : ℤ) (v b : ℕ → ℤ) (i : ℕ) : ℤ := hinge (2*D) (v i) - hinge (2*D) (b i)

/-- Equation (10) with the exact difference of the source sums. -/
theorem increment (s M : ℕ) (P : List ℕ) (nd : P.Nodup) (J : Finset ℕ)
    (inc : J ⊆ P.toFinset) {D : ℤ} (hd : 0 ≤ D) (z : ℕ → ℕ)
    (unit : ∀ q ∈ J, Nat.Prime q ∧ (z q:ℤ) ≤ D) :
    let V := siteCap D P z
    let B := siteCap D P (zeroed J z)
    (∑ q ∈ J, tally s M q (target D (z q) B)) -
      (∑ i ∈ Ioc 0 M, (sourceDiff D V B i : ℚ)) ≤
        intervalGap s M D V - intervalGap s M D B := by
  intro V B
  have shift : (∑ q ∈ J, tally s M q (target D (z q) B)) ≤
      (∑ x ∈ Ioc s (s+M), (hinge D (V x) : ℚ)) -
      (∑ x ∈ Ioc s (s+M), (hinge D (B x) : ℚ)) := by
    simp only [tally,multiples,sum_filter]
    rw [sum_comm,← sum_sub_distrib]
    apply sum_le_sum
    intro x hx
    rw [← sum_filter]
    apply le_trans (hinge_gain D z B x _)
    apply sub_le_sub_right
    have h : B x + (∑ q ∈ J with q ∣ x, (z q:ℤ)) ≤ V x :=
      cap_gain P nd J inc hd z unit x ((Nat.zero_le _).trans_lt (mem_Ioc.mp hx).1)
    exact_mod_cast (show hinge D (B x + ∑ q ∈ J with q ∣ x, (z q:ℤ)) ≤ hinge D (V x) by
      unfold hinge; omega)
  unfold intervalGap sourceDiff
  simp only [Int.cast_sub,sum_sub_distrib]
  linarith


/-- A local assignment of each positive source term. In the first
case it is paid at its quotient by q. In the second it is assigned to
a heavy divisor p, with no heavy factor left in the quotient. -/
def LocalAssignment (r : ℕ) (D E : ℤ) (z : ℕ → ℕ)
    (ps H L : List ℕ) (J : Finset ℕ) (i : ℕ) (v : ℤ) : Prop :=
  (∃ q ∈ J, q ∣ i ∧ (v:ℚ) ≤ firstPart D z ps (z q) (i/q)) ∨
  (∃ p ∈ H, p ∣ i ∧ large r (i/p) ∧ (∀ t ∈ H, ¬t ∣ i/p) ∧
    v ≤ E ∧ 2*(D-z p)+v ≤ siteCap D L z (i/p))

private theorem reindex_row (M : ℕ) (S : Finset ℕ) (pos : ∀ p ∈ S, 0 < p)
    (f : ℕ → ℕ → ℚ) :
    (∑ p ∈ S, ∑ i ∈ Ioc 0 (M/p), f p i) =
      ∑ x ∈ Ioc 0 M, ∑ p ∈ S with p ∣ x, f p (x/p) := by
  have eq : ∀ p ∈ S, (∑ i ∈ Ioc 0 (M/p), f p i) =
      tally 0 M p (fun x => f p (x/p)) := by
    intro p hp
    rw [quotient_source M p (pos p hp)]
    simp only [Nat.mul_div_cancel_left _ (pos p hp)]
  rw [sum_congr rfl eq]
  simp only [tally,multiples,sum_filter,zero_add]
  rw [sum_comm]

theorem source_allocation (M r : ℕ) (D E : ℤ) (z : ℕ → ℕ)
    (ps H L : List ℕ) (J : Finset ℕ) (V : ℕ → ℤ)
    (pos₁ : ∀ q ∈ J, 0 < q) (pos₂ : ∀ p ∈ H, 0 < p)
    (localPay : ∀ x ∈ Ioc 0 M, 0 < V x → LocalAssignment r D E z ps H L J x (V x)) :
    ∃ (U : ℕ → Finset ℕ) (a : ℕ → ℕ → ℤ),
      (∀ p ∈ H, U p ⊆ Ioc 0 (M/p)) ∧
      (∀ p ∈ H, ∀ i ∈ U p, large r i) ∧
      (∀ p ∈ H, ∀ i ∈ U p, ∀ t ∈ H, ¬ t ∣ i) ∧
      (∀ p ∈ H, ∀ i ∈ U p, a p i ≤ E ∧ 2*(D-z p)+a p i ≤ siteCap D L z i) ∧
      (∑ x ∈ Ioc 0 M, (V x:ℚ)) ≤
        (∑ q ∈ J, ∑ i ∈ Ioc 0 (M/q), firstPart D z ps (z q) i) +
        ∑ p ∈ H.toFinset, ∑ i ∈ U p, (a p i:ℚ) := by
  let a := fun p i : ℕ => max (V (p*i)) 0
  let pay := fun p i : ℕ => large r i ∧ (∀ t ∈ H, ¬ t ∣ i) ∧
    a p i ≤ E ∧ 2*(D-z p)+a p i ≤ siteCap D L z i
  let U := fun p => (Ioc 0 (M/p)).filter (pay p)
  refine ⟨U,a,fun p _ => filter_subset (pay p) _,fun _ _ _ hi => (mem_filter.mp hi).2.1,
    fun _ _ _ hi => (mem_filter.mp hi).2.2.1,fun _ _ _ hi => (mem_filter.mp hi).2.2.2,?_⟩
  let f := fun p i : ℕ => if pay p i then (a p i:ℚ) else 0
  have e : (∑ p ∈ H.toFinset, ∑ i ∈ U p, (a p i:ℚ)) =
      ∑ x ∈ Ioc 0 M, ∑ p ∈ H.toFinset with p ∣ x, f p (x/p) := by
    rw [← reindex_row M H.toFinset (fun p hp => pos₂ p (List.mem_toFinset.mp hp))]
    simp only [U, f, sum_filter]
  rw [e, reindex_row M J pos₁, ← sum_add_distrib]
  apply sum_le_sum
  intro x hx
  have nn₁ : ∀ q ∈ J.filter (fun q => q ∣ x), 0 ≤ firstPart D z ps (z q) (x/q) := by
    intro q _
    unfold firstPart
    split
    · exact_mod_cast (show 0 ≤ hinge (2*D-z q) (siteCap D ps z (x/q)) by unfold hinge; omega)
    · exact le_rfl
  have nn₂ : ∀ p ∈ H.toFinset.filter (fun p => p ∣ x), 0 ≤ f p (x/p) := by
    intro p _
    unfold f
    split
    · exact_mod_cast (show 0 ≤ a p (x/p) from le_max_right _ _)
    · exact le_rfl
  by_cases h : 0 < V x
  · rcases localPay x hx h with ⟨q,hq,hdiv,hl⟩ | ⟨p,hp,hdiv,out,miss,small,mass⟩
    · exact le_add_of_le_of_nonneg
        (hl.trans (single_le_sum nn₁ (mem_filter.mpr ⟨hq,hdiv⟩))) (sum_nonneg nn₂)
    · have eq : a p (x/p) = V x := by simp only [a,Nat.mul_div_cancel' hdiv,max_eq_left h.le]
      have hy : pay p (x/p) := by
        unfold pay
        rw [eq]
        exact ⟨out,miss,small,mass⟩
      have hh : (V x:ℚ) ≤ f p (x/p) := by simp only [f,if_pos hy,eq,le_refl]
      exact le_add_of_nonneg_of_le (sum_nonneg nn₁)
        (hh.trans (single_le_sum nn₂ (mem_filter.mpr ⟨List.mem_toFinset.mpr hp,hdiv⟩)))
  · exact (Int.cast_nonpos.mpr (not_lt.mp h)).trans (add_nonneg (sum_nonneg nn₁) (sum_nonneg nn₂))

/-- The scaled large-partner bound, reduced to pointwise properties
of the two prime lists. The overlap, shifted comparison, source
reindexing, hinge increment and both gap estimates are proved above. -/
theorem partners (s M r : ℕ) {D E : ℤ}
    (hd : 0 ≤ D) (he : 0 ≤ E) (hle : 3*E ≤ D)
    (z : ℕ → ℕ) (P ps H L : List ℕ) (J Q : Finset ℕ)
    (full : P.Nodup) (prime : ∀ p ∈ P, Nat.Prime p) (order : P.Pairwise (· > ·))
    (inc : J ⊆ P.toFinset) (sub : Q ⊆ J)
    (unit : ∀ q ∈ J, Nat.Prime q ∧ 7*D ≤ 8*(z q:ℤ) ∧ (z q:ℤ) ≤ D)
    (nd : ps.Nodup) (pr : ∀ p ∈ ps, Nat.Prime p) (ord : ps.Pairwise (· > ·))
    (nd' : (H ++ L).Nodup) (pr' : ∀ t ∈ H ++ L, Nat.Prime t ∧ t < r)
    (hw : ∀ p ∈ H, (z p:ℤ) ≤ D)
    (cut : ∀ q ∈ J, ∀ i ∈ Ioc 0 (M/q), siteCap D ps z i ≤ D+E)
    (up₁ : ∀ q ∈ J, ∀ x ∈ multiples s M q,
      siteCap D ps z (x/q) ≤ siteCap D P (zeroed J z) x)
    (witness : ∀ q ∈ Q, ∃ x ∈ multiples s M q, 15*D ≤ 8*(siteCap D P (zeroed J z) x+z q))
    (up₂ : ∀ p ∈ H, ∀ x ∈ multiples s M p,
      siteCap D L z (x/p) + z p ≤ siteCap D P (zeroed J z) x)
    (localPay : ∀ x ∈ Ioc 0 M,
      let v := sourceDiff D (siteCap D P z) (siteCap D P (zeroed J z)) x
      0 < v → LocalAssignment r D E z ps H L J x v) :
    reserve D E * Q.card ≤ 2*intervalGap s M D (siteCap D P z) := by
  let V := siteCap D P z
  let B := siteCap D P (zeroed J z)
  have unit' := fun q hq => And.intro (unit q hq).1 (unit q hq).2.2
  obtain ⟨U,a,ui,uo,um,ua,split⟩ := source_allocation M r D E z ps H L J
    (sourceDiff D V B) (fun q hq => (unit q hq).1.pos)
    (fun p hp => (pr' p (List.mem_append_left L hp)).1.pos) localPay
  have gap : (∑ x ∈ Ioc s (s+M), (capped D (B x) : ℚ)) ≤ 2*intervalGap s M D V := by
    refine le_trans ?_ (gap_bound s M hd z P full prime order)
    apply sum_le_sum
    intro x hx
    have h : B x + (∑ q ∈ J with q ∣ x, (z q:ℤ)) ≤ V x :=
      cap_gain P full J inc hd z unit' x ((Nat.zero_le _).trans_lt (mem_Ioc.mp hx).1)
    have nn : 0 ≤ ∑ q ∈ J with q ∣ x, (z q:ℤ) := sum_nonneg fun _ _ => Int.natCast_nonneg _
    exact_mod_cast (show capped D (B x) ≤ capped D (V x) by unfold capped hinge; omega)
  exact partner_bound s M r hd he hle z ps H L B J Q sub unit nd pr ord nd' pr' hw cut up₁
    witness up₂ U ui uo um a ua _ _ _ (increment s M P full J inc hd z unit') split
    (gap_bound s M hd (zeroed J z) P full prime order) gap


private theorem cap_sum (P : List ℕ) (nd : P.Nodup) (D : ℤ) (z : ℕ → ℕ) (x : ℕ) :
    siteCap D P z x = ∑ p ∈ P.toFinset, weight D z x p := (List.sum_toFinset _ nd).symm

private theorem cap_restrict (P S : List ℕ) (nd : P.Nodup) (nd' : S.Nodup)
    (incl : ∀ p ∈ S, p ∈ P) {D : ℤ} (hd : 0 ≤ D) (z z' : ℕ → ℕ) (x : ℕ)
    (eq : ∀ p ∈ S, z p = z' p) (miss : ∀ p ∈ P, p ∣ x → p ∈ S) :
    siteCap D P z x = siteCap D S z' x := by
  rw [cap_sum P nd, cap_sum S nd']
  have sub : S.toFinset ⊆ P.toFinset := fun p hp =>
    List.mem_toFinset.mpr (incl p (List.mem_toFinset.mp hp))
  rw [← sum_subset sub (fun p hp h => no_weight hd z (fun hx =>
    h (List.mem_toFinset.mpr (miss p (List.mem_toFinset.mp hp) hx))))]
  apply sum_congr rfl
  intro p hp
  unfold weight
  rw [eq p (List.mem_toFinset.mp hp)]

private theorem cap_grow (P S : List ℕ) (nd : P.Nodup) (nd' : S.Nodup)
    (incl : ∀ p ∈ S, p ∈ P) {D : ℤ} (hd : 0 ≤ D) (z z' : ℕ → ℕ) (x y : ℕ)
    (eq : ∀ p ∈ S, z p = z' p) (hx : 0 < x) (hy : y ∣ x) :
    siteCap D S z' y ≤ siteCap D P z x := by
  rw [cap_sum P nd, cap_sum S nd']
  have sub : S.toFinset ⊆ P.toFinset := fun p hp =>
    List.mem_toFinset.mpr (incl p (List.mem_toFinset.mp hp))
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg sub
    (fun p _ _ => (weight_bounds hd z x p).1))
  apply sum_le_sum
  intro p hp
  unfold weight
  rw [eq p (List.mem_toFinset.mp hp)]
  exact block_mono D _ ((Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos hy hx).ne'
    hx.ne').mpr hy p)

private theorem cap_divisor (P : List ℕ) (nd : P.Nodup) {D : ℤ} (hd : 0 ≤ D)
    (z : ℕ → ℕ) {x p : ℕ} (hx : 0 < x) (pp : Nat.Prime p)
    (hp : p ∈ P) (hdiv : p ∣ x) (hw : (z p:ℤ) ≤ D) :
    (z p:ℤ) ≤ siteCap D P z x := by
  have h : 1 ≤ x.factorization p := by
    rwa [← pp.pow_dvd_iff_le_factorization hx.ne',pow_one]
  rw [cap_sum P nd]
  refine le_trans ?_ (single_le_sum (fun q _ => (weight_bounds hd z x q).1)
    (List.mem_toFinset.mpr hp))
  simpa only [weight,block,Int.natCast_one,one_mul,min_eq_right hw] using block_mono D (z p) h

private theorem cap_factor (P : List ℕ) (nd : P.Nodup) {D : ℤ} (hd : 0 ≤ D)
    (z : ℕ → ℕ) {d p : ℕ} (hx : 0 < d) (pp : Nat.Prime p)
    (hp : p ∈ P) (clean : ¬ p ∣ d) (hw : (z p:ℤ) ≤ D) :
    siteCap D P z (p*d) = (z p:ℤ) + siteCap D P z d := by
  rw [cap_sum P nd, cap_sum P nd]
  have hp' := List.mem_toFinset.mpr hp
  rw [← sum_erase_add _ _ hp', ← sum_erase_add _ (weight D z d) hp']
  have eq : (∑ t ∈ P.toFinset.erase p, weight D z (p*d) t) =
      ∑ t ∈ P.toFinset.erase p, weight D z d t := by
    apply sum_congr rfl
    intro t ht
    have ne := (mem_erase.mp ht).1
    simp only [weight, Nat.factorization_mul pp.ne_zero hx.ne', Finsupp.add_apply,
      pp.factorization, Finsupp.single_eq_of_ne ne, zero_add]
  rw [eq, no_weight hd z clean]
  have h : weight D z (p*d) p = z p := by
    simp [weight,block,Nat.factorization_mul pp.ne_zero hx.ne', pp.factorization,
      Nat.factorization_eq_zero_of_not_dvd clean, min_eq_right hw]
  rw [h,add_zero,add_comm]

/-- A final layer heavier than half the entire cap can only be
the first occurrence of its prime. -/
theorem last_heavy {D : ℤ} (hd : 0 ≤ D) (z : ℕ → ℕ) (ps : List ℕ)
    (pr : ∀ p ∈ ps, Nat.Prime p) (hw : ∀ p ∈ ps, (z p:ℤ) ≤ D)
    {i : ℕ} (hi : 0 < i) (h : D < 2*lastWeight D z i ps) :
    ∃ p ∈ ps, p ∣ i ∧ ¬p ∣ i/p ∧ lastWeight D z i ps = z p := by
  induction ps with
  | nil => simp [lastWeight,remaining,siteCap] at h; omega
  | cons p ps ih =>
    have pp := pr p List.mem_cons_self
    have hp := hw p List.mem_cons_self
    have hp' := fun t ht => pr t (List.mem_cons_of_mem p ht)
    have hw' := fun t ht => hw t (List.mem_cons_of_mem p ht)
    by_cases div : p ∣ i
    · have eq : lastWeight D z i (p::ps) =
          block D (z p) (i.factorization p) - block D (z p) (i.factorization p-1) := by
        unfold lastWeight
        rw [cap_cons, remaining, if_pos div]
        omega
      rw [eq] at h
      have one : 1 ≤ i.factorization p := by
        rwa [← pp.pow_dvd_iff_le_factorization hi.ne',pow_one]
      have val : i.factorization p = 1 := by
        by_contra ne
        have lo := block_mono D (z p) (show 1 ≤ i.factorization p-1 by omega)
        have step : block D (z p) (i.factorization p) ≤
            block D (z p) (i.factorization p - 1) + z p := by
          have id : (i.factorization p:ℤ) * z p =
              ((i.factorization p-1:ℕ):ℤ) * z p + z p := by
            rw [← add_one_mul, Int.natCast_sub one, Int.natCast_one,sub_add_cancel]
          unfold block
          omega
        have top := min_le_left D ((i.factorization p:ℤ)*z p)
        change block D (z p) (i.factorization p) ≤ D at top
        simp only [block, Int.natCast_one, one_mul, min_eq_right hp] at lo
        unfold block at *
        omega
      refine ⟨p,List.mem_cons_self,div,?_,?_⟩
      · intro twice
        have sq : p^2 ∣ i := by
          rw [sq]
          exact (mul_dvd_mul_left _ twice).trans (dvd_of_eq (Nat.mul_div_cancel' div))
        have := (pp.pow_dvd_iff_le_factorization hi.ne').mp sq
        omega
      · simp [eq,val,block,min_eq_right hp,min_eq_right hd]
    · have eq : lastWeight D z i (p::ps) = lastWeight D z i ps := by
        unfold lastWeight
        rw [cap_step,no_weight hd z div,zero_add,remaining,if_neg div]
      rw [eq] at h
      obtain ⟨q,hq,div',clean,w⟩ := ih hp' hw' h
      exact ⟨q,List.mem_cons_of_mem p hq,div',clean,eq.trans w⟩


/-- The prime lists used to apply Lemma 5. Here r is R+1. P is the
full support, ps the primes below r, H and L its high- and low-price
parts, and J the large primes with high price. -/
structure PrimeLists (r : ℕ) (D : ℤ) (z : ℕ → ℕ)
    (P ps H L : List ℕ) (J : Finset ℕ) : Prop where
  full : P.Nodup
  prime : ∀ p ∈ P, Nat.Prime p
  order : P.Pairwise (· > ·)
  unit : ∀ p ∈ P, (z p:ℤ) ≤ D
  nd : ps.Nodup
  ord : ps.Pairwise (· > ·)
  nd' : (H ++ L).Nodup
  small : ∀ p, p ∈ ps ↔ p ∈ P ∧ p < r
  heavy : ∀ p, p ∈ H ↔ p ∈ ps ∧ 7*D ≤ 8*(z p:ℤ)
  light : ∀ p, p ∈ L ↔ p ∈ ps ∧ p ∉ H
  high : ∀ p, p ∈ J ↔ p ∈ P ∧ r ≤ p ∧ 7*D ≤ 8*(z p:ℤ)

section Partition

variable {s M r : ℕ} {D E : ℤ} {z : ℕ → ℕ} {P ps H L : List ℕ} {J : Finset ℕ}

private theorem assign_factor (A : PrimeLists r D z P ps H L J)
    (hd : 0 ≤ D) (_he : 0 ≤ E) (hle : 3*E ≤ D)
    {q d : ℕ} (hq : q ∈ J) (dp : 0 < d) (_dr : d < r)
    (cut : siteCap D ps z d ≤ D+E) (v : ℤ)
    (eq : v = (z q:ℤ)+siteCap D ps z d - 2*D) :
    LocalAssignment r D E z ps H L J (q*d) v := by
  obtain ⟨hqP,hqr,hqz⟩ := (A.high q).mp hq
  have pq := A.prime q hqP
  have wq := A.unit q hqP
  by_cases h : lastWeight D z d ps ≤ z q
  · left
    refine ⟨q,hq,dvd_mul_right _ _,?_⟩
    rw [Nat.mul_div_cancel_left _ pq.pos,firstPart,if_pos h]
    exact_mod_cast (show v ≤ hinge (2*D-z q) (siteCap D ps z d) by unfold hinge; omega)
  right
  have prime := fun p hp => A.prime p ((A.small p).mp hp).1
  have ub := fun p hp => A.unit p ((A.small p).mp hp).1
  obtain ⟨p,hp,div,clean,w⟩ := last_heavy hd z ps prime ub dp (by omega)
  have hpH := (A.heavy p).mpr ⟨hp,by omega⟩
  have pp := prime p hp
  let u := d/p
  have up : 0 < u := Nat.div_pos (Nat.le_of_dvd dp div) pp.pos
  have hu : p*u = d := Nat.mul_div_cancel' div
  have uw := cap_factor ps A.nd hd z up pp hp clean (ub p hp)
  rw [hu] at uw
  have small : 8*siteCap D ps z u < 7*D := by omega
  have free : ∀ t ∈ H, ¬ t ∣ u := by
    intro t ht td
    obtain ⟨hts,htz⟩ := (A.heavy t).mp ht
    have hlow := cap_divisor ps A.nd hd z up (prime t hts) hts td (ub t hts)
    omega
  have div' : p ∣ q*d := dvd_mul_of_dvd_right div _
  have eqq : q*d/p = q*u := by
    rw [show q*d = p*(q*u) by rw [mul_left_comm,hu],Nat.mul_div_cancel_left _ pp.pos]
  refine ⟨p,hpH,div',?_⟩
  rw [eqq]
  refine ⟨⟨q,pq,hqr,dvd_mul_right _ _⟩,?_,by omega,?_⟩
  · intro t ht td
    have hts := ((A.heavy t).mp ht).1
    have lt := ((A.small t).mp hts).2
    have tq := ((prime t hts).dvd_mul.mp td).resolve_right (free t ht)
    have := (Nat.prime_dvd_prime_iff_eq (prime t hts) pq).mp tq
    omega
  · have nd' := (List.nodup_append.mp A.nd').2.1
    have cap := cap_restrict ps L A.nd nd' (fun t ht => ((A.light t).mp ht).1)
      hd z z u (fun _ _ => rfl) (fun t ht dt => (A.light t).mpr ⟨ht,fun h => free t h dt⟩)
    have grow := cap_grow L L nd' nd' (fun _ h => h) hd z z (q*u) u
      (fun _ _ => rfl) (Nat.mul_pos pq.pos up) (dvd_mul_left _ _)
    omega

theorem local_assignment (A : PrimeLists r D z P ps H L J)
    (hd : 0 ≤ D) (he : 0 ≤ E) (hle : 3*E ≤ D)
    (size : M < r*r)
    (cut : ∀ d, 0 < d → d < r → siteCap D ps z d ≤ D+E)
    (x : ℕ) (hx : x ∈ Ioc 0 M) :
    let v := sourceDiff D (siteCap D P z) (siteCap D P (zeroed J z)) x
    0 < v → LocalAssignment r D E z ps H L J x v := by
  intro v hv
  obtain ⟨xp,xM⟩ := mem_Ioc.mp hx
  have existsq : ∃ q ∈ J, q ∣ x := by
    by_contra! neg
    have eq : siteCap D P z x = siteCap D P (zeroed J z) x := by
      rw [cap_sum P A.full, cap_sum P A.full]
      apply sum_congr rfl
      intro p _
      by_cases hp : p ∈ J
      · rw [no_weight hd z (neg p hp),no_weight hd (zeroed J z) (neg p hp)]
      · simp only [weight,zeroed,if_neg hp]
    dsimp only [v,sourceDiff] at hv
    rw [eq,sub_self] at hv
    exact lt_irrefl _ hv
  obtain ⟨q,hq,div⟩ := existsq
  obtain ⟨hqP,hqr,_⟩ := (A.high q).mp hq
  have pq := A.prime q hqP
  let d := x/q
  have dp : 0 < d := Nat.div_pos (Nat.le_of_dvd xp div) pq.pos
  have dx : q*d = x := Nat.mul_div_cancel' div
  have dr : d < r := by
    by_contra! ge
    exact (not_lt.mpr ((Nat.mul_le_mul hqr ge).trans (dx.le.trans xM))) size
  have miss : ∀ p ∈ P, p ∣ d → p ∈ ps := fun p hp h =>
    (A.small p).mpr ⟨hp,(Nat.le_of_dvd dp h).trans_lt dr⟩
  have incl := fun p hp => ((A.small p).mp hp).1
  have eq : ∀ p ∈ ps, zeroed J z p = z p := by
    intro p hp
    have h₁ := ((A.small p).mp hp).2
    exact if_neg (fun h => (not_le.mpr h₁) ((A.high p).mp h).2.1)
  have clean : ¬ q ∣ d := fun h => (not_le.mpr (dr.trans_le hqr)) (Nat.le_of_dvd dp h)
  have eq₀ : zeroed J z q = 0 := if_pos hq
  have base := cap_factor P A.full hd (zeroed J z) dp pq hqP clean (by rw [eq₀]; simpa)
  have full := cap_factor P A.full hd z dp pq hqP clean (A.unit _ hqP)
  rw [dx,eq₀,Int.natCast_zero,zero_add,cap_restrict P ps A.full A.nd incl hd
    (zeroed J z) z d eq miss] at base
  rw [dx,cap_restrict P ps A.full A.nd incl hd z z d (fun _ _ => rfl) miss] at full
  have cu := cut d dp dr
  have val : v = (z q:ℤ)+siteCap D ps z d-2*D := by
    dsimp only [v,sourceDiff,hinge] at hv ⊢
    rw [full,base] at hv ⊢
    omega
  rw [← dx]
  exact assign_factor A hd he hle hq dp dr cu v val

private theorem interval_multiple (s : ℕ) {m M : ℕ} (hm : 0 < m) (le : m ≤ M) :
    ∃ x ∈ Ioc s (s+M), m ∣ x := by
  refine ⟨m*(s/m+1), mem_Ioc.mpr ⟨?_,?_⟩, dvd_mul_right _ _⟩
  · rw [mul_comm,← Nat.div_lt_iff_lt_mul hm]
    exact Nat.lt_succ_self _
  · rw [Nat.mul_add,mul_one]
    exact Nat.add_le_add (Nat.mul_div_le _ _) le

/-- Lemma 5 applied to any compatible realization of the lists.
The cut is equation (9) of the supplement, in integer units. -/
theorem partners_of_lists (A : PrimeLists r D z P ps H L J)
    (hd : 0 ≤ D) (he : 0 ≤ E) (hle : 3*E ≤ D) (size : M < r*r)
    (cut : ∀ d, 0 < d → d < r → siteCap D P z d ≤ D+E)
    (Q : Finset ℕ)
    (eligible : ∀ q ∈ Q, q ∈ P ∧ r ≤ q ∧
      ∃ p ∈ P, p*q ≤ M ∧ 15*D ≤ 8*((z p:ℤ)+z q)) (s : ℕ) :
    reserve D E * Q.card ≤ 2*intervalGap s M D (siteCap D P z) := by
  have incl := fun p hp => ((A.small p).mp hp).1
  have prime := fun p hp => A.prime p (incl p hp)
  have zl : ∀ p ∈ ps, zeroed J z p = z p := by
    intro p hp
    exact if_neg (fun h => (not_le.mpr ((A.small p).mp hp).2) ((A.high p).mp h).2.1)
  have hcut : ∀ d, 0 < d → d < r → siteCap D ps z d ≤ D+E := by
    intro d hd' lt
    exact (cap_grow P ps A.full A.nd incl hd z z d d (fun _ _ => rfl) hd' (dvd_refl _)).trans
      (cut d hd' lt)
  have sub : Q ⊆ J := by
    intro q hq
    obtain ⟨hqP,ge,p,hp,_,w⟩ := eligible q hq
    have up := A.unit _ hp
    exact (A.high q).mpr ⟨hqP,ge,by omega⟩
  have hQ : J ⊆ P.toFinset := fun q hq => List.mem_toFinset.mpr ((A.high q).mp hq).1
  have unit := fun q hq => And.intro (A.prime q ((A.high q).mp hq).1)
    (And.intro ((A.high q).mp hq).2.2 (A.unit q ((A.high q).mp hq).1))
  have big : ∀ p ∈ H ++ L, Nat.Prime p ∧ p < r := by
    intro p hp
    have hs : p ∈ ps := (List.mem_append.mp hp).elim
      (fun h => ((A.heavy p).mp h).1) (fun h => ((A.light p).mp h).1)
    exact ⟨prime _ hs, ((A.small p).mp hs).2⟩
  have wide : ∀ p ∈ H, (z p:ℤ) ≤ D := fun p hp => A.unit p (incl p ((A.heavy p).mp hp).1)
  apply partners s M r hd he hle z P ps H L J Q A.full A.prime A.order hQ sub unit A.nd prime
    A.ord A.nd' big wide _ _ _ _ (local_assignment A hd he hle size hcut)
  · intro q hq d hd'
    obtain ⟨dp,up⟩ := mem_Ioc.mp hd'
    apply hcut d dp
    by_contra! ge
    have rq := ((A.high q).mp hq).2.1
    have m := (Nat.le_div_iff_mul_le (unit q hq).1.pos).mp up
    exact (not_lt.mpr ((Nat.mul_le_mul ge rq).trans m)) size
  · intro q hq x hx
    obtain ⟨hx',div⟩ := mem_filter.mp hx
    exact cap_grow P ps A.full A.nd incl hd (zeroed J z) z x (x/q) zl
      ((Nat.zero_le _).trans_lt (mem_Ioc.mp hx').1) (Nat.div_dvd_of_dvd div)
  · intro q hq
    obtain ⟨hqP,ge,p,hp,lo,w⟩ := eligible q hq
    have ps' : p ∈ ps := by
      refine (A.small p).mpr ⟨hp,?_⟩
      by_contra! ge'
      exact (not_lt.mpr ((Nat.mul_le_mul ge' ge).trans lo)) size
    obtain ⟨x,hx,div⟩ := interval_multiple s
      (Nat.mul_pos (A.prime p hp).pos (A.prime q hqP).pos) lo
    refine ⟨x,mem_filter.mpr ⟨hx,dvd_of_mul_left_dvd div⟩,?_⟩
    have eq := zl p ps'
    have b := cap_divisor P A.full hd (zeroed J z)
      ((Nat.zero_le _).trans_lt (mem_Ioc.mp hx).1) (A.prime p hp) hp
      (dvd_of_mul_right_dvd div) (by rw [eq]; exact A.unit p hp)
    omega
  · intro p hp x hx
    obtain ⟨hx',div⟩ := mem_filter.mp hx
    have xp : 0 < x := (Nat.zero_le _).trans_lt (mem_Ioc.mp hx').1
    have hp' := ((A.heavy p).mp hp).1
    have pp := prime p hp'
    have ndL := (List.nodup_append.mp A.nd').2.1
    have ndp : (p::L).Nodup := List.nodup_cons.mpr
      ⟨fun h => ((A.light p).mp h).2 hp,ndL⟩
    have incl' : ∀ t ∈ p::L, t ∈ ps := by
      intro t ht
      rcases List.mem_cons.mp ht with rfl | h
      · exact hp'
      · exact ((A.light t).mp h).1
    have up := cap_grow P (p::L) A.full ndp (fun t ht => incl _ (incl' t ht)) hd
      (zeroed J z) z x x (fun t ht => zl _ (incl' t ht)) xp (dvd_refl _)
    rw [cap_cons] at up
    have low := cap_grow L L ndL ndL (fun _ h => h) hd z z x (x/p) (fun _ _ => rfl)
      xp (Nat.div_dvd_of_dvd div)
    have one : 1 ≤ x.factorization p := by
      rwa [← pp.pow_dvd_iff_le_factorization xp.ne',pow_one]
    have hpw := block_mono D (z p) one
    rw [show block D (z p) 1 = z p by simp [block,min_eq_right (wide _ hp)]] at hpw
    omega


/-- Lemma 5 in scaled units, without assumptions on the two sampling
classes or the auxiliary lists. P is the finite support of the prices,
written in decreasing order, r = R + 1, and E/D is the cutoff η.
The conclusion holds for any subset Q of the eligible partners. -/
theorem large_prime_partners (P : List ℕ) (nd : P.Nodup)
    (pr : ∀ p ∈ P, Nat.Prime p) (ord : P.Pairwise (· > ·))
    (D E : ℤ) (hd : 0 ≤ D) (he : 0 ≤ E) (hle : 3*E ≤ D)
    (z : ℕ → ℕ) (unit : ∀ p ∈ P, (z p:ℤ) ≤ D) (M r s : ℕ) (size : M < r*r)
    (cut : ∀ d, 0 < d → d < r → siteCap D P z d ≤ D+E)
    (Q : Finset ℕ)
    (eligible : ∀ q ∈ Q, q ∈ P ∧ r ≤ q ∧
      ∃ p ∈ P, p*q ≤ M ∧ 15*D ≤ 8*((z p:ℤ)+z q)) :
    (7*(D:ℚ)/8 - 2*(E:ℚ)) * Q.card ≤ 2*intervalGap s M D (siteCap D P z) := by
  let ps := P.filter (fun p => decide (p < r))
  let H := ps.filter (fun p => decide (7*D ≤ 8*(z p:ℤ)))
  let L := ps.filter (fun p => decide (p ∉ H))
  let J := P.toFinset.filter (fun p => r ≤ p ∧ 7*D ≤ 8*(z p:ℤ))
  have nds : ps.Nodup := nd.filter _
  have nd' : (H ++ L).Nodup := by
    refine List.nodup_append.mpr ⟨nds.filter _,nds.filter _,?_⟩
    intro p hp q h hq
    subst q
    have np : p ∉ H := of_decide_eq_true (List.mem_filter.mp h).2
    exact np hp
  have A : PrimeLists r D z P ps H L J := by
    refine ⟨nd,pr,ord,unit,nds,ord.sublist List.filter_sublist,nd',?_,?_,?_,?_⟩
    · simp [ps]
    · simp [H]
    · simp [L]
    · simp [J]
  exact partners_of_lists A hd he hle size cut Q eligible s

end Partition

end Erdos708.IntegralBound.CapShift.Explicit
