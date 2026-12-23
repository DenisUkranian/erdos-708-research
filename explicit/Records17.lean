import RootTransfer
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Unbundled.Basic
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Order.Interval.Finset.Nat

/-!
# A count of marked records for Erdős–Surányi 708

The three levels of a score are encoded by natural numbers. Level 1
means a score of at least 1/4, level 2 at least 1/2 and level 3 at
least 5/8. Only monotonicity under divisibility is required.

All inequalities use natural numbers, with denominators cleared.
The graph estimate uses a maximum-degree vertex directly.
-/

namespace Erdos708.Records17
open Finset

def C (n : ℕ) : ℕ := n * (n-1) / 2

theorem C_mono {n m : ℕ} (h : n ≤ m) : C n ≤ C m :=
  Nat.div_le_div_right (Nat.mul_le_mul h (Nat.sub_le_sub_right h 1))

/-- One orientation of each unordered pair of distinct marked sites. -/
def pairs (A : Finset ℕ) : Finset (ℕ × ℕ) :=
  A.offDiag.filter fun u => u.1 < u.2

theorem mem_pairs {A : Finset ℕ} {u : ℕ × ℕ} :
    u ∈ pairs A ↔ u.1 ∈ A ∧ u.2 ∈ A ∧ u.1 < u.2 := by
  simp only [pairs, mem_filter, mem_offDiag]
  exact ⟨fun h => ⟨h.1.1, h.1.2.1, h.2⟩,
    fun h => ⟨⟨h.1,h.2.1,ne_of_lt h.2.2⟩,h.2.2⟩⟩

theorem card_pairs (A : Finset ℕ) : (pairs A).card = C A.card := by
  let T := A.offDiag.filter fun u => ¬ u.1 < u.2
  have hT : T = (pairs A).image Prod.swap := by
    ext u
    constructor
    · intro h
      obtain ⟨hu, hn⟩ := mem_filter.mp h
      obtain ⟨hx,hy,hne⟩ := mem_offDiag.mp hu
      exact mem_image.mpr ⟨u.swap, mem_pairs.mpr ⟨hy,hx,show u.2 < u.1 by omega⟩,rfl⟩
    · intro h
      obtain ⟨v,hv,rfl⟩ := mem_image.mp h
      obtain ⟨hx,hy,hl⟩ := mem_pairs.mp hv
      exact mem_filter.mpr ⟨mem_offDiag.mpr ⟨hy,hx,(ne_of_lt hl).symm⟩,not_lt_of_ge hl.le⟩
  have he : (pairs A).card + T.card = A.offDiag.card :=
    card_filter_add_card_filter_not (s := A.offDiag) (fun u => u.1 < u.2)
  rw [hT, card_image_of_injective _ Prod.swap_injective, offDiag_card] at he
  unfold C
  rw [Nat.mul_sub, mul_one]
  omega

/-- Distances in the exceptional range. -/
def long (M d : ℕ) : Prop := M < 4*d ∧ 2*d ≤ M

instance (M d : ℕ) : Decidable (long M d) := by unfold long; infer_instance

def exceptional (M : ℕ) (A : Finset ℕ) :=
  (pairs A).filter fun u => long M (u.2 - u.1)

def adj (M x y : ℕ) : Prop := long M (y-x) ∨ long M (x-y)

instance (M x y : ℕ) : Decidable (adj M x y) := by unfold adj; infer_instance

theorem no_triangle {M x y z : ℕ}
    (hx : adj M x y) (hy : adj M x z) (hz : long M (z-y)) : False := by
  unfold adj long at hx hy
  unfold long at hz
  omega

/-- Mantel's bound in the distance graph. Every edge has at least one
endpoint outside the neighborhood of a fixed maximum-degree vertex. -/
theorem mantel (M : ℕ) (A : Finset ℕ) :
    (exceptional M A).card ≤ A.card ^ 2 / 4 := by
  by_cases h : A.Nonempty
  · let N (x : ℕ) := A.filter (adj M x)
    obtain ⟨x, _, hmax⟩ := A.exists_max_image (fun y => (N y).card) h
    let B := A.filter fun y => ¬ adj M x y
    let dir (u : ℕ × ℕ) : Σ _ : ℕ, ℕ :=
      if adj M x u.1 then ⟨u.2,u.1⟩ else ⟨u.1,u.2⟩
    let und (v : Σ _ : ℕ, ℕ) := (min v.1 v.2, max v.1 v.2)
    have hleft (u : ℕ × ℕ) (hu : u ∈ exceptional M A) : und (dir u) = u := by
      have hl := (mem_pairs.mp (mem_filter.mp hu).1).2.2.le
      unfold und dir
      split <;> simp [min_eq_left hl, max_eq_right hl, min_eq_right hl, max_eq_left hl]
    have hcard : (exceptional M A).card ≤ (B.sigma N).card := by
      apply card_le_card_of_injOn dir
      · intro u hu
        obtain ⟨hp,hd⟩ := mem_filter.mp hu
        obtain ⟨ha,hb,_⟩ := mem_pairs.mp hp
        simp only [mem_coe]
        unfold dir
        split
        · next hx =>
          exact mem_sigma.mpr ⟨mem_filter.mpr ⟨hb, fun h' => no_triangle hx h' hd⟩,
            mem_filter.mpr ⟨ha,Or.inr hd⟩⟩
        · next hx =>
          exact mem_sigma.mpr ⟨mem_filter.mpr ⟨ha,hx⟩,mem_filter.mpr ⟨hb,Or.inl hd⟩⟩
      · intro u hu v hv he
        exact (hleft u hu).symm.trans ((congrArg und he).trans (hleft v hv))
    have count : (N x).card + B.card = A.card :=
      card_filter_add_card_filter_not (s := A) (adj M x)
    calc
      _ ≤ (B.sigma N).card := hcard
      _ = ∑ y ∈ B, (N y).card := card_sigma _ _
      _ ≤ ∑ _y ∈ B, (N x).card := sum_le_sum fun y hy => hmax y (mem_filter.mp hy).1
      _ = B.card * (N x).card := by rw [sum_const, Nat.nsmul_eq_mul]
      _ ≤ A.card ^ 2 / 4 := by
        have ht := four_mul_le_sq_add (N x).card B.card
        rw [count, mul_assoc, mul_comm (N x).card B.card] at ht
        omega
  · rw [not_nonempty_iff_eq_empty.mp h]
    simp [exceptional, pairs]


/-- Number of eligible primes based on the level of the cofactor. -/
def primes (k r : ℕ) : Finset ℕ :=
  (range (k+1)).filter fun p => p.Prime ∧ 1 ≤ r ∧ (p=2 → 3 ≤ r) ∧ (p=3 → 2 ≤ r)

theorem mem_primes {p k r : ℕ} : p ∈ primes k r ↔
    p ≤ k ∧ p.Prime ∧ 1 ≤ r ∧ (p=2 → 3 ≤ r) ∧ (p=3 → 2 ≤ r) := by
  simp only [primes, mem_filter, mem_range, Nat.lt_succ_iff]

theorem prime_none {k r : ℕ} (hr : r < 1) : (primes k r).card = 0 := by
  apply card_eq_zero.mpr
  apply eq_empty_of_forall_notMem
  intro p hp
  exact hr.not_ge (mem_primes.mp hp).2.2.1

theorem prime_any (k r : ℕ) : (primes k r).card ≤ k-1 := by
  rw [← card_range (k-1)]
  apply card_le_card_of_injOn (fun p => p-2)
  · intro p hp
    obtain ⟨h, hpr, _⟩ := mem_primes.mp hp
    have hp2 := hpr.two_le
    exact mem_range.mpr (by dsimp only; omega)
  · intro p hp q hq he
    dsimp only at he
    have hp2 := (mem_primes.mp hp).2.1.two_le
    have hq2 := (mem_primes.mp hq).2.1.two_le
    omega

private theorem odd_prime {p k r : ℕ} (hp : p ∈ primes k r) (hn : p ≠ 2) :
    p ≤ k ∧ 3 ≤ p ∧ p%2 = 1 := by
  obtain ⟨h, hpr, _⟩ := mem_primes.mp hp
  have hp2 := hpr.two_le
  exact ⟨h,by omega,hpr.eq_two_or_odd.resolve_left hn⟩

private theorem odd_cap (k r : ℕ) :
    ((primes k r).erase 2).card ≤ (k-1)/2 := by
  rw [← card_range ((k-1)/2)]
  apply card_le_card_of_injOn (fun p => p/2-1)
  · intro p hp
    obtain ⟨hn,hm⟩ := mem_erase.mp hp
    obtain ⟨_,_,_⟩ := odd_prime hm hn
    exact mem_range.mpr (by dsimp only; omega)
  · intro p hp q hq he
    dsimp only at he
    obtain ⟨hn,hm⟩ := mem_erase.mp hp
    obtain ⟨hn',hm'⟩ := mem_erase.mp hq
    obtain ⟨_,_,_⟩ := odd_prime hm hn
    obtain ⟨_,_,_⟩ := odd_prime hm' hn'
    omega

theorem prime_odd {k r : ℕ} (hr : r < 3) : 2*(primes k r).card ≤ k-1 := by
  have he : 2 ∉ primes k r := fun hp => hr.not_ge ((mem_primes.mp hp).2.2.2.1 rfl)
  have h := odd_cap k r
  rw [erase_eq_of_notMem he] at h
  omega

theorem prime_short {k r : ℕ} (hk : 4 ≤ k) :
    4*(primes k r).card ≤ 3*(k-1) := by
  have h := odd_cap k r
  by_cases he : 2 ∈ primes k r
  · rw [card_erase_of_mem he] at h
    omega
  · rw [erase_eq_of_notMem he] at h
    omega

private theorem large_prime {p k r : ℕ} (hp : p ∈ primes k r) (hr : r < 2) :
    p ≤ k ∧ 5 ≤ p ∧ p%2 = 1 ∧ p%3 ≠ 0 := by
  obtain ⟨h,hpr,_,h₂,h₃⟩ := mem_primes.mp hp
  have ht : p ≠ 2 := by intro he; have := h₂ he; omega
  have hu : p ≠ 3 := fun he => hr.not_ge (h₃ he)
  have hp2 := hpr.two_le
  have ho := hpr.eq_two_or_odd.resolve_left ht
  exact ⟨h,by omega,ho,fun he =>
    hu ((hpr.dvd_iff_eq (by decide : 3 ≠ 1)).mp (Nat.dvd_of_mod_eq_zero he))⟩

theorem prime_thirds {k r : ℕ} (hr : r < 2) : 3*(primes k r).card ≤ k-1 := by
  have hc : (primes k r).card ≤ (k-1)/3 := by
    rw [← card_range ((k-1)/3)]
    apply card_le_card_of_injOn (fun p => p/3-1)
    · intro p hp
      obtain ⟨_,_,_,_⟩ := large_prime hp hr
      exact mem_range.mpr (by dsimp only; omega)
    · intro p hp q hq he
      dsimp only at he
      obtain ⟨_,_,_,_⟩ := large_prime hp hr
      obtain ⟨_,_,_,_⟩ := large_prime hq hr
      omega
  omega

theorem prime_half {k r : ℕ} (hr : r < 2) : (primes k r).card ≤ k/2-1 := by
  rw [← card_range (k/2-1)]
  apply card_le_card_of_injOn (fun p => p/2-2)
  · intro p hp
    obtain ⟨_,_,_,_⟩ := large_prime hp hr
    exact mem_range.mpr (by dsimp only; omega)
  · intro p hp q hq he
    dsimp only at he
    obtain ⟨_,_,_,_⟩ := large_prime hp hr
    obtain ⟨_,_,_,_⟩ := large_prime hq hr
    omega


def marked (w : ℕ → ℕ) (s M i : ℕ) : Finset ℕ :=
  (Ioc s (s+M)).filter fun a => i ≤ w a

def gap (S : Finset (ℕ × ℕ)) (d : ℕ) : ℕ :=
  (S.filter fun v => v.2-v.1 = d).card

theorem sum_gap (D : Finset ℕ) (S : Finset (ℕ × ℕ)) :
    ∑ d ∈ D, gap S d ≤ S.card := by
  unfold gap
  rw [sum_card_fiberwise_eq_card_filter S D (fun v => v.2-v.1)]
  exact card_filter_le _ _

/-- Count the first k−1 consecutive pairs of multiples of d. The tags
are their differences, so pairs counted at different d are distinct. -/
theorem gap_multiples {w : ℕ → ℕ}
    (hw : ∀ u v : ℕ, u ∣ v → 0 < v → w u ≤ w v)
    (s M : ℕ) {i d : ℕ} (hd : 0 < d) (hi : i ≤ w d) :
    M/d-1 ≤ gap (pairs (marked w s M i)) d := by
  let X (j : ℕ) := s/d*d + (j+1)*d
  have hm (j : ℕ) (hj : j+1 ≤ M/d) : X j ∈ marked w s M i := by
    have hstart : s < (s/d+1)*d := by
      exact (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self (s/d))
    have hs : s < X j := by
      rw [Nat.add_mul, one_mul] at hstart
      unfold X
      rw [Nat.add_mul, one_mul]
      omega
    have he : X j ≤ s+M :=
      Nat.add_le_add (Nat.div_mul_le_self s d)
        ((Nat.mul_le_mul_right d hj).trans (Nat.div_mul_le_self M d))
    have hv : d ∣ X j :=
      Nat.dvd_add (dvd_mul_left d (s/d)) (dvd_mul_left d (j+1))
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hs,he⟩,
      hi.trans (hw d (X j) hv (Nat.zero_le s |>.trans_lt hs))⟩
  apply le_card_of_inj_on_range (fun j => (X j, X (j+1)))
  · intro j hj
    have add : X (j+1) = X j + d := by
      simp only [X, Nat.add_mul, one_mul, Nat.add_assoc]
    exact mem_filter.mpr ⟨mem_pairs.mpr ⟨hm j (by omega),hm (j+1) (by omega),
      show X j < X (j+1) by omega⟩, show X (j+1)-X j = d by omega⟩
  · intro a _ b _ he
    have h : X a = X b := congrArg Prod.fst he
    have h' : (a+1)*d = (b+1)*d := Nat.add_left_cancel h
    exact Nat.succ.inj (Nat.eq_of_mul_eq_mul_right hd h')

theorem gap_exceptional {M d : ℕ} (A : Finset ℕ) (hl : long M d) :
    gap (exceptional M A) d = gap (pairs A) d := by
  unfold gap exceptional
  congr 1
  ext v
  simp only [mem_filter]
  exact ⟨fun h => ⟨h.1.1,h.2⟩, fun h => ⟨⟨h.1,h.2.symm ▸ hl⟩,h.2⟩⟩

/-- Two disjoint subintervals with floor(M/2) consecutive sites each.
For odd M we can leave the rightmost site unused. -/
theorem half (w : ℕ → ℕ) (s M i : ℕ) :
    ∃ t : ℕ, (marked w t (M/2) i).card ≤ (marked w s M i).card/2 := by
  let A := marked w s (M/2) i
  let B := marked w (s+M/2) (M/2) i
  have dis : Disjoint A B := by
    apply disjoint_left.mpr
    intro u hu hv
    exact (mem_Ioc.mp (mem_filter.mp hv).1).1.not_ge (mem_Ioc.mp (mem_filter.mp hu).1).2
  have sub : A ∪ B ⊆ marked w s M i := by
    intro u hu
    simp only [A,B,marked,mem_union,mem_filter,mem_Ioc] at hu ⊢
    omega
  have h := card_le_card sub
  rw [card_union_of_disjoint dis] at h
  by_cases ha : A.card ≤ (marked w s M i).card/2
  · exact ⟨s,ha⟩
  · exact ⟨s+M/2,show B.card ≤ (marked w s M i).card/2 by omega⟩


/-- Convert the same three levels to the prime cutoffs in each row
of the threshold table. -/
def rank (δ r : ℕ) : ℕ :=
  if r = 0 then 0 else if 6 ≤ δ then 3 else if 2 ≤ δ then r+1 else r

/-- A record (a,d), with p = a/d. -/
def Record (δ M : ℕ) (w : ℕ → ℕ) (u : ℕ × ℕ) : Prop :=
  0 < u.2 ∧ u.1 ≤ M ∧ ∃ p : ℕ, u.1 = p * u.2 ∧ p.Prime ∧
    1 ≤ rank δ (w u.2) ∧ (p=2 → 3 ≤ rank δ (w u.2)) ∧ (p=3 → 2 ≤ rank δ (w u.2))

theorem card_by_cofactor {δ M : ℕ} {w : ℕ → ℕ} {U : Finset (ℕ × ℕ)}
    (hU : ∀ u ∈ U, Record δ M w u) :
    U.card ≤ ∑ d ∈ Ioc 0 M, (primes (M/d) (rank δ (w d))).card := by
  let f (u : ℕ × ℕ) : Σ _ : ℕ, ℕ := ⟨u.2,u.1/u.2⟩
  let P (d : ℕ) := primes (M/d) (rank δ (w d))
  have recov (u : ℕ × ℕ) (hu : u ∈ U) : u.1/u.2*u.2 = u.1 := by
    obtain ⟨_,_,p,he,_⟩ := hU u hu
    exact Nat.div_mul_cancel (he.symm ▸ (dvd_mul_left _ p) : u.2 ∣ u.1)
  change U.card ≤ ∑ d ∈ Ioc 0 M, (P d).card
  rw [← card_sigma (σ := fun _ => ℕ)]
  apply card_le_card_of_injOn f
  · intro u hu
    obtain ⟨hd,hM,p,he,hp,h₁,h₂,h₃⟩ := hU u hu
    have hm : p * u.2 ≤ M := he ▸ hM
    have hle : u.2 ≤ M := (Nat.le_mul_of_pos_left _ hp.pos).trans hm
    apply mem_sigma.mpr
    refine ⟨mem_Ioc.mpr ⟨hd,hle⟩,?_⟩
    change u.1/u.2 ∈ primes (M/u.2) (rank δ (w u.2))
    rw [he,Nat.mul_div_cancel _ hd]
    exact mem_primes.mpr ⟨(Nat.le_div_iff_mul_le hd).mpr hm,hp,h₁,h₂,h₃⟩
  · intro u hu v hv he
    have h2 : u.2 = v.2 := congrArg Sigma.fst he
    have h1 : u.1/u.2 = v.1/v.2 := congrArg (fun a : Σ _ : ℕ, ℕ => a.2) he
    exact Prod.ext (by rw [← recov u hu, ← recov v hv, h1, h2]) h2

private theorem local_first {k r a b c l h : ℕ}
    (ha : 1 ≤ r → k-1 ≤ a) (hb : 2 ≤ r → k-1 ≤ b)
    (hc : 3 ≤ r → k-1 ≤ c) (hl : 2 ≤ k → k < 4 → c ≤ l)
    (hh : 1 ≤ r → k/2-1 ≤ h) :
    12*(primes k (rank 1 r)).card ≤ 4*a + 2*b + 3*c + 3*l ∧
    12*(primes k (rank 1 r)).card ≤ 12*h + 6*b + 3*c + 3*l := by
  have he : rank 1 r = r := by unfold rank; split <;> simp_all
  rw [he]
  by_cases h1 : 1 ≤ r
  · specialize ha h1
    specialize hh h1
    by_cases h2 : 2 ≤ r
    · specialize hb h2
      by_cases h3 : 3 ≤ r
      · specialize hc h3
        have hp := prime_any k r
        by_cases h4 : 4 ≤ k
        · have := prime_short (r := r) h4
          omega
        · by_cases hk : 2 ≤ k
          · specialize hl hk (by omega)
            omega
          · omega
      · have := prime_odd (k := k) (r := r) (by omega)
        omega
    · have := prime_thirds (k := k) (r := r) (by omega)
      have := prime_half (k := k) (r := r) (by omega)
      omega
  · rw [prime_none (by omega)]
    omega

private theorem local_rest {δ k r a b : ℕ}
    (ha : 1 ≤ r → k-1 ≤ a) (hb : 2 ≤ r → k-1 ≤ b) :
    (2 ≤ δ → δ < 6 → 2*(primes k (rank δ r)).card ≤ a+b) ∧
    (6 ≤ δ → (primes k (rank δ r)).card ≤ a) := by
  have hp := prime_any k (rank δ r)
  by_cases h1 : 1 ≤ r
  · specialize ha h1
    refine ⟨?_,fun _ => hp.trans ha⟩
    intro h2 h6
    by_cases h3 : 2 ≤ r
    · specialize hb h3
      omega
    · have hr : rank δ r < 3 := by
        rw [rank, if_neg (by omega), if_neg (by omega), if_pos h2]
        omega
      have := prime_odd (k := k) hr
      omega
  · have hr : rank δ r = 0 := by simp [rank,show r = 0 by omega]
    rw [hr, prime_none (by omega)]
    omega


/-- The record bound with denominators cleared. In the first line
the common term 3·(z²/4) incorporates the Mantel deduction. -/
def Bound (δ x y z n : ℕ) : Prop :=
  if δ = 1 then
    12*n ≤ min (4*C x + 2*C y + 3*C z) (12*C (x/2) + 6*C y + 3*C z) + 3*(z^2/4)
  else if δ < 6 then 2*n ≤ C x + C y
  else n ≤ C x

/-- Quantitative record estimate, independent of the shift s. -/
theorem record_bound {δ M : ℕ} (hδ : 0 < δ) {w : ℕ → ℕ}
    (hw : ∀ u v : ℕ, u ∣ v → 0 < v → w u ≤ w v)
    (s : ℕ) {U : Finset (ℕ × ℕ)} (hU : ∀ u ∈ U, Record δ M w u) :
    Bound δ (marked w s M 1).card (marked w s M 2).card (marked w s M 3).card U.card := by
  let D := Ioc 0 M
  let X := marked w s M 1
  let Y := marked w s M 2
  let Z := marked w s M 3
  let L := exceptional M Z
  let a := gap (pairs X)
  let b := gap (pairs Y)
  let c := gap (pairs Z)
  let l := gap L
  have hX : ∑ d ∈ D, a d ≤ C X.card := (sum_gap D (pairs X)).trans_eq (card_pairs X)
  have hY : ∑ d ∈ D, b d ≤ C Y.card := (sum_gap D (pairs Y)).trans_eq (card_pairs Y)
  have ha (d : ℕ) (hd : d ∈ D) (hi : 1 ≤ w d) : M/d-1 ≤ a d :=
    gap_multiples hw s M (mem_Ioc.mp hd).1 hi
  have hb (d : ℕ) (hd : d ∈ D) (hi : 2 ≤ w d) : M/d-1 ≤ b d :=
    gap_multiples hw s M (mem_Ioc.mp hd).1 hi
  have hn := card_by_cofactor hU
  change Bound δ X.card Y.card Z.card U.card
  unfold Bound
  split
  · next h1 =>
    subst δ
    let n (d : ℕ) := (primes (M/d) (rank 1 (w d))).card
    change U.card ≤ ∑ d ∈ D, n d at hn
    obtain ⟨t,ht⟩ := half w s M 1
    let H := marked w t (M/2) 1
    let h := gap (pairs H)
    have hH : ∑ d ∈ D, h d ≤ C (X.card/2) :=
      (sum_gap D (pairs H)).trans ((card_pairs H).le.trans (C_mono ht))
    have hZ : ∑ d ∈ D, c d ≤ C Z.card := (sum_gap D (pairs Z)).trans_eq (card_pairs Z)
    have hL : ∑ d ∈ D, l d ≤ Z.card^2/4 := (sum_gap D L).trans (mantel M Z)
    have each (d : ℕ) (hd : d ∈ D) :
        12*n d ≤ 4*a d + 2*b d + 3*c d + 3*l d ∧
        12*n d ≤ 12*h d + 6*b d + 3*c d + 3*l d := by
      have hd' := (mem_Ioc.mp hd).1
      apply local_first (ha d hd) (hb d hd) (gap_multiples hw s M hd')
      · intro h2 h4
        have hl : long M d :=
          ⟨(Nat.div_lt_iff_lt_mul hd').mp h4, (Nat.le_div_iff_mul_le hd').mp h2⟩
        exact (gap_exceptional Z hl).symm.le
      · intro hi
        have he : M/d/2 = M/2/d := by rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, Nat.mul_comm d]
        rw [he]
        exact gap_multiples hw t (M/2) hd' hi
    have first := sum_le_sum (s := D) (fun d hd => (each d hd).1)
    have second := sum_le_sum (s := D) (fun d hd => (each d hd).2)
    simp only [sum_add_distrib, ← mul_sum] at first second
    omega
  · next h1 =>
    let n (d : ℕ) := (primes (M/d) (rank δ (w d))).card
    change U.card ≤ ∑ d ∈ D, n d at hn
    have each (d : ℕ) (hd : d ∈ D) :
        (2 ≤ δ → δ < 6 → 2*n d ≤ a d + b d) ∧ (6 ≤ δ → n d ≤ a d) :=
      local_rest (ha d hd) (hb d hd)
    split
    · next h6 =>
      have second := sum_le_sum (s := D) (fun d hd => (each d hd).1 (by omega) h6)
      simp only [sum_add_distrib, ← mul_sum] at second
      omega
    · next h6 =>
      exact hn.trans ((sum_le_sum (fun d hd => (each d hd).2 (by omega))).trans hX)



open Erdos708.IntegralBound
noncomputable section

def score (P : Finset ℕ) (z : ℕ → ℝ) (a : ℕ) : ℝ :=
  Root.layer (hotCapped P z a)

theorem score_mono (P : Finset ℕ) (z : ℕ → ℝ) (nn : ∀ p ∈ P, 0 ≤ z p)
    (u v : ℕ) (dv : u ∣ v) (hv : 0 < v) : score P z u ≤ score P z v := by
  have hu : 0 < u := Nat.pos_of_dvd_of_pos dv hv
  have h := hotCapped_mono P z nn u v hu hv dv
  exact min_le_min le_rfl (max_le_max (sub_le_sub h le_rfl) le_rfl)

def level (x : ℝ) : ℕ :=
  if 5/8 ≤ x then 3 else if 1/2 ≤ x then 2 else if 1/4 ≤ x then 1 else 0

theorem level_one (x : ℝ) : 1 ≤ level x ↔ 1/4 ≤ x := by
  unfold level
  split_ifs with h₁ h₂ h₃
  · exact iff_of_true (by decide) (le_trans (by norm_num) h₁)
  · exact iff_of_true (by decide) (le_trans (by norm_num) h₂)
  · exact iff_of_true (by decide) h₃
  · exact iff_of_false (by decide) h₃

theorem level_two (x : ℝ) : 2 ≤ level x ↔ 1/2 ≤ x := by
  unfold level
  split_ifs with h₁ h₂ h₃
  · exact iff_of_true (by decide) (le_trans (by norm_num) h₁)
  · exact iff_of_true (by decide) h₂
  · exact iff_of_false (by decide) h₂
  · exact iff_of_false (by decide) h₂

theorem level_three (x : ℝ) : 3 ≤ level x ↔ 5/8 ≤ x := by
  unfold level
  split_ifs with h₁ h₂ h₃
  · exact iff_of_true (by decide) h₁
  all_goals exact iff_of_false (by decide) h₁

theorem level_mono : Monotone level := by
  intro x y h
  change (if 5/8 ≤ x then 3 else if 1/2 ≤ x then 2 else if 1/4 ≤ x then 1 else 0) ≤ level y
  split_ifs with h₁ h₂ h₃
  · exact (level_three y).mpr (h₁.trans h)
  · exact (level_two y).mpr (h₂.trans h)
  · exact (level_one y).mpr (h₃.trans h)
  · exact Nat.zero_le _

def threshold (δ p : ℕ) : ℝ :=
  if p = 2 ∧ δ = 1 then 5/8
  else if (p = 2 ∧ δ < 6) ∨ (p = 3 ∧ δ = 1) then 1/2 else 1/4

theorem threshold_rank {δ p : ℕ} {x : ℝ} (hδ : 0 < δ) (ht : threshold δ p ≤ x) :
    1 ≤ rank δ (level x) ∧ (p=2 → 3 ≤ rank δ (level x)) ∧
      (p=3 → 2 ≤ rank δ (level x)) := by
  unfold threshold at ht
  split_ifs at ht with h₁ h₂
  · have := (level_three x).mpr ht
    unfold rank
    split_ifs <;> omega
  · have := (level_two x).mpr ht
    unfold rank
    split_ifs <;> omega
  · have := (level_one x).mpr ht
    unfold rank
    split_ifs <;> omega

/-- The actual record condition of the supplement, tested on (a,d). -/
def IsRecord (δ M : ℕ) (P : Finset ℕ) (z : ℕ → ℝ) (u : ℕ × ℕ) : Prop :=
  0 < u.2 ∧ u.1 ≤ M ∧ ∃ p : ℕ, u.1 = p * u.2 ∧ p.Prime ∧
    threshold δ p ≤ score P z u.2

def N (P : Finset ℕ) (z : ℕ → ℝ) (s M : ℕ) (t : ℝ) : ℕ :=
  ((Ioc s (s+M)).filter fun a => t ≤ score P z a).card

/-- Lemma 6 for the actual capped valuation sum on a shifted interval. -/
theorem capped_record_bound {δ M : ℕ} (hδ : 0 < δ) {P : Finset ℕ} {z : ℕ → ℝ}
    (nn : ∀ p ∈ P, 0 ≤ z p)
    (s : ℕ) {U : Finset (ℕ × ℕ)} (hU : ∀ u ∈ U, IsRecord δ M P z u) :
    Bound δ (N P z s M (1/4)) (N P z s M (1/2)) (N P z s M (5/8)) U.card := by
  let w (d : ℕ) := level (score P z d)
  have hw (u v : ℕ) (hu : u ∣ v) (hv : 0 < v) : w u ≤ w v :=
    level_mono (score_mono P z nn u v hu hv)
  have hu (u : ℕ × ℕ) (h : u ∈ U) : Record δ M w u := by
    obtain ⟨hd,hM,p,he,hp,ht⟩ := hU u h
    exact ⟨hd,hM,p,he,hp,threshold_rank hδ ht⟩
  simpa only [marked, N, w, level_one, level_two, level_three] using record_bound hδ hw s hu

end
end Erdos708.Records17
