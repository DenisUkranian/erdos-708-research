import StrictBound

/-!
# Comparing capped weights by sampling
-/

/-! ## Cap Shift Coin -/

/-! A rational expectation over independent layer coins. We average by recursion,
so the denominators do not have to divide the scale of the LP vertex. -/
namespace Erdos708.IntegralBound.CapShift

def block (D : Int) (w n : Nat) := min D ((n : Int) * w)

theorem block_nonneg {D : Int} (hd : 0 ≤ D) (w n : Nat) : 0 ≤ block D w n :=
  le_min hd (mul_nonneg (by simp) (by simp))

theorem block_mono (D : Int) (w : Nat) : Monotone (block D w) :=
  fun _ _ h => min_le_min le_rfl (mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr h) (by simp))

def coin (D : Int) (w : Nat) : Nat → (Int → ℚ) → Int → ℚ
  | 0, f => f
  | n+1, f => fun t =>
    (coin D w n f t + coin D w n f (t + (block D w (n+1) - block D w n))) / 2

def avg (D : Int) (z : Nat → Nat) (x : Nat) : List Nat → (Int → ℚ) → ℚ
  | [], f => f 0
  | p :: ps, f => avg D z x ps (coin D (z p) (x.factorization p) f)

variable {D : Int} {w : Nat} {z : Nat → Nat} {x : Nat}

theorem coin_add (D : Int) (w n : Nat) (f g : Int → ℚ) :
    coin D w n (fun s => f s + g s) = fun s => coin D w n f s + coin D w n g s := by
  induction n with
  | zero => rfl
  | succ n ih => funext t; simp only [coin, ih]; ring

theorem coin_const (D : Int) (w n : Nat) (c : ℚ) :
    coin D w n (fun _ => c) = fun _ => c := by
  induction n with
  | zero => rfl
  | succ n ih => funext t; simp only [coin, ih]; ring

theorem coin_mono (D : Int) (w n : Nat) {f g : Int → ℚ} (h : ∀ t, f t ≤ g t) :
    ∀ t, coin D w n f t ≤ coin D w n g t := by
  induction n with
  | zero => exact h
  | succ n ih =>
    intro t
    simp only [coin]
    exact div_le_div_of_nonneg_right (add_le_add (ih _) (ih _)) (by norm_num)

theorem coin_rising (D : Int) (w : Nat) {f : Int → ℚ} (h : Monotone f) (n : Nat) :
    Monotone (coin D w n f) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    intro a b hab
    simp only [coin]
    exact div_le_div_of_nonneg_right (add_le_add (ih hab) (ih (by omega))) (by norm_num)

theorem coin_inc (D : Int) (w : Nat) {f : Int → ℚ} (h : Monotone f) (n : Nat) (s : Int) :
    coin D w n f s ≤ coin D w (n+1) f s := by
  have le : block D w n ≤ block D w (n+1) := block_mono D w (Nat.le_succ n)
  have ht := coin_rising D w h n
    (show s ≤ s + (block D w (n+1) - block D w n) by omega)
  rw [coin]
  linarith

theorem avg_add (D : Int) (z : Nat → Nat) (x : Nat) (ps : List Nat) (f g : Int → ℚ) :
    avg D z x ps (fun s => f s + g s) = avg D z x ps f + avg D z x ps g := by
  induction ps generalizing f g with
  | nil => rfl
  | cons p ps ih => simp only [avg, coin_add, ih]

theorem avg_const (D : Int) (z : Nat → Nat) (x : Nat) (ps : List Nat) (c : ℚ) :
    avg D z x ps (fun _ => c) = c := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp only [avg, coin_const, ih]

theorem avg_sub (D : Int) (z : Nat → Nat) (x : Nat) (ps : List Nat) (f g : Int → ℚ) :
    avg D z x ps (fun s => f s - g s) = avg D z x ps f - avg D z x ps g := by
  apply eq_sub_iff_add_eq.mpr
  rw [← avg_add]
  simp only [sub_add_cancel]

theorem avg_mono (D : Int) (z : Nat → Nat) (x : Nat) (ps : List Nat)
    {f g : Int → ℚ} (h : ∀ s, f s ≤ g s) : avg D z x ps f ≤ avg D z x ps g := by
  induction ps generalizing f g with
  | nil => exact h 0
  | cons p ps ih => exact ih (coin_mono D _ _ h)

theorem avg_nonneg (D : Int) (z : Nat → Nat) (x : Nat) (ps : List Nat)
    {f : Int → ℚ} (h : ∀ s, 0 ≤ f s) : 0 ≤ avg D z x ps f := by
  simpa only [avg_const] using avg_mono D z x ps (f := fun _ => 0) h

/-- A linear inequality for a pair of complementary block samples. -/
theorem coin_pair (hd : 0 ≤ D) (w n : Nat) (f g : Int → ℚ) (C : ℚ) (t u : Int)
    (h : ∀ s, 0 ≤ s → s ≤ block D w n → f (t+s) + g (u+(block D w n-s)) ≤ C) :
    coin D w n f t + coin D w n g u ≤ C := by
  induction n generalizing t u with
  | zero =>
    have bz : block D w 0 = 0 := by simp [block, hd]
    simpa only [coin, bz, sub_zero, add_zero] using h 0 le_rfl bz.ge
  | succ n ih =>
    let v := block D w (n+1) - block D w n
    have le : block D w n ≤ block D w (n+1) := block_mono D w (Nat.le_succ n)
    have a := ih t (u+v) (by
      intro s h0 hv
      rw [show u+v+(block D w n-s) = u+(block D w (n+1)-s) by dsimp [v]; omega]
      exact h s h0 (by omega))
    have b := ih (t+v) u (by
      intro s h0 hv
      have q := h (v+s) (by dsimp [v]; omega) (by dsimp [v]; omega)
      rw [show block D w (n+1)-(v+s) = block D w n-s by dsimp [v]; omega,
        ← add_assoc] at q
      exact q)
    simp only [coin]
    dsimp only [v] at a b
    linarith

theorem cap_cons (D : Int) (z : Nat → Nat) (x p : Nat) (ps : List Nat) :
    siteCap D (p::ps) z x = block D (z p) (x.factorization p) + siteCap D ps z x := rfl

theorem avg_pair (hd : 0 ≤ D) (z : Nat → Nat) (x : Nat) (ps : List Nat)
    (f g : Int → ℚ) (C : ℚ)
    (h : ∀ s, 0 ≤ s → s ≤ siteCap D ps z x → f s + g (siteCap D ps z x-s) ≤ C) :
    avg D z x ps f + avg D z x ps g ≤ C := by
  induction ps generalizing f g with
  | nil => simpa [siteCap, avg] using h 0 le_rfl (by simp [siteCap])
  | cons p ps ih =>
    rw [cap_cons] at h
    apply ih (coin D (z p) (x.factorization p) f) (coin D (z p) (x.factorization p) g)
    intro t h0 ht
    apply coin_pair hd
    intro s hs hle
    rw [show siteCap D ps z x-t+(block D (z p) (x.factorization p)-s) =
        block D (z p) (x.factorization p)+siteCap D ps z x-(t+s) by omega]
    exact h _ (by omega) (by omega)

end Erdos708.IntegralBound.CapShift

/-! ## Cap Shift Tally -/

/-! Sums over shifted multiples and the one-dimensional input to the comparison. -/
namespace Erdos708.IntegralBound.CapShift
open Finset
open scoped Classical

def multiples (s M d : Nat) := (Ioc s (s+M)).filter (fun x => d ∣ x)

def tally (s M d : Nat) (g : Nat → ℚ) := ∑ i ∈ multiples s M d, g i

noncomputable def mask (P : Nat → Prop) (g : Nat → ℚ) (i : Nat) := if P i then g i else 0

theorem tally_add (s M d : Nat) (f g : Nat → ℚ) :
    tally s M d (fun i => f i + g i) = tally s M d f + tally s M d g :=
  sum_add_distrib

theorem tally_mono (s M d : Nat) {f g : Nat → ℚ} (le : ∀ i, f i ≤ g i) :
    tally s M d f ≤ tally s M d g := sum_le_sum fun i _ => le i

theorem tally_one (s M : Nat) (g : Nat → ℚ) :
    tally s M 1 g = ∑ i ∈ Ioc s (s+M), g i := by
  simp [tally, multiples]

theorem tally_levels (s M d p L : Nat) (hi : s + M ≤ L)
    (pp : Nat.Prime p) (cp : d.Coprime p) (f : Nat → Nat → ℚ) :
    tally s M d (fun i => f i (i.factorization p)) =
      tally s M d (fun i => f i 0) +
      ∑ j ∈ range L, tally s M (d*p^(j+1)) (fun i => f i (j+1) - f i j) := by
  have point (i : Nat) (hm : i ∈ multiples s M d) :
      f i (i.factorization p) = f i 0 +
        ∑ j ∈ range L, if d*p^(j+1) ∣ i then f i (j+1) - f i j else 0 := by
    obtain ⟨hi',hd⟩ := mem_filter.mp hm
    obtain ⟨lo,le⟩ := mem_Ioc.mp hi'
    have nn : i ≠ 0 := by omega
    have eq : (range L).filter (fun j => d*p^(j+1) ∣ i) = range (i.factorization p) := by
      ext j
      rw [mem_filter, mem_range, mem_range]
      have iff : d*p^(j+1) ∣ i ↔ j+1 ≤ i.factorization p := by
        rw [← pp.pow_dvd_iff_le_factorization nn]
        exact ⟨fun h => dvd_of_mul_left_dvd h,
          fun h => (cp.pow_right (j+1)).mul_dvd_of_dvd_of_dvd hd h⟩
      rw [iff]
      have := Nat.factorization_lt p nn
      omega
    rw [← sum_filter, eq, sum_range_sub]
    ring
  unfold tally
  rw [sum_congr rfl point, sum_add_distrib, sum_comm (s := multiples s M d)]
  congr 1
  apply sum_congr rfl
  intro j _
  rw [← sum_filter]
  have eq : (multiples s M d).filter (fun i => d*p^(j+1) ∣ i) = multiples s M (d*p^(j+1)) := by
    ext i
    simp only [multiples, mem_filter]
    exact ⟨fun h => ⟨h.1.1,h.2⟩, fun h => ⟨⟨h.1,dvd_of_mul_right_dvd h.2⟩,h.2⟩⟩
  rw [eq]

theorem quotient_lower (s M d : Nat) (pos : 0 < d) (g : Nat → ℚ) (nn : ∀ i, 0 ≤ g i) :
    (∑ i ∈ Ioc (s/d) (s/d + M/d), g (d*i)) ≤ tally s M d g := by
  let J := Ioc (s/d) (s/d + M/d)
  have incl : J.image (fun i => d*i) ⊆ multiples s M d := by
    intro y hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
    obtain ⟨lo,up⟩ := mem_Ioc.mp hi
    apply mem_filter.mpr
    refine ⟨mem_Ioc.mpr ⟨?_,?_⟩, dvd_mul_right d i⟩
    · rw [mul_comm, ← Nat.div_lt_iff_lt_mul pos]
      exact lo
    · have h := Nat.mul_le_mul_left d up
      rw [Nat.mul_add] at h
      exact h.trans (Nat.add_le_add (Nat.mul_div_le s d) (Nat.mul_div_le M d))
  have h := sum_le_sum_of_subset_of_nonneg incl (fun i _ _ => nn i)
  rw [sum_image (by intro a _ b _ e; exact Nat.eq_of_mul_eq_mul_left pos e :
    Set.InjOn (fun i => d*i) ↑J)] at h
  exact h

theorem quotient_source (M d : Nat) (pos : 0 < d) (g : Nat → ℚ) :
    tally 0 M d g = ∑ i ∈ Ioc 0 (M/d), g (d*i) := by
  have eq : multiples 0 M d = (Ioc 0 (M/d)).image (fun i => d*i) := by
    ext y
    simp only [multiples, mem_filter, mem_Ioc, zero_add, mem_image]
    constructor
    · rintro ⟨⟨lo,up⟩,i,rfl⟩
      refine ⟨i,⟨Nat.pos_of_mul_pos_left lo, (Nat.le_div_iff_mul_le pos).mpr ?_⟩,rfl⟩
      rwa [mul_comm]
    · rintro ⟨i,⟨lo,up⟩,rfl⟩
      refine ⟨⟨Nat.mul_pos pos lo, ?_⟩, dvd_mul_right d i⟩
      rw [mul_comm]
      exact (Nat.le_div_iff_mul_le pos).mp up
  rw [tally, eq, sum_image (by intro a _ b _ e; exact Nat.eq_of_mul_eq_mul_left pos e :
    Set.InjOn (fun i => d*i) ↑(Ioc 0 (M/d)))]

theorem constant_transfer (s M d : Nat) (pos : 0 < d) (c : ℚ) (nn : 0 ≤ c) :
    tally 0 M d (fun _ => c) ≤ tally s M d (fun _ => c) := by
  rw [quotient_source _ _ pos]
  apply le_trans _ (quotient_lower s M d pos _ (fun _ => nn))
  simp

/-- The probability of one specified outcome at bases in ps. -/
def prob (ps : List Nat) (i : Nat) : ℚ :=
  (ps.map (fun p => (1/2 : ℚ) ^ (i.factorization p))).prod

def large (r i : Nat) := ∃ q, Nat.Prime q ∧ r ≤ q ∧ q ∣ i

/-- A scalar, price-independent form of the shifted comparison. -/
def Scalar : Prop :=
  ∀ (s N r : Nat) (ps : List Nat), ps.Nodup →
    (∀ p ∈ ps, Nat.Prime p ∧ p < r) →
    (∑ i ∈ Ioc 0 N, mask (large r) (prob ps) i) ≤
      ∑ i ∈ Ioc s (s+N), prob ps i

theorem prob_nn (ps : List Nat) (i : Nat) : 0 ≤ prob ps i := by
  induction ps with
  | nil => exact zero_le_one
  | cons p ps ih =>
    change 0 ≤ (1/2 : ℚ)^(i.factorization p) * prob ps i
    positivity

theorem prob_mul (ps : List Nat) (a b : Nat) (ha : 0 < a) (hb : 0 < b) :
    prob ps (a*b) = prob ps a * prob ps b := by
  induction ps with
  | nil => simp [prob]
  | cons p ps ih =>
    simp only [prob, List.map_cons, List.prod_cons] at ih ⊢
    rw [Nat.factorization_mul ha.ne' hb.ne', Finsupp.add_apply, pow_add] at *
    rw [ih]
    ring

end Erdos708.IntegralBound.CapShift

/-! ## Cap Shift Distribution -/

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

/-! ## Cap Shift Edges -/

/-! Full increments and increments after deleting the two leading bases'
mutual interaction. The pointwise estimates below involve no shift hypothesis. -/
namespace Erdos708.IntegralBound.CapShift

def inc (D w t : Int) : ℚ := incr D w t
def cost (D t : Int) : ℚ := hinge D t
def weight (D : Int) (z : Nat → Nat) (x p : Nat) :=
  block D (z p) (x.factorization p)

def sample (D : Int) (z : Nat → Nat) (x : Nat) : List Nat → ℚ
  | [] => 0
  | p :: ps => avg D z x ps (inc D (weight D z x p)) + sample D z x ps

/-- Delete the largest base present before taking the average. -/
def drop (D : Int) (z : Nat → Nat) (x : Nat) : List Nat → (Int → ℚ) → ℚ
  | [], f => f 0
  | p :: ps, f => if p ∣ x then avg D z x ps f else drop D z x ps f

/-- Drop only the interaction between the first two present bases. -/
def cut (D : Int) (z : Nat → Nat) (x : Nat) : List Nat → ℚ
  | [] => 0
  | p :: ps => drop D z x ps (inc D (weight D z x p)) +
    if p ∣ x then sample D z x ps else cut D z x ps

variable {D : Int} {z : Nat → Nat} {x p : Nat}

theorem weight_bounds (hd : 0 ≤ D) (z : Nat → Nat) (x p : Nat) :
    0 ≤ weight D z x p ∧ weight D z x p ≤ D :=
  ⟨block_nonneg hd _ _, min_le_left _ _⟩

theorem no_weight (hd : 0 ≤ D) (z : Nat → Nat) (hx : ¬p ∣ x) :
    weight D z x p = 0 := by
  simp [weight, block, Nat.factorization_eq_zero_of_not_dvd hx, hd]

theorem cap_step (D : Int) (z : Nat → Nat) (x p : Nat) (ps : List Nat) :
    siteCap D (p::ps) z x = weight D z x p + siteCap D ps z x := rfl

theorem cap_nonneg (hd : 0 ≤ D) (z : Nat → Nat) (x : Nat) (ps : List Nat) :
    0 ≤ siteCap D ps z x := by
  induction ps with
  | nil => exact le_refl 0
  | cons p ps ih => rw [cap_step]; exact add_nonneg (weight_bounds hd z x p).1 ih

theorem drop_zero (D : Int) (z : Nat → Nat) (x : Nat) (ps : List Nat) :
    drop D z x ps (inc D 0) = 0 := by
  have eq : inc D 0 = fun _ => 0 := by funext s; simp [inc,incr]
  rw [eq]
  induction ps with
  | nil => rfl
  | cons p ps ih => simp only [drop, avg_const, ih, ite_self]

theorem sample_upper (hd : 0 ≤ D) (z : Nat → Nat) (x : Nat) (ps : List Nat) :
    2 * sample D z x ps ≤ 2 * cost D (siteCap D ps z x) - (siteWeight D ps z x : ℚ) := by
  induction ps with
  | nil => simp [cost, siteCap, siteWeight, sample, capped, hinge, hd]
  | cons p ps ih =>
    let t := siteCap D ps z x
    let v := weight D z x p
    have hv := weight_bounds hd z x p
    have pair : 2 * avg D z x ps (inc D v) ≤
        2 * (cost D (v+t) - cost D t) - ((capped D (v+t) : ℚ) - capped D t) := by
      rw [two_mul]
      apply avg_pair hd
      intro s hs hst
      have step := complement_gap D t s v hs hst hv.1 hv.2
      change (incr D v s : ℚ) + (incr D v (t-s) : ℚ) ≤ _
      have hh : incr D v s + incr D v (t-s) ≤
          2 * (hinge D (v+t)-hinge D t) - (capped D (v+t) - capped D t) := by
        rw [add_comm v t]
        unfold incr at step ⊢
        omega
      unfold cost
      exact_mod_cast hh
    unfold siteWeight at ih ⊢
    rw [sample, cap_step]
    dsimp only [t,v] at pair
    linarith

theorem sample_chord (hd : 0 ≤ D) (z : Nat → Nat) (x : Nat) (ps : List Nat) :
    2 * avg D z x ps (cost D) ≤ sample D z x ps := by
  induction ps with
  | nil => simp [avg, cost, hinge, hd, sample]
  | cons p ps ih =>
    let v := weight D z x p
    let g := coin D (z p) (x.factorization p) (cost D)
    have chord (t : Int) : g t + g t ≤ inc D v t + (cost D t + cost D t) := by
      apply coin_pair hd
      intro s hs hs'
      change s ≤ v at hs'
      change cost D (t+s) + cost D (t+(v-s)) ≤ _
      have hi : hinge D (t+s) + hinge D (t+(v-s)) ≤
          incr D v t + (hinge D t + hinge D t) := by unfold incr hinge; omega
      unfold cost inc
      exact_mod_cast hi
    have top := avg_mono D z x ps chord
    simp only [avg_add] at top
    rw [sample, avg]
    dsimp only [g, v] at top
    linarith

private theorem avg_lower (hd : 0 ≤ D) (z : Nat → Nat) (x : Nat) (ps : List Nat)
    (f g : Int → ℚ) (C : ℚ)
    (h : ∀ s, 0 ≤ s → s ≤ siteCap D ps z x → C ≤ f s + g (siteCap D ps z x-s)) :
    C ≤ avg D z x ps f + avg D z x ps g := by
  have a := avg_pair hd z x ps (fun s => 0-f s) (fun s => 0-g s) (-C)
    (fun s hs ht => by linarith [h s hs ht])
  rw [avg_sub, avg_sub, avg_const] at a
  linarith

theorem cut_two (hd : 0 ≤ D) (z : Nat → Nat) (x : Nat) (ps : List Nat)
    (v : Int) (hv : v ≤ D) :
    (↑(max (v + siteCap D ps z x - 2*D) 0) : ℚ) ≤
      drop D z x ps (inc D v) + sample D z x ps := by
  induction ps with
  | nil =>
    have hh : siteCap D [] z x = 0 := rfl
    rw [hh, show max (v+0-2*D) 0 = 0 by omega]
    have hz : incr D v 0 = 0 := by unfold incr hinge; omega
    simp [drop, inc, hz, sample]
  | cons p ps ih =>
    rw [drop, sample, cap_step]
    split
    · let w := weight D z x p
      have step := sample_chord hd z x ps
      have q : (↑(max (v + (w + siteCap D ps z x) - 2*D) 0) : ℚ) ≤
          avg D z x ps (fun t => inc D v t + cost D t) +
          avg D z x ps (fun t => inc D w t + cost D t) := by
        apply avg_lower hd
        intro s _ _
        let t := siteCap D ps z x - s
        have hh : max (v + (w + siteCap D ps z x) - 2*D) 0 ≤
            (incr D v s + hinge D s) + (incr D w t + hinge D t) := by
          unfold incr hinge
          dsimp [t]
          omega
        unfold inc cost
        exact_mod_cast hh
      rw [avg_add,avg_add] at q
      dsimp only [w] at q
      linarith
    · next hp =>
      have eq : inc D 0 = fun _ => 0 := by funext s; simp [inc,incr]
      rw [no_weight hd z hp, zero_add, eq, avg_const, zero_add]
      exact ih

theorem cut_lower (hd : 0 ≤ D) (z : Nat → Nat) (x : Nat) (ps : List Nat) :
    (↑(max (siteCap D ps z x - 2*D) 0) : ℚ) ≤ cut D z x ps := by
  induction ps with
  | nil => simp [siteCap, cut, show 0 ≤ 2*D by omega]
  | cons p ps ih =>
    rw [cut, cap_step]
    split
    · exact cut_two hd z x ps _ (weight_bounds hd z x p).2
    · next hp => rw [no_weight hd z hp, drop_zero, zero_add, zero_add]; exact ih

end Erdos708.IntegralBound.CapShift

/-! ## Cap Shift Cross -/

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

/-! ## Cap Shift Transfer -/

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

/-! ## Cap Shift -/

/-! Complete reduction of the capped interval estimate to a scalar comparison
of weights. The coefficients, primes with zero price, and shifts are arbitrary.
The subsequent induction and finite checks supply the scalar comparison. -/
namespace Erdos708.IntegralBound.CapShift
open Finset
open scoped Classical

theorem cap_interval_sum (s M : Nat) (g : Nat → Int) :
    ((intervalList M s).map g).sum = ∑ i ∈ Ioc s (s+M), g i := by
  have e : (intervalList M s).toFinset = Ioc s (s+M) := by
    ext i
    rw [List.mem_toFinset, intervalList, List.mem_range'_1, mem_Ioc]
    omega
  rw [← e, List.sum_toFinset _ (List.nodup_range' 1)]

theorem capped_sorted (h : Scalar) (s M : Nat) (D : Int) (z : Nat → Nat)
    (hd : 0 ≤ D) (ps : List Nat) (nd : ps.Nodup) (pr : ∀ q ∈ ps, Nat.Prime q)
    (ord : ps.Pairwise (· > ·)) :
    2 * ((List.range' 1 M).map (fun i => max (siteCap D ps z i - 2*D) 0)).sum +
      ((intervalList M s).map (siteWeight D ps z)).sum ≤
      2 * ((intervalList M s).map (fun i => hinge D (siteCap D ps z i))).sum := by
  have mid := compare_sample h s M D z hd ps nd pr ord (fun _ => False)
    (fun _ _ _ e => e.elim)
  simp only [tally_one, zero_add, if_false] at mid
  have lower := sum_le_sum (s := Ioc 0 M) (fun i _ => cut_lower hd z i ps)
  have upper := sum_le_sum (s := Ioc s (s+M)) (fun i _ => sample_upper hd z i ps)
  rw [sum_sub_distrib, ← mul_sum, ← mul_sum] at upper
  unfold cost at upper
  rw [← Int.cast_sum, ← Int.cast_sum] at upper
  rw [← Int.cast_sum] at lower
  rw [show List.range' 1 M = intervalList M 0 by rfl, cap_interval_sum, cap_interval_sum,
    cap_interval_sum, zero_add]
  apply (Int.cast_le (R := ℚ)).mp
  rw [Int.cast_add, Int.cast_mul, Int.cast_mul, Int.cast_ofNat]
  linarith

theorem capped_of_scalar (h : Scalar) : CappedGap := by
  intro M s D ps z _ pos nd pr _ _
  let rel := fun a b : Nat => decide (a ≥ b)
  let qs := ps.mergeSort rel
  have perm : qs.Perm ps := List.mergeSort_perm ps rel
  have qnd : qs.Nodup := perm.nodup_iff.mpr nd
  have ne : qs.Pairwise (· ≠ ·) := qnd
  have ord : qs.Pairwise (· > ·) := by
    have sorted : qs.Pairwise (fun a b => rel a b = true) :=
      List.pairwise_mergeSort
        (by simp only [rel, decide_eq_true_eq]; intros; omega)
        (by simp only [rel, Bool.or_eq_true, decide_eq_true_eq]; intros; omega) ps
    exact (sorted.and ne).imp (fun {a b} hab => by
      have ge : a ≥ b := of_decide_eq_true hab.1
      have := hab.2
      omega)
  have result := capped_sorted h s M D z pos.le qs qnd
    (fun q hq => pr q (perm.mem_iff.mp hq)) ord
  have eq (i : Nat) : siteCap D qs z i = siteCap D ps z i :=
    (perm.map (fun p => min D ((i.factorization p : Int) * z p))).sum_eq
  have ew : siteWeight D qs z = siteWeight D ps z := by
    funext i
    rw [siteWeight, siteWeight, eq]
  simpa only [ew, eq] using result

#print axioms capped_of_scalar
end Erdos708.IntegralBound.CapShift

/-! ## Cap Shift Scalar -/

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

/-! ## Cap Shift FG -/

namespace Erdos708.IntegralBound.CapShift
open Finset
open scoped Classical

/-- Scalar condition restricted to cutoffs with at least two included
primes above N/3 and a nonsmooth number to compare. -/
def LargeCutoff : Prop :=
  ∀ (s N r : Nat) (ps : List Nat), ps.Nodup →
    (∀ p, p ∈ ps ↔ Nat.Prime p ∧ p < r) → 9 ≤ N →
    ((range (N/3+1)).filter Nat.Prime).card + 2 ≤ ps.length →
    (∃ q, Nat.Prime q ∧ r ≤ q ∧ q ≤ N) →
    (∑ i ∈ Ioc 0 N, mask (large r) (prob ps) i) ≤
      ∑ i ∈ Ioc s (s+N), prob ps i

def smooth (ps : List Nat) (x : Nat) := ∀ q, Nat.Prime q → q ∣ x → q ∈ ps

def W (ps : List Nat) (s N : Nat) := ∑ x ∈ Ioc s (s+N), prob ps x
noncomputable def B (ps : List Nat) (N : Nat) :=
  ∑ x ∈ Ioc 0 N, mask (smooth ps) (prob ps) x
noncomputable def F (ps : List Nat) (s N : Nat) := B ps N - W ps 0 N + W ps s N
noncomputable def G (ps : List Nat) (s N : Nat) := B ps N + W ps 0 N - W ps s (N+1)

end Erdos708.IntegralBound.CapShift

/-! ## Cap Shift Gain -/

/-! Signed Chebyshev combination used to compensate large-prime losses. -/
namespace Erdos708.IntegralBound.CapShift

def chi (t : Nat) : Nat := t + t/30 - (t/2 + t/3 + t/5)

def coeffs : List (Nat × ℤ) :=
  [(1,-32),(2,16),(3,40),(5,36),(6,-48),(7,68),(8,-10),(9,16),(10,-46),
   (11,38),(13,23),(16,-17),(17,66),(22,-2),(29,22),(41,78),(42,32)]

def score (t : Nat) : ℚ :=
  ((coeffs.map (fun a => a.2 * (chi (t/a.1) : ℤ))).sum : ℤ) / (128:ℚ)

theorem score_one : score 1 = -1/4 := by decide +kernel
theorem score_two : score 2 = -1/8 := by decide +kernel

end Erdos708.IntegralBound.CapShift
