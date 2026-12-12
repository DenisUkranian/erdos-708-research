import Lean

/-!
# Integral covers and the rounding inequality
-/

/-! ## Integral Bound Start -/

namespace Erdos708.IntegralBound

def hinge (D x : Int) : Int := max (x - D) 0
def capped (D x : Int) : Int := min D (hinge D x)
def incr (D v x : Int) : Int := hinge D (x + v) - hinge D x

/-- Lemma 5, pointwise remainder. Pair a sampled subset of the earlier
layers with its complement. Their weights are s and t-s. -/
theorem complement_gap (D t s v : Int) (hs : 0 ≤ s) (hst : s ≤ t)
    (hv : 0 ≤ v) (hD : v ≤ D) :
    capped D (t+v) - capped D t ≤
      2 * incr D v t - incr D v s - incr D v (t-s) := by
  unfold capped incr hinge
  omega

/-- The two quantities needed from each original source row are its
scaled price and its allocated residual charge. -/
structure Row where
  price : Int
  charge : Int

def admissible (D : Int) (r : Row) : Prop :=
  r.charge ≤ max (2 * D - r.price) 0

/-- Sum Lemma 9 over rows without requiring distinct reduced factors. -/
theorem sum_rows (D : Int) (rows : List Row)
    (h : ∀ r ∈ rows, admissible D r) :
    (rows.map Row.charge).sum ≤
      (rows.map (fun r => 2*D - r.price)).sum +
      (rows.map (fun r => max (r.price - 2*D) 0)).sum := by
  induction rows with
  | nil => simp
  | cons r rs ih =>
    have hr := h r (by simp)
    unfold admissible at hr
    have ht := ih (fun a ha => h a (by simp [ha]))
    simp only [List.map_cons, List.sum_cons]
    omega

/-- Section 5. 'excess' is the canonical hinge sum over [M].
'paid' is the sum of the first two terms of (7). The hypotheses
separate the row estimate, canonical domination, strict surplus,
charge conservation and the rounding bound. -/
theorem no_failure (D J excess paid fees : Int) (rows : List Row)
    (row_bound : ∀ r ∈ rows, admissible D r)
    (domination : (rows.map (fun r => max (r.price - 2*D) 0)).sum ≤ excess)
    (strict_surplus : paid < J - excess)
    (conservation : fees = paid + (rows.map Row.charge).sum)
    (rounding : J + (rows.map (fun r => 2*D - r.price)).sum ≤ fees) :
    False := by
  have h := sum_rows D rows row_bound
  omega

#print axioms complement_gap
#print axioms sum_rows
#print axioms no_failure
end Erdos708.IntegralBound

/-! ## Integral Ledger -/

/-! Scaled integer accounting for the 12 December 2026 integral bound.
The price denominator D also clears the fractional coordinates.
An entry represents one prime. Its two nonnegative inputs are h and δ
of Section 4. Their analytic construction is separate. -/
namespace Erdos708.IntegralBound

structure Entry where
  p : Nat
  z : Int
  stock : Int
  delta : Int

def good (D : Int) (e : Entry) : Prop :=
  0 ≤ e.z ∧ e.z ≤ D ∧ 0 ≤ e.stock ∧ 0 ≤ e.delta

def fee (D : Int) (e : Entry) : Int := D - e.z
def first (D : Int) (e : Entry) : Int := min (fee D e) e.stock
def witness (D : Int) (e : Entry) : Int := min e.delta (max (fee D e - e.stock) 0)
def residual (D : Int) (e : Entry) : Int := max (fee D e - e.stock - e.delta) 0

/-- Equation (7) summed over all primes. -/
theorem fee_split (D : Int) (ps : List Entry) (h : ∀ e ∈ ps, good D e) :
    (ps.map (fee D)).sum = (ps.map (first D)).sum +
      (ps.map (witness D)).sum + (ps.map (residual D)).sum := by
  induction ps with
  | nil => simp
  | cons e es ih =>
    have he := h e (by simp)
    have ht := ih (fun a ha => h a (by simp [ha]))
    simp only [List.map_cons, List.sum_cons]
    have head : fee D e = first D e + witness D e + residual D e := by
      unfold good at he
      unfold first witness residual fee
      omega
    omega

/-- Equation (8) for a cofactor with raw price W and capped price V.
The stock covers W-V, and delta majorizes the capped excess at V. -/
theorem residual_test (D W V : Int) (e : Entry) (he : good D e)
    (hs : e.stock ≥ W - V ∨ e.stock ≥ fee D e)
    (hd : e.delta ≥ capped D V) :
    residual D e ≤ max (2*D - e.z - W) 0 := by
  unfold good at he
  unfold capped hinge at hd
  unfold residual fee
  unfold fee at hs
  omega

/-- The rounding loss from the basis is covered by all prime fees.
The sublist orders the basis rows in the order of the full prime list. -/
theorem basis_cost (D : Int) {bs ps : List Entry} (sub : bs.Sublist ps)
    (h : ∀ e ∈ ps, good D e) :
    D * (bs.length : Int) ≤ (ps.map (fee D)).sum + (bs.map Entry.z).sum := by
  induction sub with
  | slnil => simp
  | @cons bs ps e sub ih =>
    have he := h e (by simp)
    have ht := ih (fun a ha => h a (by simp [ha]))
    have hp : 0 ≤ fee D e := by unfold good at he; unfold fee; omega
    simp only [List.map_cons, List.sum_cons]
    omega
  | @cons_cons bs ps e sub ih =>
    have ht := ih (fun a ha => h a (by simp [ha]))
    simp only [List.length_cons, Int.natCast_add, Int.ofNat_one, Int.mul_add,
      Int.mul_one, List.map_cons, List.sum_cons]
    have hp : fee D e = D - e.z := rfl
    omega

def support (I : List Nat) (x : Nat → Int) : List Nat :=
  I.filter (fun i => decide (0 < x i))

def fractional (D : Int) (I : List Nat) (x : Nat → Int) : List Nat :=
  I.filter (fun i => decide (0 < x i) && decide (x i < D))

/-- Exact cost of rounding every nonzero LP variable to one. -/
theorem rounding_identity (D : Int) (I : List Nat) (x : Nat → Int)
    (box : ∀ i ∈ I, 0 ≤ x i ∧ x i ≤ D) :
    D * ((support I x).length : Int) + ((fractional D I x).map x).sum =
    (I.map x).sum + D * ((fractional D I x).length : Int) := by
  unfold support fractional
  induction I with
  | nil => simp
  | cons i is ih =>
    have hi := box i (by simp)
    have ht := ih (fun j hj => box j (by simp [hj]))
    by_cases pos : 0 < x i <;> by_cases lt : x i < D <;>
      simp [pos, lt, Int.mul_add] <;> omega

theorem rounded_cost (D : Int) (I : List Nat) (x : Nat → Int)
    (ps bs : List Entry) (hp : ∀ e ∈ ps, good D e)
    (box : ∀ i ∈ I, 0 ≤ x i ∧ x i ≤ D) (sub : bs.Sublist ps)
    (rank : bs.length = (fractional D I x).length)
    (mass : (bs.map Entry.z).sum ≤ ((fractional D I x).map x).sum) :
    D * ((support I x).length : Int) ≤ (I.map x).sum + (ps.map (fee D)).sum := by
  have hc := basis_cost D sub hp
  rw [rank] at hc
  have hr := rounding_identity D I x box
  omega

theorem price_identity (D : Int) (rows : List Row) :
    (rows.map (fun r => 2*D - r.price)).sum =
    D * (2 * (rows.length : Int)) - (rows.map Row.price).sum := by
  induction rows with
  | nil => simp
  | cons r rs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Int.natCast_add,
      Int.ofNat_one, Int.mul_add, Int.mul_one, Int.mul_comm D 2]
    omega

end Erdos708.IntegralBound

/-! ## Layer Count -/

namespace Erdos708.IntegralBound

/-- Number of entries at least t. -/
def layerCount (xs : List Int) (t : Int) : Int :=
  (xs.filter (fun x => decide (t ≤ x))).length

private def cut (xs : List Int) (u : Int) : Int :=
  (xs.map (fun x => min u x)).sum

private theorem cut_step (xs : List Int) (u : Int) :
    cut xs (u+1) = cut xs u + layerCount xs (u+1) := by
  induction xs with
  | nil => simp [cut, layerCount]
  | cons x xs ih =>
    unfold cut layerCount at *
    simp only [List.map_cons, List.sum_cons, List.filter_cons, decide_eq_true_eq]
    split <;> try simp only [List.length_cons]
    all_goals omega

private theorem cut_zero (xs : List Int) (h : ∀ x ∈ xs, 0 ≤ x) :
    cut xs 0 = 0 := by
  induction xs with
  | nil => simp [cut]
  | cons x xs ih =>
    simp only [List.forall_mem_cons] at h
    have := ih h.2
    unfold cut at *
    simp only [List.map_cons, List.sum_cons]
    omega

private theorem cut_large (xs : List Int) (h : ∀ x ∈ xs, 0 ≤ x) :
    0 ≤ xs.sum ∧ ∀ u : Int, xs.sum ≤ u → cut xs u = xs.sum := by
  induction xs with
  | nil => simp [cut]
  | cons x xs ih =>
    simp only [List.forall_mem_cons] at h
    obtain ⟨hn, he⟩ := ih h.2
    simp only [List.sum_cons]
    refine ⟨by omega, ?_⟩
    intro u hu
    have := he u (by omega)
    unfold cut at *
    simp only [List.map_cons, List.sum_cons]
    omega

/-- Summing the level-count inequality with one possible exceptional fee. -/
theorem layer_cake (fees sites : List Int) (w2 w3 : Int)
    (hf : ∀ x ∈ fees, 0 ≤ x) (hs : ∀ x ∈ sites, 0 ≤ x)
    (h2 : 0 ≤ w2) (h3 : 0 ≤ w3)
    (hc : ∀ t : Int, 0 < t →
      2 * layerCount fees t ≤ layerCount sites t +
        (if t ≤ min w2 w3 then 1 else 0)) :
    2 * fees.sum ≤ sites.sum + min w2 w3 := by
  have ht : ∀ n : Nat, 2 * cut fees n ≤ cut sites n + min (n : Int) (min w2 w3) := by
    intro n
    induction n with
    | zero =>
      rw [Int.natCast_zero, cut_zero fees hf, cut_zero sites hs]
      omega
    | succ n ih =>
      rw [Int.natCast_succ, cut_step, cut_step]
      have hx := hc ((n : Int) + 1) (by omega)
      split at hx <;> omega
  obtain ⟨fn, fe⟩ := cut_large fees hf
  obtain ⟨sn, se⟩ := cut_large sites hs
  have := ht (fees.sum + sites.sum).toNat
  rw [fe _ (by omega), se _ (by omega)] at this
  omega

private theorem interval_size (n : Nat) (xs : List Nat)
    (hd : xs.Nodup) (h : ∀ x ∈ xs, 1 ≤ x ∧ x ≤ n) : xs.length ≤ n := by
  induction n generalizing xs with
  | zero =>
    cases xs with
    | nil => simp
    | cons x xs => have := h x (by simp); omega
  | succ n ih =>
    by_cases hc : n+1 ∈ xs
    · have hs := ih (xs.erase (n+1)) (hd.erase _) (by
        intro x hx
        have hne : x ≠ n+1 := by
          intro he
          subst x
          exact hd.not_mem_erase hx
        have := h x (List.mem_of_mem_erase hx)
        omega)
      rw [List.length_erase_of_mem hc] at hs
      omega
    · have hs := ih xs hd (by
        intro x hx
        have hne : x ≠ n+1 := fun he => hc (he ▸ hx)
        have := h x hx
        omega)
      omega

private theorem divide_count (ps : List Nat) (n b : Nat) (hd : ps.Nodup)
    (h : ∀ p ∈ ps, 2 ≤ p ∧ (p = 2 ∨ p % 2 = 1) ∧ p ≤ n)
    (sep : 2 ∈ ps → 3 ∈ ps → False)
    (hb : ∀ p ∈ ps, 2 * (p / 2) ≤ b) :
    2 * ps.length ≤ b := by
  have hs := interval_size (b/2) (ps.map (fun p => p/2)) (by
    unfold List.Nodup at *
    apply List.pairwise_map.mpr
    refine List.Pairwise.imp_of_mem ?_ hd
    intro x y hx hy hne
    have h1 := h x hx
    have h2 := h y hy
    have h23 : ¬(x = 2 ∧ y = 3) := fun hh => sep (hh.1 ▸ hx) (hh.2 ▸ hy)
    have h32 : ¬(y = 2 ∧ x = 3) := fun hh => sep (hh.1 ▸ hy) (hh.2 ▸ hx)
    change x / 2 ≠ y / 2
    omega) (by
      intro x hx
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
      have := hb p hp
      have := (h p hp).1
      omega)
  rw [List.length_map] at hs
  omega

/-- At a fixed positive threshold, ps consists of the distinct fee labels
reaching it. A witness supplies at least p sites for every such p. -/
theorem prime_layer_count (ps : List Nat) (n : Nat) (t w2 w3 : Int)
    (hd : ps.Nodup)
    (h : ∀ p ∈ ps, 2 ≤ p ∧ (p = 2 ∨ p % 2 = 1) ∧ p ≤ n)
    (h2 : 2 ∈ ps → t ≤ w2) (h3 : 3 ∈ ps → t ≤ w3) :
    2 * (ps.length : Int) ≤ (n : Int) + (if t ≤ min w2 w3 then 1 else 0) := by
  by_cases hc : 2 ∈ ps ∧ 3 ∈ ps
  · have hs := divide_count (ps.erase 2) n (n-1) (hd.erase _)
      (fun p hp => h p (List.mem_of_mem_erase hp))
      (fun hp _ => hd.not_mem_erase hp) (by
        intro p hp
        have hne : p ≠ 2 := by
          intro he
          subst p
          exact hd.not_mem_erase hp
        have := h p (List.mem_of_mem_erase hp)
        omega)
    have := h 2 hc.1
    have := h2 hc.1
    have := h3 hc.2
    rw [List.length_erase_of_mem hc.1] at hs
    split <;> omega
  · have hs := divide_count ps n n hd h (fun ha hb => hc ⟨ha,hb⟩)
      (by intro p hp; have := h p hp; omega)
    split <;> omega

/-- Combined bound given a distinct label and a site-count witness for
every fee that reaches each positive threshold. -/
theorem layer_cake_of_witnesses (fees sites : List Int) (w2 w3 : Int)
    (hf : ∀ x ∈ fees, 0 ≤ x) (hs : ∀ x ∈ sites, 0 ≤ x)
    (h2 : 0 ≤ w2) (h3 : 0 ≤ w3)
    (hw : ∀ t : Int, 0 < t → ∃ ps : List Nat,
      (ps.length : Int) = layerCount fees t ∧ ps.Nodup ∧
      (∀ p ∈ ps, 2 ≤ p ∧ (p = 2 ∨ p % 2 = 1) ∧ p ≤ (layerCount sites t).toNat) ∧
      (2 ∈ ps → t ≤ w2) ∧ (3 ∈ ps → t ≤ w3)) :
    2 * fees.sum ≤ sites.sum + min w2 w3 := by
  apply layer_cake fees sites w2 w3 hf hs h2 h3
  intro t ht
  obtain ⟨ps, he, hd, h, hp, hq⟩ := hw t ht
  have := prime_layer_count ps (layerCount sites t).toNat t w2 w3 hd h hp hq
  have hs0 : 0 ≤ layerCount sites t := by unfold layerCount; omega
  omega

#print axioms layer_cake_of_witnesses
#print axioms layer_cake
#print axioms prime_layer_count

/-- Integrate a three-to-one layer bound with two exceptional labels. -/
theorem layer_thirds (fees sites : List Int) (D : Int) (pos : 0 ≤ D)
    (hf : ∀ x ∈ fees, 0 ≤ x ∧ x ≤ D) (hs : ∀ x ∈ sites, 0 ≤ x)
    (hc : ∀ t : Int, 0 < t → 3 * layerCount fees t ≤ layerCount sites t + 6) :
    3 * fees.sum ≤ sites.sum + 6*D := by
  have ht : ∀ n : Nat, 3 * cut fees n ≤ cut sites n + 6*(n : Int) := by
    intro n
    induction n with
    | zero =>
      rw [Int.natCast_zero, cut_zero fees (fun x h => (hf x h).1), cut_zero sites hs]
      omega
    | succ n ih =>
      rw [Int.natCast_succ, cut_step, cut_step]
      have := hc ((n : Int) + 1) (by omega)
      omega
  have h := ht D.toNat
  rw [Int.toNat_of_nonneg pos] at h
  have f : cut fees D = fees.sum := by
    clear ht h hc
    induction fees with
    | nil => rfl
    | cons a l ih =>
      simp only [List.forall_mem_cons] at hf
      unfold cut at *
      simp only [List.map_cons,List.sum_cons,ih hf.2]
      omega
  have s : cut sites D ≤ sites.sum := by
    clear ht h hc
    induction sites with
    | nil => exact Int.le_refl _
    | cons a l ih =>
      simp only [List.forall_mem_cons] at hs
      have := ih hs.2
      unfold cut at *
      simp only [List.map_cons,List.sum_cons]
      omega
  omega

theorem third_slots (n : Nat) (xs : List Nat)
    (hd : xs.Nodup) (h : ∀ x ∈ xs, 1 ≤ x ∧ x ≤ n/3+2) : 3*xs.length ≤ n+6 := by
  have := interval_size _ _ hd h
  omega
end Erdos708.IntegralBound

/-! ## Strict Power -/

namespace Erdos708.IntegralBound

/-- Arithmetic step in Lemma 8. Prices, weights, and the surplus E are
scaled by D. X is the integer part of M/P^k and K is the scaled value of
min(k z_P, 2). The pure powers give H(P^k) = K-D and
H(P^(k-1)) ≥ max (K-D-z) 0. If both weights are positive, P is distinct
from 2 and 3, so the unused 4P^k term is available whenever X ≥ 4. -/
theorem strict_power (D X K z z₂ w₂ w₃ E : Int)
    (hD : 0 < D) (hX : 1 ≤ X)
    (hz : 0 ≤ z ∧ z ≤ D) (hK : K ≤ 2 * D)
    (hhigh : 2 * D < K + z) (hthird : 4 * D < 3 * K)
    (hsmall : X < 2 → 91 * D < 50 * K)
    (hmiddle : 2 ≤ X → X < 4 → 82 * D < 50 * K)
    (hw : 0 ≤ w₂ ∧ w₂ ≤ D) (hw₃ : 0 ≤ w₃ ∧ w₃ ≤ D)
    (hprice₂ : 0 < w₂ → 6 * z₂ < D)
    (hweight : 0 < min w₂ w₃ → 2 ≤ X → w₂ ≤ 2 * D - K)
    (hpure : K - D + max (K - D - z) 0 - (D - z) ≤ E)
    (hfour : 0 < min w₂ w₃ → 4 ≤ X → min (D - 2 * z₂) (K - D) ≤ E) :
    min w₂ w₃ < 2 * E := by
  have hscale : 0 ≤ D := Int.le_of_lt hD
  have hpos : 0 < E := by omega
  by_cases hwpos : 0 < min w₂ w₃
  · have hpowers : 2 * K - 3 * D ≤ E := by omega
    by_cases htwo : 2 ≤ X
    · have hwbound := hweight hwpos htwo
      by_cases hbig : 4 ≤ X
      · have hterm := hfour hwpos hbig
        have hz₂ := hprice₂ (by omega)
        omega
      · have hmid := hmiddle htwo (by omega)
        omega
    · have hlo := hsmall (by omega)
      omega
  · omega

#print axioms strict_power
end Erdos708.IntegralBound

/-! ## Sampling Gap -/

/-!
Section 3, second inequality in (5), with integer weights scaled by D.
A block may have several layers. A sample reports the sum of its retained
weights in each block. The sample space is a finite list with multiplicities.
-/
namespace Erdos708.IntegralBound

variable {α : Type}

/-- Accumulate full block increments evaluated at sampled prefix weights. -/
def sampleIncr (D : Int) (w s : α → Int) (u : Int) : List α → Int
  | [] => 0
  | a :: as => incr D (w a) u + sampleIncr D w s (u + s a) as

def complement (w s : α → Int) : α → Int := fun a => w a - s a

/-- Telescoping with initial total t and initial sampled part u. -/
theorem prefix_gap (D : Int) (w s : α → Int) (xs : List α)
    (hw : ∀ a ∈ xs, w a ≤ D) (hs : ∀ a ∈ xs, 0 ≤ s a ∧ s a ≤ w a)
    (t u : Int) (hu : 0 ≤ u) (hut : u ≤ t) :
    capped D (t + (xs.map w).sum) - capped D t ≤
      2 * (hinge D (t + (xs.map w).sum) - hinge D t) -
      sampleIncr D w s u xs - sampleIncr D w (complement w s) (t-u) xs := by
  induction xs generalizing t u with
  | nil => simp [sampleIncr]
  | cons a as ih =>
    have ha := hs a (by simp)
    have step := complement_gap D t u (w a) hu hut (by omega) (hw a (by simp))
    have tail := ih (fun b hb => hw b (by simp [hb]))
      (fun b hb => hs b (by simp [hb])) (t + w a) (u + s a) (by omega) (by omega)
    simp only [List.map_cons, List.sum_cons, sampleIncr, ← Int.add_assoc]
    rw [show t-u + complement w s a = t+w a-(u+s a) by unfold complement; omega]
    unfold incr at step ⊢
    omega

/-- Each complementary pair pays a full capped remainder. -/
theorem paired_gap (D : Int) (hD : 0 ≤ D) (w s : α → Int) (xs : List α)
    (hw : ∀ a ∈ xs, w a ≤ D) (hs : ∀ a ∈ xs, 0 ≤ s a ∧ s a ≤ w a) :
    sampleIncr D w s 0 xs + sampleIncr D w (complement w s) 0 xs ≤
      2 * hinge D (xs.map w).sum - capped D (xs.map w).sum := by
  have h := prefix_gap D w s xs hw hs 0 0 (by omega) (by omega)
  have hz : hinge D 0 = 0 := by unfold hinge; omega
  have cz : capped D 0 = 0 := by unfold capped; rw [hz]; omega
  simp only [Int.zero_add, Int.sub_zero, hz, cz] at h
  omega

private theorem perm_sum_int {xs ys : List Int} (hp : xs.Perm ys) :
    xs.sum = ys.sum := by
  induction hp with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap => simp only [List.sum_cons]; omega
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Pointwise sampling remainder after clearing the denominator of the
uniform average. Closure under complementation is equality of multisets,
so no independence of the sampled block totals is needed. -/
theorem sampling_gap (D : Int) (hD : 0 ≤ D) (w : α → Int) (xs : List α)
    (hw : ∀ a ∈ xs, w a ≤ D) (samples : List (α → Int))
    (hs : ∀ s ∈ samples, ∀ a ∈ xs, 0 ≤ s a ∧ s a ≤ w a)
    (symm : (samples.map (complement w)).Perm samples) :
    2 * (samples.map (fun s => sampleIncr D w s 0 xs)).sum ≤
      (samples.length : Int) * (2 * hinge D (xs.map w).sum - capped D (xs.map w).sum) := by
  let C := fun s => sampleIncr D w s 0 xs
  let B := 2 * hinge D (xs.map w).sum - capped D (xs.map w).sum
  have pairs : (samples.map C).sum + ((samples.map (complement w)).map C).sum ≤
      (samples.length : Int) * B := by
    clear symm
    induction samples with
    | nil => simp
    | cons s rest ih =>
      have step : C s + C (complement w s) ≤ B :=
        paired_gap D hD w s xs hw (hs s (by simp))
      have tail := ih (fun r hr => hs r (by simp [hr]))
      simp only [List.map_cons, List.sum_cons, List.length_cons, Int.natCast_succ,
        Int.add_mul, Int.one_mul]
      omega
  rw [perm_sum_int (symm.map C)] at pairs
  change 2 * (samples.map C).sum ≤ (samples.length : Int) * B
  omega

#print axioms prefix_gap
#print axioms paired_gap
#print axioms sampling_gap
end Erdos708.IntegralBound

/-! ## Surplus -/

/-!
Scaled sums for Lemmas 5 and 8. A common denominator D can also clear the
finite averages. The comparison of the sampled sums across intervals is
a hypothesis of the reduction, distinct from the pointwise remainder.
-/
namespace Erdos708.IntegralBound

structure SampledSite where
  bases : List Nat
  w : Nat → Int
  samples : List (Nat → Int)
  avg : Int
  raw : Int

def SampledSite.full (a : SampledSite) := (a.bases.map a.w).sum
def SampledSite.loss (a : SampledSite) := a.raw - a.full

structure SampleOK (D : Int) (a : SampledSite) : Prop where
  bounded : ∀ p ∈ a.bases, a.w p ≤ D
  subs : ∀ s ∈ a.samples, ∀ p ∈ a.bases, 0 ≤ s p ∧ s p ≤ a.w p
  symm : (a.samples.map (complement a.w)).Perm a.samples
  nonempty : 0 < a.samples.length
  avg_eq : (a.samples.map (fun s => sampleIncr D a.w s 0 a.bases)).sum =
    (a.samples.length : Int) * a.avg
  cap : a.full = a.raw ∨ D ≤ a.full ∧ a.full ≤ a.raw

theorem sum_le {α : Type} (xs : List α) (f g : α → Int)
    (h : ∀ i ∈ xs, f i ≤ g i) : (xs.map f).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have ha := h x (by simp)
    have hb := ih (fun y hy => h y (by simp [hy]))
    simp only [List.map_cons, List.sum_cons]
    omega

def targetHinge (D : Int) (a : SampledSite) := hinge D a.raw
def weight (D : Int) (a : SampledSite) := capped D a.full

/-- Pointwise remainder summed before applying the interval comparison. -/
theorem target_gap (D : Int) (hD : 0 < D) (sites : List SampledSite)
    (ok : ∀ a ∈ sites, SampleOK D a) :
    2 * (sites.map SampledSite.avg).sum + 2 * (sites.map SampledSite.loss).sum +
    (sites.map (weight D)).sum ≤ 2 * (sites.map (targetHinge D)).sum := by
  induction sites with
  | nil => simp
  | cons a sites ih =>
    have ha := ok a (by simp)
    have ht := ih (fun y hy => ok y (by simp [hy]))
    have h := sampling_gap D (by omega) a.w a.bases ha.bounded a.samples ha.subs ha.symm
    rw [ha.avg_eq, ← Int.mul_assoc, Int.mul_comm 2 (a.samples.length : Int),
        Int.mul_assoc] at h
    have hi : 2*a.avg ≤ 2*hinge D a.full - weight D a :=
      Int.le_of_mul_le_mul_left h (by exact_mod_cast ha.nonempty)
    have eq : targetHinge D a = hinge D a.full + a.loss := by
      have := ha.cap
      unfold targetHinge hinge SampledSite.loss
      omega
    simp only [List.map_cons, List.sum_cons]
    omega

/-- Witness counts for each individual prime, with no disjointness condition. -/
structure WitnessOK (D : Int) (ps : List Entry) (ws : List Int) (w2 w3 : Int) : Prop where
  distinct : (ps.map Entry.p).Nodup
  parity : ∀ e ∈ ps, 2 ≤ e.p ∧ (e.p = 2 ∨ e.p % 2 = 1)
  many : ∀ e ∈ ps, ∀ t : Int, 0 < t → t ≤ witness D e → (e.p : Int) ≤ layerCount ws t
  two : ∀ e ∈ ps, e.p = 2 → witness D e ≤ w2
  three : ∀ e ∈ ps, e.p = 3 → witness D e ≤ w3

theorem overlap (D : Int) (ps : List Entry) (ws : List Int) (w2 w3 : Int)
    (hp : ∀ e ∈ ps, good D e) (hw : ∀ v ∈ ws, 0 ≤ v)
    (h2 : 0 ≤ w2) (h3 : 0 ≤ w3) (h : WitnessOK D ps ws w2 w3) :
    2 * (ps.map (witness D)).sum ≤ ws.sum + min w2 w3 := by
  apply layer_cake _ _ _ _ _ hw h2 h3
  · intro t ht
    let active := ps.filter (fun e => decide (t ≤ witness D e))
    let n := (ws.filter (fun v => decide (t ≤ v))).length
    have hd : (active.map Entry.p).Nodup :=
      (List.filter_sublist.map Entry.p).nodup h.distinct
    have mem : ∀ p ∈ active.map Entry.p, ∃ e ∈ ps, e.p = p ∧ t ≤ witness D e := by
      intro p hq
      obtain ⟨e,he,rfl⟩ := List.mem_map.mp hq
      obtain ⟨hm,hv⟩ := List.mem_filter.mp he
      exact ⟨e,hm,rfl,of_decide_eq_true hv⟩
    have hc := prime_layer_count (active.map Entry.p) n t w2 w3 hd (by
      intro p hq
      obtain ⟨e,he,rfl,hte⟩ := mem p hq
      have hh : (e.p : Int) ≤ n := h.many e he t ht hte
      exact ⟨(h.parity e he).1,(h.parity e he).2,by omega⟩)
      (by intro hh; obtain ⟨e,he,he2,hte⟩ := mem 2 hh; exact Int.le_trans hte (h.two e he he2))
      (by intro hh; obtain ⟨e,he,he3,hte⟩ := mem 3 hh; exact Int.le_trans hte (h.three e he he3))
    rw [List.length_map] at hc
    unfold layerCount
    rw [List.filter_map, List.length_map]
    exact hc
  · intro v hv
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hv
    have := hp e he
    unfold good at this
    unfold witness
    omega

/-- Explicit hypotheses on the exceptional prime, in the notation of Lemma 8. -/
structure PowerData (D w2 w3 E : Int) where
  X : Int
  K : Int
  z : Int
  z2 : Int
  floor : 1 ≤ X
  price : 0 ≤ z ∧ z ≤ D
  top : K ≤ 2*D
  high : 2*D < K+z
  third : 4*D < 3*K
  small : X < 2 → 91*D < 50*K
  middle : 2 ≤ X → X < 4 → 82*D < 50*K
  two : 0 ≤ w2 ∧ w2 ≤ D
  three : 0 ≤ w3 ∧ w3 ≤ D
  price2 : 0 < w2 → 6*z2 < D
  mixed : 0 < min w2 w3 → 2 ≤ X → w2 ≤ 2*D-K
  pure : K-D + max (K-D-z) 0 - (D-z) ≤ E
  four : 0 < min w2 w3 → 4 ≤ X → min (D-2*z2) (K-D) ≤ E

/-- Equation (10) from the sampled comparison, cap transfer, witness and
power estimates. excess is the canonical sum of (W-2D)₊. -/
theorem strict_surplus (D excess E w2 w3 : Int) (sites : List SampledSite)
    (ps : List Entry) (hD : 0 < D) (hp : ∀ e ∈ ps, good D e)
    (ok : ∀ a ∈ sites, SampleOK D a)
    (transfer : excess + (ps.map (first D)).sum + E ≤
      (sites.map SampledSite.avg).sum + (sites.map SampledSite.loss).sum)
    (hw : WitnessOK D ps (sites.map (weight D)) w2 w3)
    (p : PowerData D w2 w3 E) :
    (ps.map (first D)).sum + (ps.map (witness D)).sum <
      (sites.map (targetHinge D)).sum - excess := by
  have gap := target_gap D hD sites ok
  have ov := overlap D ps (sites.map (weight D)) w2 w3 hp (by
    intro v hv
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hv
    unfold weight capped hinge
    omega) p.two.1 p.three.1 hw
  have st := strict_power D p.X p.K p.z p.z2 w2 w3 E hD p.floor p.price p.top p.high
    p.third p.small p.middle p.two p.three p.price2 p.mixed p.pure p.four
  omega

end Erdos708.IntegralBound

/-! ## Product Cover -/

/-! From a fractional primal certificate to divisibility of the actual product.
No factorization library is required. The factor list can use arbitrary bases,
provided the local products divide their sites. -/
namespace Erdos708.IntegralBound

def product : List Nat → Nat
  | [] => 1
  | a :: as => a * product as

def factors (ps : List Nat) (v : Nat → Nat) : Nat :=
  product (ps.map (fun p => p ^ v p))

theorem factors_add (ps : List Nat) (a b : Nat → Nat) :
    factors ps (fun p => a p + b p) = factors ps a * factors ps b := by
  unfold factors
  induction ps with
  | nil => simp [product]
  | cons p ps ih =>
    simp only [List.map_cons, product, ih]
    rw [Nat.pow_add]
    exact Nat.mul_mul_mul_comm _ _ _ _

theorem factors_mono (ps : List Nat) (a b : Nat → Nat)
    (h : ∀ p ∈ ps, a p ≤ b p) : factors ps a ∣ factors ps b := by
  unfold factors
  induction ps with
  | nil => exact Nat.dvd_refl _
  | cons p ps ih =>
    simp only [List.map_cons, product]
    exact Nat.mul_dvd_mul (Nat.pow_dvd_pow p (h p (by simp)))
      (ih (fun q hq => h q (by simp [hq])))

theorem factors_collect (ps B : List Nat) (v : Nat → Nat → Nat)
    (local_dvd : ∀ i ∈ B, factors ps (fun p => v p i) ∣ i) :
    factors ps (fun p => (B.map (v p)).sum) ∣ product B := by
  induction B with
  | nil =>
    clear local_dvd
    suffices factors ps (fun _ => 0) = 1 by
      simp only [List.map_nil, List.sum_nil, this, product]; exact Nat.dvd_refl _
    unfold factors
    induction ps with
    | nil => rfl
    | cons p ps ih => simp only [List.map_cons, product, ih]; simp
  | cons i is ih =>
    simp only [List.map_cons, List.sum_cons, product]
    rw [factors_add ps (fun p => v p i) (fun p => (is.map (v p)).sum)]
    exact Nat.mul_dvd_mul (local_dvd i (by simp)) (ih (fun j hj => local_dvd j (by simp [hj])))

theorem round_coordinate (D : Int) (I : List Nat) (x : Nat → Int) (v : Nat → Nat)
    (box : ∀ i ∈ I, 0 ≤ x i ∧ x i ≤ D) :
    (I.map (fun i => x i * (v i : Int))).sum ≤ D * (((support I x).map v).sum : Int) := by
  unfold support
  induction I with
  | nil => simp
  | cons i is ih =>
    have hi := box i (by simp)
    have ht := ih (fun j hj => box j (by simp [hj]))
    by_cases pos : 0 < x i
    · have hv := Int.mul_le_mul_of_nonneg_right hi.2 (show 0 ≤ (v i : Int) by omega)
      simp [pos, Int.mul_add]
      omega
    · have hz : x i = 0 := by omega
      simpa [List.filter_cons, hz] using ht

/-- Divisibility after rounding, using only sitewise divisibility and
fractional valuation constraints. -/
theorem support_product (D : Int) (T : Nat) (I ps : List Nat) (x : Nat → Int)
    (v : Nat → Nat → Nat) (demand : Nat → Nat) (hD : 0 < D)
    (box : ∀ i ∈ I, 0 ≤ x i ∧ x i ≤ D)
    (goal : T ∣ factors ps demand)
    (local_dvd : ∀ i ∈ I, factors ps (fun p => v p i) ∣ i)
    (primal : ∀ p ∈ ps, D * (demand p : Int) ≤
      (I.map (fun i => x i * (v p i : Int))).sum) :
    T ∣ product (support I x) := by
  have step := factors_collect ps (support I x) v
    (fun i hi => local_dvd i (List.mem_filter.mp hi).1)
  refine Nat.dvd_trans goal (Nat.dvd_trans (factors_mono _ _ _ ?_) step)
  intro p hp
  exact Int.ofNat_le.mp (Int.le_of_mul_le_mul_left
    (Int.le_trans (primal p hp) (round_coordinate D I x (v p) box)) hD)

end Erdos708.IntegralBound

/-! ## Interval Supply -/

/-! Full interval supply and the range M < 2n. No LP hypotheses. -/
namespace Erdos708.IntegralBound

theorem product_perm {xs ys : List Nat} (h : xs.Perm ys) : product xs = product ys := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [product, ih]
  | swap => simp only [product, Nat.mul_left_comm]
  | trans _ _ ih hj => exact ih.trans hj

theorem product_subset {xs ys : List Nat} (nd : xs.Nodup) (h : xs ⊆ ys) :
    product xs ∣ product ys := by
  induction xs generalizing ys with
  | nil => exact Nat.one_dvd _
  | cons x xs ih =>
    obtain ⟨hx,hn⟩ := List.nodup_cons.mp nd
    have hy : x ∈ ys := h (by simp)
    rw [product_perm (List.perm_cons_erase hy), product, product]
    apply Nat.mul_dvd_mul_left
    apply ih hn
    intro y hm
    have ne : y ≠ x := by intro he; subst y; exact hx hm
    exact (List.mem_erase_of_ne ne).mpr (h (by simp [hm]))

theorem product_snoc (xs : List Nat) (a : Nat) :
    product (xs ++ [a]) = a * product xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.cons_append, product, product, ih, Nat.mul_left_comm]

/-- The product of any M consecutive positive integers is divisible by M!.
The induction uses the difference between adjacent interval products. -/
theorem interval_factorial (M start : Nat) :
    product (List.range' 1 M) ∣ product (List.range' (start+1) M) := by
  induction M generalizing start with
  | zero => simp [product]
  | succ m ih =>
    induction start with
    | zero => exact Nat.dvd_refl _
    | succ s hs =>
      have heq : product (List.range' (s+1+1) (m+1)) =
          product (List.range' (s+1) (m+1)) + (m+1) * product (List.range' (s+1+1) m) := by
        rw [List.range'_1_concat, product_snoc, List.range'_succ, product,
          ← Nat.add_mul, show s+1+1+m = s+1+(m+1) by omega]
      rw [heq]
      apply Nat.dvd_add hs
      rw [List.range'_1_concat, product_snoc, Nat.add_comm 1 m]
      exact Nat.mul_dvd_mul_left _ (ih (s+1))

theorem full_supply (A : List Nat) (M start : Nat) (nd : A.Nodup)
    (bound : ∀ a ∈ A, 2 ≤ a ∧ a ≤ M) :
    product A ∣ product (List.range' (start+1) M) := by
  apply Nat.dvd_trans _ (interval_factorial M start)
  apply product_subset nd
  intro a ha
  have := bound a ha
  exact List.mem_range'.mpr ⟨a-1, by omega, by simp; omega⟩

end Erdos708.IntegralBound

/-! ## Final Reduction -/

namespace Erdos708.IntegralBound

private theorem add_sums {α : Type} (xs : List α) (a b : α → Int) :
    (xs.map (fun x => a x + b x)).sum = (xs.map a).sum + (xs.map b).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih]; omega

/-- One matrix argument applies to both the residual charges and the LP mass. -/
theorem matrix_bound {α β : Type} (xs : List α) (ys : List β)
    (a : α → Int) (b : β → Int) (m : α → β → Int)
    (row : ∀ x ∈ xs, a x ≤ (ys.map (m x)).sum)
    (col : ∀ y ∈ ys, (xs.map (fun x => m x y)).sum ≤ b y) :
    (xs.map a).sum ≤ (ys.map b).sum := by
  have eq : (xs.map (fun x => (ys.map (m x)).sum)).sum =
      (ys.map (fun y => (xs.map (fun x => m x y)).sum)).sum := by
    clear row col
    induction xs with
    | nil =>
      simp only [List.map_nil, List.sum_nil]
      induction ys with
      | nil => rfl
      | cons y ys h => simp only [List.map_cons, List.sum_cons, Int.zero_add]; exact h
    | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      exact (add_sums ys (m x) (fun y => (xs.map (fun r => m r y)).sum)).symm
  have low := sum_le xs a (fun x => (ys.map (m x)).sum) row
  rw [eq] at low
  exact Int.le_trans low (sum_le _ _ _ col)

/-- Remaining inputs. Their existence for a minimal failing divisor is OPEN.
Here T is the divisor, D is a positive common price denominator. -/
structure Inputs (n T : Nat) (I : List Nat) where
  D : Int
  pos : 0 < D
  x : Nat → Int
  box : ∀ i ∈ I, 0 ≤ x i ∧ x i ≤ D
  ps : List Entry
  hp : ∀ e ∈ ps, good D e
  v : Nat → Nat → Nat
  demand : Nat → Nat
  goal : T ∣ factors (ps.map Entry.p) demand
  site : ∀ i ∈ I, factors (ps.map Entry.p) (fun p => v p i) ∣ i
  primal : ∀ p ∈ ps.map Entry.p, D * (demand p : Int) ≤
    (I.map (fun i => x i * (v p i : Int))).sum
  bs : List Entry
  sub : bs.Sublist ps
  rank : bs.length = (fractional D I x).length
  mass : Entry → Nat → Int
  tight : ∀ e ∈ bs, e.z ≤ ((fractional D I x).map (mass e)).sum
  capacity : ∀ i ∈ fractional D I x, (bs.map (fun e => mass e i)).sum ≤ x i
  sites : List SampledSite
  samples : ∀ s ∈ sites, SampleOK D s
  rows : List Row
  count : rows.length = n
  dual : (I.map x).sum = (rows.map Row.price).sum - (sites.map (targetHinge D)).sum
  excess : Int
  dom : (rows.map (fun r => max (r.price - 2*D) 0)).sum ≤ excess
  E : Int
  w2 : Int
  w3 : Int
  transfer : excess + (ps.map (first D)).sum + E ≤
    (sites.map SampledSite.avg).sum + (sites.map SampledSite.loss).sum
  witnesses : WitnessOK D ps (sites.map (weight D)) w2 w3
  power : PowerData D w2 w3 E
  alloc : Entry → Row → Int
  distribute : ∀ e ∈ ps, residual D e ≤ (rows.map (alloc e)).sum
  collect : ∀ r ∈ rows, (ps.map (fun e => alloc e r)).sum ≤ r.charge
  row_bound : ∀ r ∈ rows, admissible D r

theorem strict_cardinality {n T : Nat} {I : List Nat} (c : Inputs n T I) :
    (support I c.x).length < 2*n := by
  have mass := matrix_bound _ _ _ _ c.mass c.tight c.capacity
  have cost := rounded_cost c.D I c.x c.ps c.bs c.hp c.box c.sub c.rank mass
  have pay := strict_surplus _ _ _ _ _ _ _ c.pos c.hp c.samples c.transfer c.witnesses c.power
  have split := fee_split c.D c.ps c.hp
  have rem := matrix_bound _ _ _ _ c.alloc c.distribute c.collect
  have row := sum_rows c.D c.rows c.row_bound
  have dom := c.dom
  have dual := c.dual
  have ident := price_identity c.D c.rows
  rw [c.count] at ident
  apply Int.ofNat_lt.mp
  apply Int.lt_of_mul_lt_mul_left _ (Int.le_of_lt c.pos)
  rw [Int.natCast_mul, show ((2 : Nat) : Int) = 2 from rfl]
  omega

def Covered (n T : Nat) (I : List Nat) : Prop :=
  ∃ B : List Nat, B.Sublist I ∧ B.Nodup ∧ B.length < 2*n ∧ T ∣ product B

theorem cover_of_inputs {n T : Nat} {I : List Nat} (nd : I.Nodup)
    (c : Inputs n T I) : Covered n T I := by
  have sub : (support I c.x).Sublist I := List.filter_sublist
  exact ⟨_, sub, sub.nodup nd, strict_cardinality c,
    support_product _ _ _ _ _ _ _ c.pos c.box c.goal c.site c.primal⟩

def IntervalClaim : Prop :=
  ∀ (A : List Nat) (M start : Nat), A.Nodup → 0 < A.length →
    (∀ a ∈ A, 2 ≤ a ∧ a ≤ M) →
    Covered A.length (product A) (List.range' (start+1) M)

theorem dense_cover (A : List Nat) (M start : Nat) (nd : A.Nodup)
    (bound : ∀ a ∈ A, 2 ≤ a ∧ a ≤ M) (small : M < 2*A.length) :
    Covered A.length (product A) (List.range' (start+1) M) := by
  exact ⟨_, List.Sublist.refl _, List.nodup_range' 1, by simpa using small,
    full_supply A M start nd bound⟩

theorem singleton_cover (a M start : Nat) (lo : 2 ≤ a) (hi : a ≤ M) :
    Covered 1 (product [a]) (List.range' (start+1) M) := by
  have h := Nat.mod_add_div start a
  have hm := Nat.mod_lt start (show 0 < a by omega)
  refine ⟨[a*(start/a+1)], List.singleton_sublist.mpr ?_, by simp, by simp, ?_⟩
  · rw [Nat.mul_add, Nat.mul_one]
    exact List.mem_range'.mpr ⟨a-1-start%a, by omega, by rw [Nat.one_mul]; omega⟩
  · simpa [product] using Nat.dvd_mul_right a (start/a+1)

/-- The starting ranges left from Appendix B, excluding dense intervals
and singleton sources. -/
def BaseRange : Prop :=
  ∀ (A : List Nat) (M start : Nat), A.Nodup → 2 ≤ A.length →
    (∀ a ∈ A, 2 ≤ a ∧ a ≤ M) → 2*A.length ≤ M →
    (A.length ≤ 10 ∨ M ≤ 2400) →
    Covered A.length (product A) (List.range' (start+1) M)

/-- Sufficient construction for a minimal counterexample, used in the
initial reduction. -/
def Build : Prop :=
  ∀ (A : List Nat) (M start : Nat), A.Nodup → 11 ≤ A.length →
    (∀ a ∈ A, 2 ≤ a ∧ a ≤ M) → 2*A.length ≤ M → 2401 ≤ M →
    ∀ T : Nat, T ∣ product A →
      (∀ u : Nat, u < T → u ∣ T → Covered A.length u (List.range' (start+1) M)) →
      ¬ Covered A.length T (List.range' (start+1) M) →
      Nonempty (Inputs A.length T (List.range' (start+1) M))

theorem reduction (base : BaseRange) (build : Build) : IntervalClaim := by
  intro A M start nd pos bound
  by_cases small : M < 2*A.length
  · exact dense_cover A M start nd bound small
  by_cases one : A.length = 1
  · obtain ⟨a,rfl⟩ := List.length_eq_one_iff.mp one
    have b := bound a (by simp)
    exact singleton_cover a M start b.1 b.2
  by_cases special : A.length ≤ 10 ∨ M ≤ 2400
  · exact base A M start nd (by omega) bound (by omega) special
  suffices h : ∀ T, T ∣ product A → Covered A.length T (List.range' (start+1) M) from
    h (product A) (Nat.dvd_refl _)
  intro T
  induction T using Nat.strongRecOn with
  | ind T ih =>
    intro hd
    apply Classical.byContradiction
    intro fail
    obtain ⟨c⟩ := build A M start nd (by omega) bound (by omega) (by omega) T hd
      (fun u hu hdiv => ih u hu (Nat.dvd_trans hdiv hd)) fail
    exact fail (cover_of_inputs (List.nodup_range' 1) c)

#print axioms full_supply
#print axioms dense_cover
#print axioms singleton_cover
#print axioms support_product
#print axioms strict_cardinality
#print axioms cover_of_inputs
#print axioms reduction
end Erdos708.IntegralBound

/-! ## Basis Mass -/

namespace Erdos708.IntegralBound

private theorem mass_sublist {α : Type} (f : α → Int) {xs ys : List α}
    (sub : xs.Sublist ys) (nn : ∀ y ∈ ys, 0 ≤ f y) :
    (xs.map f).sum ≤ (ys.map f).sum := by
  induction sub
  · exact Int.le_refl _
  · rename_i xs ys y _ ih
    have hy := nn y List.mem_cons_self
    have ht := ih (fun z hz => nn z (List.mem_cons_of_mem y hz))
    simp only [List.map_cons, List.sum_cons]
    omega
  · rename_i xs ys y _ ih
    have ht := ih (fun z hz => nn z (List.mem_cons_of_mem y hz))
    simp only [List.map_cons, List.sum_cons]
    omega

private theorem mass_scale {α : Type} (xs : List α) (f : α → Int) (c : Int) :
    (xs.map (fun a => f a * c)).sum = (xs.map f).sum * c := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih, Int.add_mul]

/-- The discarded coordinates are either zero or D. -/
private theorem integral_part_dvd (D : Int) (I : List Nat) (x : Nat → Int) (v : Nat → Nat)
    (box : ∀ i ∈ I, 0 ≤ x i ∧ x i ≤ D) :
    D ∣ (I.map (fun i => x i * (v i : Int))).sum -
      ((fractional D I x).map (fun i => x i * (v i : Int))).sum := by
  unfold fractional
  induction I with
  | nil => simp
  | cons i is ih =>
    have hi := box i List.mem_cons_self
    have ht := ih (fun j hj => box j (List.mem_cons_of_mem i hj))
    simp only [List.filter_cons, Bool.and_eq_true, decide_eq_true_eq]
    split
    · simp only [List.map_cons, List.sum_cons]
      have cancel (a b c : Int) : a + b - (a + c) = b - c := by omega
      rwa [cancel]
    · simp only [List.map_cons, List.sum_cons, Int.add_sub_assoc]
      refine Int.dvd_add ?_ ht
      rcases (show x i = 0 ∨ x i = D by omega) with h | h
      · rw [h, Int.zero_mul]
        exact Int.dvd_zero D
      · rw [h]
        exact Int.dvd_mul_right _ _

/-- In a tight row meeting the fractional columns, their valuation sum is
a strictly positive multiple of the common denominator. -/
theorem fractional_row_mass (D : Int) (I : List Nat) (x : Nat → Int)
    (v : Nat → Nat) (d : Nat) (box : ∀ i ∈ I, 0 ≤ x i ∧ x i ≤ D)
    (tight : (I.map (fun i => x i * (v i : Int))).sum = D * (d : Int))
    (active : ∃ i ∈ fractional D I x, 0 < v i) :
    D ≤ ((fractional D I x).map (fun i => x i * (v i : Int))).sum := by
  have xd : ∀ i ∈ fractional D I x, 0 < x i := by
    intro i hi
    simp only [fractional, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at hi
    exact hi.2.1
  apply Int.le_of_dvd
  · obtain ⟨i, hi, vi⟩ := active
    have lower := mass_sublist (fun j => x j * (v j : Int)) (List.singleton_sublist.mpr hi)
      (fun j hj => Int.mul_nonneg (Int.le_of_lt (xd j hj)) (by omega))
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Int.add_zero] at lower
    exact Int.lt_of_lt_of_le (Int.mul_pos (xd i hi) (show 0 < (v i : Int) by omega)) lower
  · have full : D ∣ (I.map (fun i => x i * (v i : Int))).sum := ⟨d, tight⟩
    have rem := Int.dvd_sub full (integral_part_dvd D I x v box)
    rwa [Int.sub_sub_self] at rem

/-- Charge each basis price to the fractional columns. Working with D times
the mass avoids dividing individual charges or enlarging the denominator. -/
theorem basis_mass (D : Int) (I : List Nat) (x : Nat → Int) (ps bs : List Entry)
    (v : Nat → Nat → Nat) (demand : Nat → Nat) (pos : 0 < D)
    (box : ∀ i ∈ I, 0 ≤ x i ∧ x i ≤ D) (hp : ∀ e ∈ ps, good D e)
    (sub : bs.Sublist ps)
    (tight : ∀ e ∈ bs, (I.map (fun i => x i * (v e.p i : Int))).sum = D * (demand e.p : Int))
    (active : ∀ e ∈ bs, ∃ i ∈ fractional D I x, 0 < v e.p i)
    (slack : ∀ i ∈ fractional D I x, (ps.map (fun e => (v e.p i : Int) * e.z)).sum ≤ D) :
    (bs.map Entry.z).sum ≤ ((fractional D I x).map x).sum := by
  apply Int.le_of_mul_le_mul_right _ pos
  rw [← mass_scale, ← mass_scale]
  apply matrix_bound bs (fractional D I x) _ _ (fun e i => x i * (v e.p i : Int) * e.z)
  · intro e he
    have h := fractional_row_mass D I x (v e.p) (demand e.p) box (tight e he) (active e he)
    rw [mass_scale _ (fun i => x i * (v e.p i : Int)), Int.mul_comm e.z]
    exact Int.mul_le_mul_of_nonneg_right h (hp e (sub.subset he)).1
  · intro i hi
    have hx := (box i (List.mem_filter.mp hi).1).1
    have h := mass_sublist (fun e => (v e.p i : Int) * e.z) sub
      (fun e he => Int.mul_nonneg (by omega) (hp e he).1)
    have paid := Int.mul_le_mul_of_nonneg_right (Int.le_trans h (slack i hi)) hx
    rw [← mass_scale] at paid
    simpa only [Int.mul_assoc, Int.mul_comm (x i)] using paid

end Erdos708.IntegralBound

/-! ## Row Accounting -/

/-! Collect residual costs by occurrences, including repeated prime factors
in a row and repeated rows. Distinctness is needed only for the prime labels. -/
namespace Erdos708.IntegralBound

def pricedRow (z c : Nat → Nat) (xs : List Nat) : Row :=
  ⟨↑(xs.map z).sum, ↑(xs.map c).sum⟩

private def counted (c : Nat → Nat) (xs : List Nat) (p : Nat) : Int :=
  ↑(xs.count p * c p)

/-- A single occurrence contributes at most once across all tracked labels. -/
private theorem counted_cons (c : Nat → Nat) (x : Nat) (xs labels : List Nat)
    (nd : labels.Nodup) :
    (labels.map (counted c (x::xs))).sum = (labels.map (counted c xs)).sum +
      (if x ∈ labels then (c x : Int) else 0) := by
  induction labels with
  | nil => simp
  | cons p ps ih =>
    obtain ⟨miss,nd'⟩ := List.nodup_cons.mp nd
    simp only [List.map_cons, List.sum_cons]
    rw [ih nd']
    have step : counted c (x::xs) p =
        counted c xs p + (if x = p then (c x : Int) else 0) := by
      by_cases eq : x = p
      · subst x
        simp [counted, Nat.add_mul]
      · simp [counted, eq]
    simp only [step, List.mem_cons]
    by_cases eq : x = p
    · subst x
      simp [miss]
      omega
    · simp only [eq, if_false, false_or]
      omega

private theorem counted_le (c : Nat → Nat) (xs labels : List Nat)
    (nd : labels.Nodup) :
    (labels.map (counted c xs)).sum ≤ ((xs.map c).sum : Int) := by
  induction xs with
  | nil =>
    clear nd
    induction labels with
    | nil => simp
    | cons p ps ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [show counted c [] p = 0 by simp [counted], Int.zero_add]
      exact ih
  | cons x xs ih =>
    rw [counted_cons c x xs labels nd, List.map_cons, List.sum_cons, Int.natCast_add]
    split <;> omega

private theorem sum_append_cost (xs ys : List Nat) :
    (xs ++ ys).sum = xs.sum + ys.sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih, Nat.add_assoc]

private theorem total_charges (rs : List (List Nat)) (z c : Nat → Nat) :
    ((rs.map (pricedRow z c)).map Row.charge).sum = ((rs.flatten.map c).sum : Int) := by
  induction rs with
  | nil => simp
  | cons xs rs ih =>
    simp only [List.map_cons, List.sum_cons, List.flatten_cons, List.map_append,
      sum_append_cost, Int.natCast_add, ih]
    rfl

/-- The sum of the residuals is paid by the charges on the source factors
if every tracked prime occurs at least as often as its demand. -/
theorem collect_residuals (D : Int) (ps : List Entry) (rs : List (List Nat))
    (z c E : Nat → Nat) (nd : (ps.map Entry.p).Nodup)
    (share : ∀ e ∈ ps, (↑(E e.p * c e.p) : Int) = residual D e)
    (demand : ∀ e ∈ ps, E e.p ≤ rs.flatten.count e.p) :
    (ps.map (residual D)).sum ≤ ((rs.map (pricedRow z c)).map Row.charge).sum := by
  rw [total_charges]
  refine Int.le_trans ?_ (counted_le c rs.flatten (ps.map Entry.p) nd)
  rw [List.map_map]
  apply sum_le
  intro e he
  rw [← share e he]
  exact Int.ofNat_le.mpr (Nat.mul_le_mul_right (c e.p) (demand e he))

#print axioms collect_residuals
end Erdos708.IntegralBound

/-! ## Stock Bound -/

namespace Erdos708.IntegralBound

/-- The contribution of a single pure power or mixed product to the stock of q. -/
def stockTerm (M : Nat) (D : Int) (z : Nat → Nat) (q p j : Nat) : Int :=
  if p = q then
    if p ^ j ≤ M then capped D ((j : Int) * z p) else 0
  else
    if p ^ j * q ≤ M then min (D - (z q : Int)) (hinge D ((j : Int) * z p)) else 0

def stockBase (M : Nat) (D : Int) (z : Nat → Nat) (q p : Nat) : Int :=
  ((List.range' 2 (M - 1)).map (stockTerm M D z q p)).sum

/-- Sum over all bases in ps and exponents 2 through M, as in the residual lemma. -/
def stockSum (M : Nat) (D : Int) (ps : List Nat) (z : Nat → Nat) (q : Nat) : Int :=
  (ps.map (stockBase M D z q)).sum

/-- V evaluated on a list of factors with multiplicity. -/
def cappedPrice (D : Int) (ps : List Nat) (z : Nat → Nat) (ys : List Nat) : Int :=
  (ps.map (fun p => min D ((ys.count p : Int) * z p))).sum

private theorem stock_parts (xs : List Nat) (f : Nat → Int)
    (nn : ∀ x ∈ xs, 0 ≤ f x) :
    0 ≤ (xs.map f).sum ∧ ∀ x ∈ xs, f x ≤ (xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨s, t⟩ := ih (fun y h => nn y (List.mem_cons_of_mem x h))
    have a := nn x List.mem_cons_self
    simp only [List.map_cons, List.sum_cons]
    refine ⟨by omega, ?_⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl | h
    · omega
    · have := t y h
      omega

theorem base_parts (M : Nat) (D : Int) (z : Nat → Nat) (q p : Nat)
    (h : (z q : Int) ≤ D) :
    0 ≤ stockBase M D z q p ∧ ∀ j ∈ List.range' 2 (M - 1),
      stockTerm M D z q p j ≤ stockBase M D z q p := by
  apply stock_parts
  intro j _
  unfold stockTerm capped hinge
  split <;> split <;> omega

theorem stock_parts_le (M : Nat) (D : Int) (ps : List Nat) (z : Nat → Nat) (q : Nat)
    (h : (z q : Int) ≤ D) :
    0 ≤ stockSum M D ps z q ∧ ∀ p ∈ ps, stockBase M D z q p ≤ stockSum M D ps z q :=
  stock_parts ps _ (fun p _ => (base_parts M D z q p h).1)

theorem mem_stock_range {M p j : Nat} (hp : 2 ≤ p) (hj : 2 ≤ j)
    (hm : p ^ j ≤ M) : j ∈ List.range' 2 (M - 1) := by
  have lt : j < p ^ j := Nat.lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_left hp j)
  exact List.mem_range'_1.mpr ⟨hj, by omega⟩

/-- A pure power fitting under M contributes its capped excess to its own stock. -/
theorem stock_power (M : Nat) (D : Int) (ps : List Nat) (z : Nat → Nat) (q j : Nat)
    (_nd : ps.Nodup) (lo : ∀ p ∈ ps, 2 ≤ p) (zp : ∀ p ∈ ps, (z p : Int) ≤ D)
    (hq : q ∈ ps) (hj : 2 ≤ j) (hm : q^j ≤ M) :
    capped D (↑j * ↑(z q)) ≤ stockSum M D ps z q := by
  have h := (base_parts M D z q q (zp q hq)).2 j (mem_stock_range (lo q hq) hj hm)
  have b := (stock_parts_le M D ps z q (zp q hq)).2 q hq
  simpa only [stockTerm, if_pos rfl, if_pos hm] using Int.le_trans h b

private theorem power_in_product (p : Nat) (ys : List Nat)
    (lo : ∀ y ∈ ys, 2 ≤ y) : p ^ ys.count p ≤ product ys := by
  induction ys with
  | nil => simp [product]
  | cons x ys ih =>
    have h := ih fun y hy => lo y (List.mem_cons_of_mem x hy)
    rw [product]
    by_cases hx : x = p
    · subst x
      rw [List.count_cons_self, Nat.pow_succ']
      exact Nat.mul_le_mul_left p h
    · rw [List.count_cons_of_ne hx]
      have := lo x List.mem_cons_self
      exact Nat.le_trans h (Nat.le_mul_of_pos_left _ (by omega))

private theorem price_cons (ps : List Nat) (z : Nat → Nat) (ys : List Nat) (x : Nat)
    (nd : ps.Nodup) (hx : x ∈ ps) :
    (ps.map (fun p => ((x :: ys).count p : Int) * z p)).sum =
      (z x : Int) + (ps.map (fun p => (ys.count p : Int) * z p)).sum := by
  induction ps with
  | nil => simp at hx
  | cons p ps ih =>
    obtain ⟨hn, hd⟩ := List.nodup_cons.mp nd
    simp only [List.map_cons, List.sum_cons]
    by_cases he : x = p
    · subst x
      have eq : ps.map (fun t => ((p :: ys).count t : Int) * z t) =
          ps.map (fun t => (ys.count t : Int) * z t) := by
        apply List.map_congr_left
        intro t ht
        have h : p ≠ t := by intro e; exact hn (e ▸ ht)
        rw [List.count_cons_of_ne h]
      rw [eq, List.count_cons_self, Int.natCast_add, Int.add_mul, Int.natCast_one, Int.one_mul]
      omega
    · rw [List.count_cons_of_ne he, ih hd ((List.mem_cons.mp hx).resolve_left he)]
      omega

theorem price_count_sum (ps : List Nat) (z : Nat → Nat) (ys : List Nat)
    (nd : ps.Nodup) (sub : ys ⊆ ps) :
    (ps.map (fun p => (ys.count p : Int) * z p)).sum = (↑(ys.map z).sum : Int) := by
  induction ys with
  | nil =>
    clear sub nd
    induction ps with
    | nil => simp
    | cons p ps ih => simp only [List.map_cons, List.sum_cons, ih]; simp
  | cons x ys ih =>
    rw [price_cons ps z ys x nd (sub List.mem_cons_self),
      ih (fun _ h => sub (List.mem_cons_of_mem x h)), List.map_cons, List.sum_cons,
      Int.natCast_add]

private theorem sum_split_le (ps : List Nat) (f g h : Nat → Int)
    (H : ∀ p ∈ ps, f p ≤ g p + h p) :
    (ps.map f).sum ≤ (ps.map g).sum + (ps.map h).sum := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    have a := H p List.mem_cons_self
    have b := ih (fun y hy => H y (List.mem_cons_of_mem p hy))
    simp only [List.map_cons, List.sum_cons]
    omega

/-- Before the stock reaches the fee, each base separately covers its excess.
For p = q the pure power with exponent j already suffices, since q^j ≤ q^j q. -/
private theorem base_covers (M : Nat) (D : Int) (z : Nat → Nat) (q p j : Nat)
    (hq : 2 ≤ q) (hp : 2 ≤ p) (zq : (z q : Int) ≤ D) (zp : (z p : Int) ≤ D)
    (hm : p ^ j * q ≤ M) (hs : stockBase M D z q p < D - (z q : Int)) :
    (j : Int) * z p ≤ stockBase M D z q p + min D ((j : Int) * z p) := by
  obtain ⟨nn, term⟩ := base_parts M D z q p zq
  by_cases hj : 2 ≤ j
  · have fit := Nat.le_trans (Nat.le_mul_of_pos_right _ (show 0 < q by omega)) hm
    have h := term j (mem_stock_range hp hj fit)
    unfold stockTerm capped hinge at h
    rw [if_pos fit, if_pos hm] at h
    split at h <;> omega
  · have small : j = 0 ∨ j = 1 := by omega
    rcases small with rfl | rfl <;> simp only [Int.natCast_zero, Int.natCast_one,
      Int.zero_mul, Int.one_mul] <;> omega

/-- For every fitting cofactor, the stock either pays all uncapped excess or
already meets the full fee of q. -/
theorem stock_cofactor (M : Nat) (D : Int) (ps : List Nat) (z : Nat → Nat)
    (q : Nat) (ys : List Nat) (nd : ps.Nodup) (lo : ∀ p ∈ ps, 2 ≤ p)
    (zp : ∀ p ∈ ps, (z p : Int) ≤ D) (hq : q ∈ ps)
    (sub : ys ⊆ ps) (hm : q * product ys ≤ M) :
    stockSum M D ps z q ≥ (↑(ys.map z).sum : Int) - cappedPrice D ps z ys ∨
    stockSum M D ps z q ≥ D - (z q : Int) := by
  by_cases hs : stockSum M D ps z q ≥ D - (z q : Int)
  · exact Or.inr hs
  left
  have per : ∀ p ∈ ps, (ys.count p : Int) * z p ≤
      stockBase M D z q p + min D ((ys.count p : Int) * z p) := by
    intro p hp
    have hpow := power_in_product p ys (fun y hy => lo y (sub hy))
    have top := (stock_parts_le M D ps z q (zp q hq)).2 p hp
    apply base_covers M D z q p _ (lo q hq) (lo p hp) (zp q hq) (zp p hp)
    · rw [Nat.mul_comm]
      exact Nat.le_trans (Nat.mul_le_mul_left _ hpow) hm
    · omega
  have paid := sum_split_le ps (fun p => (ys.count p : Int) * z p)
    (stockBase M D z q) (fun p => min D ((ys.count p : Int) * z p)) per
  rw [price_count_sum ps z ys nd sub] at paid
  unfold stockSum cappedPrice
  omega

end Erdos708.IntegralBound

/-! ## Narrow Reduction -/

namespace Erdos708.IntegralBound

/-- Wide intervals handled by the matching argument. -/
def WideRange : Prop :=
  ∀ (A : List Nat) (M start : Nat), A.Nodup → 0 < A.length →
    (∀ a ∈ A, 2 ≤ a ∧ a ≤ M) → 2*A.length^3 ≤ M →
    Covered A.length (product A) (List.range' (start+1) M)

/-- The finite Hall certificates cover all shifts through length 2400. -/
def NarrowBase : Prop :=
  ∀ (A : List Nat) (M start : Nat), A.Nodup → 2 ≤ A.length →
    (∀ a ∈ A, 2 ≤ a ∧ a ≤ M) → 2*A.length ≤ M →
    M ≤ 2400 → M < 2*A.length^3 →
    Covered A.length (product A) (List.range' (start+1) M)

/-- An intermediate sufficient condition on the range between the finite and wide cases. -/
def NarrowBuild : Prop :=
  ∀ (A : List Nat) (M start : Nat), A.Nodup → 11 ≤ A.length →
    (∀ a ∈ A, 2 ≤ a ∧ a ≤ M) → 2*A.length ≤ M →
    2401 ≤ M → M < 2*A.length^3 →
    ∀ T : Nat, T ∣ product A →
      (∀ u : Nat, u < T → u ∣ T → Covered A.length u (List.range' (start+1) M)) →
      ¬ Covered A.length T (List.range' (start+1) M) →
      Nonempty (Inputs A.length T (List.range' (start+1) M))

/-- A finite reflection check: all n≤10 satisfy 2 n³≤2000<2401.
    This eliminates the unbounded n≤10 clause in BaseRange. -/
private theorem small_cube (n : Nat) (hn : n ≤ 10) : 2*n^3 ≤ 2400 := by
  have hlt : n < 11 := by omega
  have h : ∀ x : Fin 11, 2*x.val^3 ≤ 2400 := by decide
  exact h ⟨n,hlt⟩

/-- The strong-induction interface with the infinite wide range removed.
    StrictResult proves the unconditional interval theorem. -/
theorem reduction_without_wide (wide : WideRange) (base : NarrowBase)
    (build : NarrowBuild) : IntervalClaim := by
  intro A M start nd pos bound
  by_cases small : M < 2*A.length
  · exact dense_cover A M start nd bound small
  by_cases one : A.length = 1
  · obtain ⟨a,rfl⟩ := List.length_eq_one_iff.mp one
    have b := bound a (by simp)
    exact singleton_cover a M start b.1 b.2
  by_cases hw : 2*A.length^3 ≤ M
  · exact wide A M start nd pos bound hw
  by_cases special : M ≤ 2400
  · exact base A M start nd (by omega) bound (by omega) special (by omega)
  have nlarge : 11 ≤ A.length := by
    apply Classical.byContradiction
    intro hsmall
    have hb := small_cube A.length (by omega)
    omega
  suffices h : ∀ T, T ∣ product A →
      Covered A.length T (List.range' (start+1) M) from
    h (product A) (Nat.dvd_refl _)
  intro T
  induction T using Nat.strongRecOn with
  | ind T ih =>
    intro hd
    apply Classical.byContradiction
    intro fail
    obtain ⟨c⟩ := build A M start nd nlarge bound (by omega)
      (by omega) (by omega) T hd
      (fun u hu hdiv => ih u hu (Nat.dvd_trans hdiv hd)) fail
    exact fail (cover_of_inputs (List.nodup_range' 1) c)

#print axioms reduction_without_wide

end Erdos708.IntegralBound

/-! ## Base Range Period -/

/-!
Period reduction for the finite base range.  This does not prove BaseRange:
it removes only the infinite quantification over translations of a fixed A.
-/
namespace Erdos708.IntegralBound

private theorem product_mod_shift (T : Nat) :
    ∀ xs : List Nat,
      product (xs.map (fun x => x + T)) % T = product xs % T := by
  intro xs
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hm : (x + T) % T = x % T := by
      simp
    simp only [List.map_cons, product]
    calc
      ((x + T) * product (xs.map (fun y => y + T))) % T =
          ((x + T) % T * (product (xs.map (fun y => y + T)) % T)) % T :=
            Nat.mul_mod _ _ _
      _ = ((x % T) * (product xs % T)) % T := by rw [hm, ih]
      _ = (x * product xs) % T := (Nat.mul_mod _ _ _).symm

private theorem product_dvd_shift (T : Nat) (xs : List Nat)
    (h : T ∣ product xs) :
    T ∣ product (xs.map (fun x => x + T)) := by
  apply Nat.dvd_of_mod_eq_zero
  rw [product_mod_shift]
  exact Nat.mod_eq_zero_of_dvd h

private theorem range_shift (first M T : Nat) :
    (List.range' first M).map (fun x => x + T) =
      List.range' (first + T) M := by
  induction M generalizing first with
  | zero => rfl
  | succ k ih =>
    simp only [List.range'_succ, List.map_cons]
    rw [ih]
    simp [Nat.add_assoc, Nat.add_comm]

theorem covered_shift_period (n T M start : Nat)
    (h : Covered n T (List.range' (start + 1) M)) :
    Covered n T (List.range' ((start + T) + 1) M) := by
  rcases h with ⟨B, hsub, hnodup, hcard, hdiv⟩
  let f : Nat → Nat := fun x => x + T
  have hmap : (B.map f).Sublist (List.range' ((start + T) + 1) M) := by
    have hs := hsub.map f
    rw [range_shift] at hs
    simpa [f, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hs
  have hnodup' : (B.map f).Nodup := by
    apply hnodup.map
    intro x y he
    intro eq
    exact he (Nat.add_right_cancel eq)
  refine ⟨B.map f, hmap, hnodup', ?_, ?_⟩
  · simpa using hcard
  · exact product_dvd_shift T B hdiv

private theorem covered_shift_multiple (n T M r k : Nat)
    (h : Covered n T (List.range' (r + 1) M)) :
    Covered n T (List.range' ((r + T * k) + 1) M) := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    have hnext := covered_shift_period n T M (r + T * k) ih
    simpa [Nat.mul_succ, Nat.add_assoc] using hnext

theorem covered_all_shifts_of_residues (n T M : Nat) (hT : 0 < T)
    (h : ∀ r : Nat, r < T → Covered n T (List.range' (r + 1) M)) :
    ∀ start : Nat, Covered n T (List.range' (start + 1) M) := by
  intro start
  have hr : start % T < T := Nat.mod_lt _ hT
  have hc := covered_shift_multiple n T M (start % T) (start / T)
    (h (start % T) hr)
  simpa only [Nat.mod_add_div] using hc

def BaseRangeResidue : Prop :=
  ∀ (A : List Nat) (M start : Nat), A.Nodup → 2 ≤ A.length →
    (∀ a ∈ A, 2 ≤ a ∧ a ≤ M) → 2 * A.length ≤ M →
    (A.length ≤ 10 ∨ M ≤ 2400) →
    start < product A →
    Covered A.length (product A) (List.range' (start + 1) M)

theorem product_positive (A : List Nat)
    (h : ∀ a ∈ A, 2 ≤ a) : 0 < product A := by
  induction A with
  | nil => simp [product]
  | cons a as ih =>
    have ha : 0 < a := by have := h a (by simp); omega
    have hs : ∀ b ∈ as, 2 ≤ b := by
      intro b hb
      exact h b (by simp [hb])
    simp only [product]
    exact Nat.mul_pos ha (ih hs)

theorem baseRange_iff_residues : BaseRange ↔ BaseRangeResidue := by
  constructor
  · intro all A M start nd hn hbound hsmall hrange hstart
    exact all A M start nd hn hbound hsmall hrange
  · intro checked A M start nd hn hbound hsmall hrange
    have hT : 0 < product A := product_positive A (fun a ha => (hbound a ha).1)
    exact covered_all_shifts_of_residues A.length (product A) M hT
      (fun r hr => checked A M r nd hn hbound hsmall hrange hr) start

#print axioms covered_shift_period
#print axioms covered_all_shifts_of_residues
#print axioms baseRange_iff_residues

end Erdos708.IntegralBound

/-! ## Narrow Base Residue -/

/-!
The finite-shift version of NarrowBase.  BaseBlocks supplies the certificates.
-/
namespace Erdos708.IntegralBound

def NarrowBaseResidue : Prop :=
  ∀ (A : List Nat) (M start : Nat), A.Nodup → 2 ≤ A.length →
    (∀ a ∈ A, 2 ≤ a ∧ a ≤ M) → 2*A.length ≤ M →
    M ≤ 2400 → M < 2*A.length^3 →
    start < product A →
    Covered A.length (product A) (List.range' (start+1) M)

theorem narrowBase_iff_residues : NarrowBase ↔ NarrowBaseResidue := by
  constructor
  · intro h A M start nd hn hbound hdense hsmall hwide hstart
    exact h A M start nd hn hbound hdense hsmall hwide
  · intro checked A M start nd hn hbound hdense hsmall hwide
    have hT : 0 < product A := product_positive A
      (fun a ha => (hbound a ha).1)
    exact covered_all_shifts_of_residues A.length (product A) M hT
      (fun r hr => checked A M r nd hn hbound hdense hsmall hwide hr) start

#print axioms narrowBase_iff_residues
end Erdos708.IntegralBound
