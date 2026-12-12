import SquareRootLimit
import WideFinal
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

/-!
# Marked differences and the reduction to weighted counts
-/

/-! ## Root Records -/

namespace Erdos708.IntegralBound.Root
open Finset
open scoped Classical

/-- A first failure of the quadratic bound, with an attaining interval. -/
structure Record (C n : ℕ) (A : Finset ℕ) (M s : ℕ) : Prop where
  pos : 0 < n
  size : A.card = n
  top : M ∈ A
  bound : ∀ a ∈ A, 2 ≤ a ∧ a ≤ M
  attains : tau A M s = g n
  fails : (C * deficit n)^2 < n
  prior : ∀ m < n, 0 < m → m ≤ (C * deficit m)^2

theorem records (h : ¬ SquareRootLaw) (C : ℕ) :
    ∃ n A M s, Record C n A M s := by
  have bad : ∃ n, 0 < n ∧ (C * deficit n)^2 < n := by
    by_contra! ok
    exact h (squareRootLaw_iff.mpr ⟨C^2, fun n hn => by simpa [mul_pow] using ok n hn⟩)
  obtain ⟨pos,f⟩ := Nat.find_spec bad
  obtain ⟨A,M,s,sz,t,b,e⟩ := (g_isGreatest _ pos).1
  exact ⟨_,A,M,s,pos,sz,t,b,e,f,fun m lt mp =>
    le_of_not_gt fun fail => Nat.find_min bad lt ⟨mp,fail⟩⟩

variable {C n M s : ℕ} {A : Finset ℕ}

theorem Record.big (r : Record C n A M s) : C^2 < n :=
  lt_of_le_of_lt (Nat.pow_le_pow_left (Nat.le_mul_of_pos_right C (deficit_pos n r.pos)) 2) r.fails

theorem Record.narrow (r : Record C n A M s) (hc : 5 ≤ C) : M < (2*n)^5 := by
  by_contra! w
  rw [← r.size] at w
  obtain ⟨B,i,b,d⟩ := sqrt_wide M s A (r.size.symm ▸ r.pos) r.bound w
  rw [r.size] at b
  have l := Nat.sInf_le (s := coverSizes A M s) (m := B.card) ⟨B,i,rfl,d⟩
  change tau A M s ≤ B.card at l
  rw [r.attains] at l
  have e : n.sqrt ≤ 4 * deficit n := by unfold deficit; omega
  have a := Nat.mul_le_mul_right (deficit n) hc
  have p := deficit_pos n r.pos
  have f := r.fails
  have h := Nat.lt_succ_sqrt n
  have t : n.sqrt + 1 ≤ C * deficit n := by omega
  nlinarith

theorem Record.step (r : Record C n A M s) (hc : 0 < C) (hn : 1 < n) :
    g (n-1) + 1 < g n := by
  have e : deficit n ≤ deficit (n-1) := by
    by_contra! lt
    have a := Nat.pow_lt_pow_left (Nat.mul_lt_mul_of_pos_left lt hc) (show 2 ≠ 0 by decide)
    have b := r.prior (n-1) (by omega) (by omega)
    have := r.fails
    omega
  unfold deficit at e
  have := g_lt_two_mul_unconditional n r.pos
  omega
end Erdos708.IntegralBound.Root

/-! ## Root Demand -/

namespace Erdos708.IntegralBound.Root
open Finset
open scoped Classical

def Requires (T M s k : ℕ) : Prop :=
  ∀ B ⊆ Ioc s (s+M), T ∣ ∏ x ∈ B, x → k ≤ B.card

structure Demand (A : Finset ℕ) (M s k T : ℕ) : Prop where
  pos : 0 < T
  divides : T ∣ ∏ a ∈ A, a
  lower : Requires T M s k
  minimal : ∀ t, t ∣ T → t < T → ∃ B ⊆ Ioc s (s+M), t ∣ ∏ x ∈ B, x ∧ B.card < k

variable {C n M s k T : ℕ} {A : Finset ℕ}

theorem Record.demand (r : Record C n A M s) : ∃ T, Demand A M s (g n) T := by
  have pp : 0 < ∏ a ∈ A, a := prod_pos fun a h => (show 0 < 2 by decide).trans_le (r.bound a h).1
  have ex : ∃ t, t ∣ ∏ a ∈ A, a ∧ Requires t M s (g n) := by
    refine ⟨_,dvd_refl _,fun B i d => ?_⟩
    rw [← r.attains]
    exact Nat.sInf_le (s := coverSizes A M s) ⟨B,i,rfl,d⟩
  obtain ⟨d,h⟩ := Nat.find_spec ex
  refine ⟨Nat.find ex,Nat.pos_of_dvd_of_pos d pp,d,h,?_⟩
  intro t dt lt
  by_contra! no
  exact Nat.find_min ex lt ⟨dt.trans d,no⟩

theorem Demand.bound (h : Demand A M s k T) (b : ∀ a ∈ A, 2 ≤ a ∧ a ≤ M) :
    ∀ p ∈ T.primeFactors, p ≤ M := by
  intro p hp
  have d := h.divides
  rw [← toList_toFinset A, list_product_eq _ A.nodup_toList] at d
  obtain ⟨pr,dv,_⟩ := Nat.mem_primeFactors.mp hp
  exact prime_source_le A.toList M T p (fun a ha => b a (mem_toList.mp ha)) d pr dv

theorem Demand.vertex (h : Demand A M s k T) (b : ∀ a ∈ A, 2 ≤ a ∧ a ≤ M)
    (hm : 2401 ≤ M) : Nonempty (LPData M T (intervalList M s) (primesOf T)) := by
  apply vertex_of_scaled scaled_vertex_existence M s T hm h.pos
  apply h.divides.trans
  have t := full_supply A.toList M s A.nodup_toList (fun a ha => b a (mem_toList.mp ha))
  rwa [← list_product_eq _ A.nodup_toList,toList_toFinset] at t

theorem Requires.rounded (h : Requires T M s k) (pos : 0 < T)
    (a : LPData M T (intervalList M s) (primesOf T)) :
    a.D * (k:ℤ) ≤ totalPrice (primesOf T) a.z T -
      ((intervalList M s).map (fun i => hinge a.D (totalPrice (primesOf T) a.z i))).sum +
      ((entries M a.D (primesOf T) a.z).map (fee a.D)).sum := by
  have allp : ∀ p, p ∈ primesOf T ↔ Nat.Prime p ∧ p ∣ T := by
    intro p
    rw [primesOf,mem_toList,Nat.mem_primeFactors_of_ne_zero pos.ne']
  have nd : (primesOf T).Nodup := nodup_toList _
  have pr := fun p hp => ((allp p).mp hp).1
  let B := support (intervalList M s) a.x
  have inc : B.Sublist (intervalList M s) := List.filter_sublist
  have nb := inc.nodup (List.nodup_range' 1)
  have sub : B.toFinset ⊆ Ioc s (s+M) := by
    intro x hx
    have i := inc.subset (List.mem_toFinset.mp hx)
    rw [intervalList,List.mem_range'_1] at i
    exact mem_Ioc.mpr (by omega)
  have d : T ∣ product B := support_product a.D T _ _ a.x valuation (fun p => T.factorization p)
    a.pos a.box (dvd_of_eq (factors_of_support _ nd T pos allp).symm)
    (fun i _ => factors_of_primes _ nd pr i) a.primal
  rw [← list_product_eq B nb] at d
  have sz := h _ sub d
  rw [List.toFinset_card_of_nodup nb] at sz
  have hg : ∀ e ∈ entries M a.D (primesOf T) a.z, good a.D e := actual_good a.zp
  have basis := basis_mass a.D _ a.x _ a.bs valuation (fun p => T.factorization p)
    a.pos a.box hg a.sub a.tight a.active (by
      intro i hi
      simpa only [entries, ledgerEntry, List.map_map, Function.comp_def,
        totalPrice, valuation] using a.slack i hi)
  rw [← a.dual]
  exact (Int.mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr sz) a.pos.le).trans
    (rounded_cost a.D _ a.x _ a.bs hg a.box a.sub a.rank basis)

end Erdos708.IntegralBound.Root

/-! ## Hot Differences -/

/-! Counting source rows by the gaps between consecutive multiples in a marked set. -/

namespace Erdos708.IntegralBound
open Finset

private theorem count_increasing_pairs (H : Finset ℕ) :
    2 * (H.offDiag.filter fun x => x.1 < x.2).card ≤ H.card * H.card - H.card := by
  let P := H.offDiag.filter fun x => x.1 < x.2
  have sub : P ∪ P.image Prod.swap ⊆ H.offDiag := by
    intro x hx
    rcases mem_union.mp hx with h | h
    · exact (mem_filter.mp h).1
    · obtain ⟨y,hy,rfl⟩ := mem_image.mp h
      obtain ⟨left,right,ne⟩ := mem_offDiag.mp (mem_filter.mp hy).1
      exact mem_offDiag.mpr ⟨right,left,ne.symm⟩
  have sep : Disjoint P (P.image Prod.swap) := by
    refine disjoint_left.mpr ?_
    intro x hx h
    obtain ⟨y,hy,rfl⟩ := mem_image.mp h
    exact (mem_filter.mp hy).2.not_gt (mem_filter.mp hx).2
  have count := card_le_card sub
  rw [card_union_of_disjoint sep, card_image_of_injective _ Prod.swap_injective,
      offDiag_card, ← Nat.two_mul] at count
  exact count

/-- Every positive multiple of a marked divisor after the first can be encoded
by two consecutive marked sites. Their difference recovers the divisor, and
the second site recovers the original multiple after undoing the shift.
There is no restriction on the overlap between different sets of multiples. -/
theorem hot_differences (A H : Finset ℕ) (M s : ℕ) (ha : A ⊆ Ioc 0 M)
    (hot : ∀ a ∈ A, ∃ d : ℕ, 0 < d ∧ d < a ∧ d ∣ a ∧
      ∀ x ∈ Ioc s (s+M), d ∣ x → x ∈ H) :
    2 * A.card ≤ H.card * H.card - H.card := by
  let decode := fun x : ℕ × ℕ => x.2 - (x.2 - x.1) * (s / (x.2 - x.1))
  apply le_trans _ (count_increasing_pairs H)
  apply Nat.mul_le_mul_left
  apply card_le_card_of_surjOn decode
  intro a h
  obtain ⟨d,hd,lt,dv,marked⟩ := hot a h
  have le := (mem_Ioc.mp (ha h)).2
  have gap := Nat.le_of_dvd (Nat.sub_pos_of_lt lt) (Nat.dvd_sub dv (dvd_refl d))
  have rem := Nat.mod_lt s hd
  have eq := Nat.mod_add_div s d
  let y := d * (s / d) + a
  have dvd : d ∣ y := Nat.dvd_add (Nat.dvd_mul_right d _) dv
  have yH : y ∈ H := marked y (mem_Ioc.mpr (by unfold y; omega)) dvd
  have xH : y - d ∈ H := marked _ (mem_Ioc.mpr (by unfold y; omega))
    (Nat.dvd_sub dvd (dvd_refl d))
  have step : y - d < y := by unfold y; omega
  refine ⟨(y-d,y), mem_filter.mpr ⟨mem_offDiag.mpr ⟨xH,yH,step.ne⟩,step⟩, ?_⟩
  change y - (y - (y-d)) * (s / (y - (y-d))) = a
  rw [show y - (y-d) = d by unfold y; omega]
  unfold y
  omega

#print axioms hot_differences
end Erdos708.IntegralBound

/-! ## Hot Weight -/

/-! A quadratic bound on the number of high-weight source rows with at least
three prime factors. It applies to the capped prime contributions in the
shifted-interval comparison, even when factors are repeated. -/

namespace Erdos708.IntegralBound
open Finset

/-- A weight sum on the shifted interval pays for the square root of the
number of rows having a proper divisor whose multiples all have weight ≥ 1.1. -/
theorem hot_weight_bound (A : Finset ℕ) (M s : ℕ) (V : ℕ → ℝ) (T : ℝ)
    (ha : A ⊆ Ioc 0 M)
    (budget : (∑ x ∈ Ioc s (s+M), min 1 (max (V x - 1) 0)) ≤ T)
    (hot : ∀ a ∈ A, ∃ d : ℕ, 0 < d ∧ d < a ∧ d ∣ a ∧
      ∀ x ∈ Ioc s (s+M), d ∣ x → 11/10 ≤ V x) :
    2 * (A.card : ℝ) ≤ (10 * T)^2 := by
  classical
  let H := (Ioc s (s+M)).filter fun x => 11/10 ≤ V x
  have marked : ∀ a ∈ A, ∃ d : ℕ, 0 < d ∧ d < a ∧ d ∣ a ∧
      ∀ x ∈ Ioc s (s+M), d ∣ x → x ∈ H := by
    intro a h
    obtain ⟨d,hd,lt,dv,w⟩ := hot a h
    exact ⟨d,hd,lt,dv,fun x hx dx => mem_filter.mpr ⟨hx,w x hx dx⟩⟩
  have cost : (H.card : ℝ) * (1/10) ≤ T := by
    calc
      _ = ∑ _ ∈ H, (1/10 : ℝ) := by simp
      _ ≤ ∑ x ∈ H, min 1 (max (V x - 1) 0) := by
        apply sum_le_sum
        intro x h
        have hx : 11/10 ≤ V x := (mem_filter.mp h).2
        exact le_min (by norm_num) (le_max_of_le_left (by linarith))
      _ ≤ _ := (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        (fun x _ _ => le_min zero_le_one (le_max_right _ _))).trans budget
  have count := (hot_differences A H M s ha marked).trans (Nat.sub_le _ _)
  have hs : (H.card : ℝ) ≤ 10 * T := by linarith
  calc
    _ ≤ (H.card : ℝ) * H.card := by exact_mod_cast count
    _ ≤ _ := by rw [← pow_two]; exact pow_le_pow_left₀ (by positivity) hs 2

private theorem triple_split (a : ℕ) (pos : 0 < a) (h : 3 ≤ a.primeFactorsList.length) :
    ∃ x y z : ℕ, 2 ≤ x ∧ 2 ≤ y ∧ 2 ≤ z ∧ a = x*y*z := by
  obtain ⟨x,y,w,L,e⟩ : ∃ x y w L, a.primeFactorsList = x :: y :: w :: L := by
    cases e : a.primeFactorsList with
    | nil => simp [e] at h
    | cons x l =>
      cases l with
      | nil => simp [e] at h
      | cons y l =>
        cases l with
        | nil => simp [e] at h
        | cons w L => exact ⟨x,y,w,L,rfl⟩
  have eq := Nat.prod_primeFactorsList pos.ne'
  rw [e,List.prod_cons,List.prod_cons,List.prod_cons,← mul_assoc x y] at eq
  have hx := Nat.prime_of_mem_primeFactorsList (n := a) (p := x) (by simp [e])
  have hy := Nat.prime_of_mem_primeFactorsList (n := a) (p := y) (by simp [e])
  have hw := Nat.prime_of_mem_primeFactorsList (n := a) (p := w) (by simp [e])
  have hz : 0 < w * L.prod := by
    by_contra! hn
    rw [Nat.eq_zero_of_le_zero hn, mul_zero] at eq
    omega
  exact ⟨x,y,w * L.prod,hx.two_le,hy.two_le,hw.two_le.trans
    (Nat.le_of_dvd hz (Nat.dvd_mul_right _ _)),eq.symm⟩

/-- The three pair products cover each factor twice. The inequality on V
expresses this property after capping the weights. -/
theorem hot_triples (A : Finset ℕ) (M s : ℕ) (V : ℕ → ℝ) (T : ℝ)
    (ha : A ⊆ Ioc 0 M)
    (budget : (∑ x ∈ Ioc s (s+M), min 1 (max (V x - 1) 0)) ≤ T)
    (mono : ∀ d x : ℕ, 0 < d → 0 < x → d ∣ x → V d ≤ V x)
    (pair : ∀ x y z : ℕ, 2 ≤ x → 2 ≤ y → 2 ≤ z →
      2 * V (x*y*z) ≤ V (x*y) + V (y*z) + V (z*x))
    (rows : ∀ a ∈ A, 3 ≤ a.primeFactorsList.length ∧ 19/10 ≤ V a) :
    2 * (A.card : ℝ) ≤ (10 * T)^2 := by
  apply hot_weight_bound A M s V T ha budget
  intro a h
  obtain ⟨rank,high⟩ := rows a h
  obtain ⟨x,y,z,hx,hy,hz,eq⟩ := triple_split a (mem_Ioc.mp (ha h)).1 rank
  have claim (d k : ℕ) (hd : 0 < d) (hk : 2 ≤ k) (prod : a = d*k) (big : 11/10 ≤ V d) :
      ∃ d : ℕ, 0 < d ∧ d < a ∧ d ∣ a ∧ ∀ t ∈ Ioc s (s+M), d ∣ t → 11/10 ≤ V t := by
    refine ⟨d,hd,?_,⟨k,prod⟩,fun t ht dt =>
      big.trans (mono d t hd (lt_of_le_of_lt (Nat.zero_le _) (mem_Ioc.mp ht).1) dt)⟩
    rw [prod]
    simpa using Nat.mul_lt_mul_of_pos_left (show 1 < k by omega) hd
  rw [eq] at high
  by_cases hxy : 11/10 ≤ V (x*y)
  · exact claim _ _ (by positivity) hz eq hxy
  by_cases hyz : 11/10 ≤ V (y*z)
  · exact claim (y*z) x (by positivity) hx (by rw [eq]; ac_rfl) hyz
  exact claim (z*x) y (by positivity) hy (by rw [eq]; ac_rfl)
    (by linarith [pair x y z hx hy hz])

/-- The capped weight of a positive integer at a finite set of prime bases. -/
noncomputable def hotCapped (P : Finset ℕ) (z : ℕ → ℝ) (a : ℕ) :=
  ∑ p ∈ P, min 1 (z p * (a.factorization p : ℝ))

private theorem cap_pairs (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    2 * min 1 (a+b+c) ≤ min 1 (a+b) + min 1 (b+c) + min 1 (c+a) := by
  have m := min_le_left (1 : ℝ) (a+b+c)
  have n := min_le_right (1 : ℝ) (a+b+c)
  rcases min_choice 1 (a+b) with u|u <;>
    rcases min_choice 1 (b+c) with v|v <;>
    rcases min_choice 1 (c+a) with w|w <;> rw [u,v,w] <;> linarith

theorem hotCapped_mono (P : Finset ℕ) (z : ℕ → ℝ) (hz : ∀ p ∈ P, 0 ≤ z p)
    (d x : ℕ) (hd : 0 < d) (hx : 0 < x) (dv : d ∣ x) :
    hotCapped P z d ≤ hotCapped P z x := by
  apply sum_le_sum
  intro p h
  have le : d.factorization p ≤ x.factorization p :=
    (Nat.factorization_le_iff_dvd hd.ne' hx.ne').mpr dv p
  exact min_le_min le_rfl (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr le) (hz p h))

theorem hotCapped_pairs (P : Finset ℕ) (z : ℕ → ℝ) (hz : ∀ p ∈ P, 0 ≤ z p)
    (x y w : ℕ) (hx : 2 ≤ x) (hy : 2 ≤ y) (hw : 2 ≤ w) :
    2 * hotCapped P z (x*y*w) ≤
      hotCapped P z (x*y) + hotCapped P z (y*w) + hotCapped P z (w*x) := by
  have nx : x ≠ 0 := by omega
  have ny : y ≠ 0 := by omega
  have nw : w ≠ 0 := by omega
  unfold hotCapped
  rw [mul_sum,← sum_add_distrib,← sum_add_distrib]
  apply sum_le_sum
  intro p h
  have hp := hz p h
  simp only [Nat.factorization_mul (mul_ne_zero nx ny) nw,
    Nat.factorization_mul nx ny, Nat.factorization_mul ny nw, Nat.factorization_mul nw nx,
    Finsupp.add_apply, Nat.cast_add, mul_add]
  exact cap_pairs _ _ _ (by positivity) (by positivity) (by positivity)

/-- For the actual capped weight, a row of weight at least 1.9 with at least
three prime factors always has a proper divisor of weight at least 1.1. -/
theorem hot_capped_triples (A : Finset ℕ) (M s : ℕ) (P : Finset ℕ) (z : ℕ → ℝ)
    (T : ℝ) (ha : A ⊆ Ioc 0 M) (hz : ∀ p ∈ P, 0 ≤ z p)
    (budget : (∑ x ∈ Ioc s (s+M), min 1 (max (hotCapped P z x - 1) 0)) ≤ T)
    (rows : ∀ a ∈ A, 3 ≤ a.primeFactorsList.length ∧ 19/10 ≤ hotCapped P z a) :
    2 * (A.card : ℝ) ≤ (10 * T)^2 :=
  hot_triples A M s _ T ha budget (hotCapped_mono P z hz) (hotCapped_pairs P z hz) rows

#print axioms hot_weight_bound
#print axioms hot_triples
#print axioms hot_capped_triples
end Erdos708.IntegralBound

/-! ## Weighted Rows -/

/-! Classifying rows of weight at least 39/20, including saturated prime powers. -/
namespace Erdos708.IntegralBound.Root
open Finset
noncomputable section

def mass (P : Finset ℕ) (z : ℕ → ℝ) (a : ℕ) :=
  ∑ p ∈ P, z p * (a.factorization p : ℝ)

def marked (P : Finset ℕ) (z : ℕ → ℝ) (a : ℕ) : Prop :=
  ∃ d : ℕ, 0 < d ∧ d < a ∧ d ∣ a ∧ 11/10 ≤ hotCapped P z d

theorem cap_floor (P : Finset ℕ) (z : ℕ → ℝ)
    (hz : ∀ p ∈ P, 0 ≤ z p) (a : ℕ) :
    min 1 (mass P z a) ≤ hotCapped P z a := by
  by_cases h : ∀ p ∈ P, z p * (a.factorization p : ℝ) ≤ 1
  · apply (min_le_right _ _).trans
    apply sum_le_sum
    intro p hp
    exact le_min (h p hp) le_rfl
  push Not at h
  obtain ⟨p,hp,h⟩ := h
  apply (min_le_left _ _).trans
  unfold hotCapped
  rw [← sum_erase_add _ _ hp,min_eq_left h.le]
  exact le_add_of_nonneg_left (sum_nonneg fun q hq =>
    le_min zero_le_one (mul_nonneg (hz _ (mem_erase.mp hq).2) (by positivity)))

theorem saturation (P : Finset ℕ) (z : ℕ → ℝ)
    (hz : ∀ p ∈ P, 0 ≤ z p ∧ z p ≤ 1) (a p : ℕ) (ha : 0 < a)
    (hp : p ∈ P) (pr : p.Prime) (high : 39/20 ≤ mass P z a)
    (sat : 1 < z p * (a.factorization p : ℝ))
    (small : z p * (a.factorization p : ℝ) ≤ 33/20) :
    marked P z a := by
  have zp := hz p hp
  have e : 2 ≤ a.factorization p := by
    by_contra! l
    have l' : (a.factorization p : ℝ) ≤ 1 := by exact_mod_cast (show a.factorization p ≤ 1 by omega)
    nlinarith
  have dv : p ∣ a := by
    simpa using (pow_dvd_pow p (show 1 ≤ a.factorization p by omega)).trans (Nat.ordProj_dvd a p)
  obtain ⟨d,eq⟩ := dv
  have hd : 0 < d := Nat.pos_of_ne_zero (by intro h; simp [h] at eq; omega)
  have lt : d < a := by rw [eq]; exact lt_mul_of_one_lt_left hd pr.one_lt
  refine ⟨d,hd,lt,eq ▸ dvd_mul_left _ _,?_⟩
  have factor : a.factorization = Finsupp.single p 1 + d.factorization := by
    rw [eq,Nat.factorization_mul pr.ne_zero hd.ne',pr.factorization]
  have away : mass (P.erase p) z d + z p * (a.factorization p : ℝ) = mass P z a := by
    unfold mass
    rw [← sum_erase_add _ _ hp]
    congr 1
    apply sum_congr rfl
    intro q hq
    simp [factor,(mem_erase.mp hq).1]
  have dp : a.factorization p = 1 + d.factorization p := by simp [factor]
  have half : z p * (a.factorization p : ℝ) ≤ 2 * (z p * (d.factorization p : ℝ)) := by
    have ed : (a.factorization p : ℝ) ≤ 2 * (d.factorization p : ℝ) := by
      exact_mod_cast (show a.factorization p ≤ 2 * d.factorization p by omega)
    nlinarith
  have h := cap_floor (P.erase p) z (fun q hq => (hz _ (mem_erase.mp hq).2).1) d
  unfold hotCapped at *
  rw [← sum_erase_add _ _ hp]
  rcases min_choice (1:ℝ) (mass (P.erase p) z d) with l|l <;>
    rw [l] at h <;> rcases min_choice (1:ℝ) (z p * (d.factorization p : ℝ)) with k|k <;>
    rw [k] <;> linarith


theorem prime_mass (P : Finset ℕ) (z : ℕ → ℝ) {p : ℕ} (pr : p.Prime) :
    mass P z p = if p ∈ P then z p else 0 := by
  by_cases h : p ∈ P <;> simp [mass, pr.factorization, Finsupp.single_apply, apply_ite, h]

theorem mass_mul (P : Finset ℕ) (z : ℕ → ℝ) {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    mass P z (a*b) = mass P z a + mass P z b := by
  simp [mass, Nat.factorization_mul ha hb, mul_add, sum_add_distrib]

def strong (P : Finset ℕ) (z : ℕ → ℝ) (a : ℕ) : Prop :=
  ∃ p ∈ P, 33/20 < z p * (a.factorization p : ℝ)

theorem classify (P : Finset ℕ) (z : ℕ → ℝ)
    (pr : ∀ p ∈ P, Nat.Prime p) (hz : ∀ p ∈ P, 0 ≤ z p ∧ z p ≤ 1)
    (a : ℕ) (ha : 0 < a) (high : 39/20 ≤ mass P z a) :
    strong P z a ∨ marked P z a ∨
    (3 ≤ a.primeFactorsList.length ∧ 19/10 ≤ hotCapped P z a) ∨
    ∃ p ∈ P, ∃ q ∈ P, a = p*q ∧ 19/20 ≤ z p ∧ 19/20 ≤ z q := by
  by_cases h : strong P z a
  · exact .inl h
  right
  by_cases sat : ∃ p ∈ P, 1 < z p * (a.factorization p : ℝ)
  · obtain ⟨p,hp,b⟩ := sat
    exact .inl (saturation P z hz a p ha hp (pr p hp) high b
      (le_of_not_gt fun c => h ⟨p,hp,c⟩))
  push Not at sat
  right
  by_cases big : 3 ≤ a.primeFactorsList.length
  · left
    have cap : hotCapped P z a = mass P z a :=
      sum_congr rfl fun p hp => min_eq_right (sat p hp)
    exact ⟨big,by linarith⟩
  right
  have prod := Nat.prod_primeFactorsList ha.ne'
  have up (p : ℕ) (hp : p.Prime) : mass P z p ≤ 1 := by
    rw [prime_mass P z hp]
    split
    · exact (hz _ ‹_›).2
    · norm_num
  cases e : a.primeFactorsList with
  | nil =>
    rw [e,List.prod_nil] at prod
    rw [← prod] at high
    norm_num [mass] at high
  | cons p l =>
    have pp := Nat.prime_of_mem_primeFactorsList (n := a) (p := p) (by simp [e])
    cases l with
    | nil =>
      simp [e] at prod
      rw [← prod] at high
      linarith [up p pp]
    | cons q l =>
      have pq := Nat.prime_of_mem_primeFactorsList (n := a) (p := q) (by simp [e])
      have em : l = [] := by
        rw [e,List.length_cons,List.length_cons] at big
        exact List.length_eq_zero_iff.mp (by omega)
      simp [e,em] at prod
      rw [← prod,mass_mul P z pp.ne_zero pq.ne_zero] at high
      have lo (r : ℕ) (hr : r.Prime) (u : 19/20 ≤ mass P z r) :
          r ∈ P ∧ 19/20 ≤ z r := by
        rw [prime_mass P z hr] at u
        split at u
        · exact ⟨by assumption,u⟩
        · norm_num at u
      obtain ⟨u,w⟩ := lo p pp (by linarith [up q pq])
      obtain ⟨v,y⟩ := lo q pq (by linarith [up p pp])
      exact ⟨p,u,q,v,prod.symm,w,y⟩
end
end Erdos708.IntegralBound.Root

/-! ## Prime Return -/

/-! Large prime labels may all land on the same interval site. The increase
of the hinge still pays nine tenths for each distinct label. -/
namespace Erdos708.IntegralBound.Root
open Finset
noncomputable section

def small (P : Finset ℕ) (M : ℕ) := P.filter fun p => p*p ≤ M
def lights (P : Finset ℕ) (z : ℕ → ℝ) (M : ℕ) :=
  (small P M).filter fun p => 19/20 ≤ z p

def large (P : Finset ℕ) (z : ℕ → ℝ) (M : ℕ) :=
  P.filter fun q => M < q*q ∧ 19/20 ≤ z q ∧ ∃ p ∈ lights P z M, p*q ≤ M

def paid (P : Finset ℕ) (z : ℕ → ℝ) (M : ℕ) :=
  lights P z M ∪ large P z M

def gain (P : Finset ℕ) (z : ℕ → ℝ) (M s : ℕ) :=
  ∑ x ∈ Ioc s (s+M), (max (hotCapped P z x - 1) 0 -
    max (hotCapped (small P M) z x - 1) 0)

theorem paid_mem (P : Finset ℕ) (z : ℕ → ℝ) (M p q : ℕ)
    (hp : p ∈ P) (hq : q ∈ P) (zp : 19/20 ≤ z p) (zq : 19/20 ≤ z q)
    (h : p*q ≤ M) : p ∈ paid P z M := by
  by_cases l : p*p ≤ M
  · exact mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr ⟨hp,l⟩,zp⟩)
  have pq : q ≤ p := le_of_not_gt fun hq' => l ((Nat.mul_le_mul_left p hq'.le).trans h)
  exact mem_union_right _ (mem_filter.mpr ⟨hp,by omega,zp,q,
    mem_filter.mpr ⟨mem_filter.mpr ⟨hq,(Nat.mul_le_mul_right q pq).trans h⟩,zq⟩,
    by rw [mul_comm];exact h⟩)

private theorem base_weight (P : Finset ℕ) (z : ℕ → ℝ) (hz : ∀ p ∈ P, 0 ≤ z p)
    (p x : ℕ) (hp : p ∈ P) (pr : p.Prime) (high : 19/20 ≤ z p)
    (hx : 0 < x) (div : p ∣ x) :
    19/20 ≤ hotCapped P z x := by
  refine le_trans ?_ (hotCapped_mono P z hz p x pr.pos hx div)
  unfold hotCapped
  rw [← sum_erase_add _ _ hp,pr.factorization_self,Nat.cast_one,mul_one]
  exact le_add_of_nonneg_of_le (sum_nonneg fun r hr =>
    le_min zero_le_one (mul_nonneg (hz _ (mem_erase.mp hr).2) (by positivity)))
    (le_min (by norm_num) high)

theorem large_return (P : Finset ℕ) (z : ℕ → ℝ) (M s : ℕ)
    (pr : ∀ p ∈ P, Nat.Prime p) (hz : ∀ p ∈ P, 0 ≤ z p) :
    9/10 * ((large P z M).card : ℝ) ≤ gain P z M s := by
  let Q := large P z M
  let L := small P M
  let I := Ioc s (s+M)
  have wit (q : ℕ) (hq : q ∈ Q) :
      ∃ x ∈ I, q ∣ x ∧ 19/20 ≤ hotCapped L z x := by
    obtain ⟨mq,_,_,p,hp,fit⟩ := mem_filter.mp hq
    obtain ⟨pl,wp⟩ := mem_filter.mp hp
    have sub : L ⊆ P := filter_subset _ _
    have pp := pr p (sub pl)
    have pos := Nat.mul_pos pp.pos (pr q mq).pos
    let x := (s/(p*q)+1)*(p*q)
    have a : s < x := (Nat.div_lt_iff_lt_mul pos).mp (Nat.lt_succ_self _)
    have b : x ≤ s+M := by
      unfold x
      rw [Nat.succ_mul]
      exact Nat.add_le_add (Nat.div_mul_le_self _ _) fit
    have d : p*q ∣ x := dvd_mul_left _ _
    exact ⟨x,mem_Ioc.mpr ⟨a,b⟩,(dvd_mul_left _ _).trans d,
      base_weight L z (fun r hr => hz r (sub hr)) p x pl pp wp (by omega)
        ((dvd_mul_right _ _).trans d)⟩
  choose! f hf dv rich using wit
  let D := fun x => Q.filter (fun q => f q = x)
  have one (x : ℕ) (hx : x ∈ I) :
      9/10 * ((D x).card : ℝ) ≤ max (hotCapped P z x - 1) 0 - max (hotCapped L z x - 1) 0 := by
    have pos : 0 < x := (Nat.zero_le s).trans_lt (mem_Ioc.mp hx).1
    have sub : L ∪ D x ⊆ P := union_subset (filter_subset _ _)
      ((filter_subset _ _).trans (filter_subset _ _))
    have dis : Disjoint L (D x) := by
      refine disjoint_left.mpr fun q ql qd => ?_
      exact (not_lt.mpr (mem_filter.mp ql).2) (mem_filter.mp (mem_filter.mp qd).1).2.1
    have u : hotCapped L z x + 19/20 * ((D x).card : ℝ) ≤ hotCapped P z x := by
      have inc : hotCapped (L ∪ D x) z x ≤ hotCapped P z x :=
        sum_le_sum_of_subset_of_nonneg sub (fun q hq _ =>
          le_min zero_le_one (mul_nonneg (hz _ hq) (by positivity)))
      unfold hotCapped at *
      rw [sum_union dis] at inc
      apply le_trans _ inc
      apply add_le_add le_rfl
      rw [mul_comm, ← nsmul_eq_mul, ← sum_const]
      apply sum_le_sum
      intro q hq
      obtain ⟨m,e⟩ := mem_filter.mp hq
      have w : q ∣ x := e ▸ dv q m
      have pq := pr q (mem_filter.mp m).1
      have v := (Nat.factorization_le_iff_dvd pq.ne_zero pos.ne').mpr w q
      rw [pq.factorization_self] at v
      have v' : (1:ℝ) ≤ x.factorization q := by exact_mod_cast v
      exact le_min (by norm_num) (by nlinarith [(mem_filter.mp m).2.2.1,hz q (mem_filter.mp m).1])
    have c : 0 ≤ ((D x).card : ℝ) := by positivity
    rw [le_sub_iff_add_le]
    rcases max_choice (hotCapped L z x - 1) 0 with e|e
    · rw [e]; exact le_max_of_le_left (by linarith)
    rw [e]
    by_cases h : (D x).Nonempty
    · obtain ⟨q,m⟩ := h
      have k : (1:ℝ) ≤ (D x).card := by exact_mod_cast card_pos.mpr ⟨q,m⟩
      obtain ⟨mq,eq⟩ := mem_filter.mp m
      have r := rich q mq
      rw [eq] at r
      exact le_max_of_le_left (by linarith)
    · rw [not_nonempty_iff_eq_empty.mp h];simp
  have cnt : (∑ x ∈ I, (D x).card) = Q.card := card_eq_sum_card_fiberwise hf |>.symm
  unfold gain
  apply le_trans _ (sum_le_sum one)
  rw [← mul_sum, ← Nat.cast_sum,cnt]

end
end Erdos708.IntegralBound.Root

/-! ## Weighted Count -/

/-! A finite inequality with no assumptions on LP optimality, the distribution
of primes, the density of the input, or the translate. -/
namespace Erdos708.IntegralBound.Root
open Finset
noncomputable section
open scoped Classical

def powers (P : Finset ℕ) (z : ℕ → ℝ) (M : ℕ) :=
  P.filter fun p => ∃ j : ℕ, p^j ≤ M ∧ 33/20 < z p * j

def cost (P : Finset ℕ) (z : ℕ → ℝ) (M s : ℕ) :=
  ∑ x ∈ Ioc s (s+M), min 1 (max (hotCapped P z x - 1) 0)

def low (A P : Finset ℕ) (z : ℕ → ℝ) :=
  A.filter fun a => mass P z a < 39/20

theorem power_count (A P : Finset ℕ) (z : ℕ → ℝ) (M k : ℕ)
    (ha : A ⊆ Ioc 0 M) (pr : ∀ p ∈ P, Nat.Prime p)
    (localize : ∀ p ∈ P, ∀ j : ℕ, p^j ≤ M → 33/20 < z p * j → M / p^j ≤ k) :
    (A.filter (strong P z)).card ≤ (powers P z M).card * k := by
  let T := powers P z M
  have first (p : ℕ) (h : p ∈ T) :
      ∃ j : ℕ, (p^j ≤ M ∧ 33/20 < z p * j) ∧
        ∀ i : ℕ, p^i ≤ M → 33/20 < z p * i → j ≤ i := by
    have e : ∃ j : ℕ, p^j ≤ M ∧ 33/20 < z p * j := (mem_filter.mp h).2
    exact ⟨Nat.find e,Nat.find_spec e,fun i u v => Nat.find_min' e ⟨u,v⟩⟩
  choose! j hj least using first
  let decode := fun t : ℕ × ℕ => t.1 ^ j t.1 * t.2
  have i : A.filter (strong P z) ⊆ (T ×ˢ Ioc 0 k).image decode := by
    intro a h
    obtain ⟨m,p,hp,w⟩ := mem_filter.mp h
    obtain ⟨pos,hi⟩ := mem_Ioc.mp (ha m)
    have fit := (Nat.le_of_dvd pos (Nat.ordProj_dvd a p)).trans hi
    have t : p ∈ T := mem_filter.mpr ⟨hp,_,fit,w⟩
    have d : p^(j p) ∣ a := (pow_dvd_pow p (least p t _ fit w)).trans (Nat.ordProj_dvd a p)
    have e := Nat.mul_div_cancel' d
    have pp := pow_pos (pr p hp).pos (j p)
    refine mem_image.mpr ⟨(p,a / p^(j p)),mem_product.mpr ⟨t,mem_Ioc.mpr ⟨?_,?_⟩⟩,e⟩
    · exact Nat.div_pos (Nat.le_of_dvd pos d) pp
    · exact (Nat.div_le_div_right hi).trans (localize p hp _ (hj p t).1 (hj p t).2)
  simpa [T] using (card_le_card i).trans card_image_le

theorem row_count (A P : Finset ℕ) (z : ℕ → ℝ) (M s k : ℕ)
    (ha : A ⊆ Ioc 0 M) (pr : ∀ p ∈ P, Nat.Prime p)
    (hz : ∀ p ∈ P, 0 ≤ z p ∧ z p ≤ 1)
    (localize : ∀ p ∈ P, ∀ j : ℕ, p^j ≤ M → 33/20 < z p * j → M / p^j ≤ k) :
    (A.card : ℝ) ≤ (low A P z).card + ((powers P z M).card : ℝ) * k +
      (10 * cost P z M s)^2 + (((lights P z M).card : ℝ) + 10/9 * gain P z M s)^2 := by
  let U := A.filter (strong P z)
  let H := A.filter (marked P z)
  let D := A.filter fun a => 3 ≤ a.primeFactorsList.length ∧ 19/10 ≤ hotCapped P z a
  let T := paid P z M
  let E := (T ×ˢ T).image fun i => i.1*i.2
  have cover : A ⊆ (((low A P z ∪ U) ∪ H) ∪ D) ∪ E := by
    intro a h
    obtain ⟨pos,hi⟩ := mem_Ioc.mp (ha h)
    simp only [mem_union]
    by_cases l : mass P z a < 39/20
    · exact Or.inl (Or.inl (Or.inl (Or.inl (mem_filter.mpr ⟨h,l⟩))))
    rcases classify P z pr hz a pos (le_of_not_gt l) with u|v|w|⟨p,hp,q,hq,e,b,c⟩
    · exact Or.inl (Or.inl (Or.inl (Or.inr (mem_filter.mpr ⟨h,u⟩))))
    · exact Or.inl (Or.inl (Or.inr (mem_filter.mpr ⟨h,v⟩)))
    · exact Or.inl (Or.inr (mem_filter.mpr ⟨h,w⟩))
    · right
      rw [e] at hi
      exact mem_image.mpr ⟨(p,q),mem_product.mpr ⟨paid_mem P z M p q hp hq b c hi,
        paid_mem P z M q p hq hp c b (by rwa [mul_comm])⟩,e.symm⟩
  have count : A.card ≤ (low A P z).card + (powers P z M).card*k + H.card + D.card + T.card^2 := by
    have u : U.card ≤ _ := power_count A P z M k ha pr localize
    have y : E.card ≤ T.card^2 := by simpa [pow_two] using
      (card_image_le (s := T ×ˢ T) (f := fun i => i.1*i.2))
    have := card_le_card cover
    have c1 := card_union_le (low A P z) U
    have c2 := card_union_le (low A P z ∪ U) H
    have c3 := card_union_le (low A P z ∪ U ∪ H) D
    have c4 := card_union_le (low A P z ∪ U ∪ H ∪ D) E
    omega
  have nn := fun p h => (hz p h).1
  have h1 := hot_weight_bound H M s (hotCapped P z) (cost P z M s)
    ((filter_subset _ _).trans ha) le_rfl (by
      intro a h
      obtain ⟨d,pos,lt,dv,high⟩ := (mem_filter.mp h).2
      exact ⟨d,pos,lt,dv,fun x hx dx => high.trans
        (hotCapped_mono P z nn d x pos ((Nat.zero_le s).trans_lt (mem_Ioc.mp hx).1) dx)⟩)
  have h2 := hot_capped_triples D M s P z (cost P z M s)
    ((filter_subset _ _).trans ha) nn le_rfl (fun a h => (mem_filter.mp h).2)
  have b : (T.card : ℝ) ≤ (lights P z M).card + 10/9 * gain P z M s := by
    have u : (T.card : ℝ) ≤ ((lights P z M).card : ℝ) + (large P z M).card := by
      exact_mod_cast card_union_le (lights P z M) (large P z M)
    linarith [large_return P z M s pr nn]
  have h3 := pow_le_pow_left₀ (by positivity) b 2
  have realCount := Nat.cast_le (α := ℝ) |>.mpr count
  push_cast at realCount
  linarith

end
end Erdos708.IntegralBound.Root

/-! ## Root Gap -/

namespace Erdos708.IntegralBound.Root
open Finset
noncomputable section

def excess (P : Finset ℕ) (z : ℕ → ℝ) (M : ℕ) :=
  ∑ a ∈ Ioc 0 M, max (hotCapped P z a - 2) 0

def gap (P : Finset ℕ) (z : ℕ → ℝ) (M s : ℕ) :=
  (∑ x ∈ Ioc s (s+M), max (hotCapped P z x - 1) 0) - excess P z M

def Scaled (P : Finset ℕ) (z : ℕ → ℝ) :=
  ∃ (D : ℤ) (u : ℕ → ℕ), 0 < D ∧ ∀ p ∈ P, (D:ℝ) * z p = u p

theorem comparison (P : Finset ℕ) (z : ℕ → ℝ) (M s : ℕ) (hm : 2401 ≤ M)
    (pr : ∀ p ∈ P, p.Prime) (pm : ∀ p ∈ P, p ≤ M)
    (hi : ∀ p ∈ P, z p ≤ 1) (sc : Scaled P z) :
    cost P z M s ≤ 2 * gap P z M s := by
  obtain ⟨D,u,hd,e⟩ := sc
  have dp : 0 < (D:ℝ) := by exact_mod_cast hd
  have cap (x : ℕ) : (siteCap D P.toList u x : ℝ) = D * hotCapped P z x := by
    unfold siteCap hotCapped
    rw [← List.sum_toFinset _ P.nodup_toList, toList_toFinset, Int.cast_sum, mul_sum]
    apply sum_congr rfl
    intro p hp
    rw [Int.cast_min,Int.cast_mul,Int.cast_natCast,Int.cast_natCast,
      mul_min_of_nonneg _ _ dp.le,mul_one,← mul_assoc,e p hp,mul_comm]
  have le (p) (h : p ∈ P.toList) : (u p : ℤ) ≤ D := by
    have hp := mem_toList.mp h
    have t : (u p : ℝ) ≤ D := by rw [← e p hp]; exact mul_le_of_le_one_right dp.le (hi p hp)
    exact_mod_cast t
  have a := capped_gap_proved M s D P.toList u hm hd P.nodup_toList
    (fun p h => pr _ (mem_toList.mp h)) (fun p h => pm _ (mem_toList.mp h)) le
  have eq : List.range' 1 M = intervalList M 0 := rfl
  rw [eq,CapShift.cap_interval_sum,CapShift.cap_interval_sum,CapShift.cap_interval_sum,zero_add] at a
  have b := (Int.cast_le (R := ℝ)).mpr a
  simp only [siteWeight,capped,hinge,Int.cast_add,Int.cast_mul,Int.cast_ofNat,Int.cast_sum,
    Int.cast_max,Int.cast_min,Int.cast_sub,Int.cast_zero,cap] at b
  apply le_of_mul_le_mul_left _ dp
  unfold cost gap excess
  rw [mul_left_comm (D:ℝ) 2, mul_sub (D:ℝ)]
  simp only [mul_sum _ _ (D:ℝ),mul_min_of_nonneg _ _ dp.le,mul_max_of_nonneg _ _ dp.le,
    mul_sub,mul_one,mul_zero,mul_comm (D:ℝ) 2]
  linarith

theorem gain_le (P : Finset ℕ) (z : ℕ → ℝ) (M s : ℕ) (hm : 2401 ≤ M)
    (pr : ∀ p ∈ P, p.Prime) (pm : ∀ p ∈ P, p ≤ M)
    (hi : ∀ p ∈ P, z p ≤ 1) (sc : Scaled P z) :
    gain P z M s ≤ gap P z M s + (excess P z M - excess (small P M) z M) := by
  have sub : small P M ⊆ P := filter_subset _ _
  have l := comparison (small P M) z M s hm (fun p h => pr p (sub h))
    (fun p h => pm p (sub h)) (fun p h => hi p (sub h)) (by
      obtain ⟨D,u,pos,e⟩ := sc
      exact ⟨D,u,pos,fun p h => e p (sub h)⟩)
  have c : 0 ≤ cost (small P M) z M s :=
    sum_nonneg fun _ _ => le_min (by norm_num) (le_max_right _ _)
  unfold gap at *
  rw [gain,sum_sub_distrib]
  linarith
end
end Erdos708.IntegralBound.Root

/-! ## Root Prices -/

namespace Erdos708.IntegralBound.Root
open Finset
noncomputable section

def bill (P : Finset ℕ) (z : ℕ → ℝ) (M s : ℕ) :=
  ∑ x ∈ Ioc s (s+M), max (mass P z x - 1) 0

def fees (P : Finset ℕ) (z : ℕ → ℝ) := ∑ p ∈ P, (1 - z p)

structure Prices (T M s k : ℕ) (z : ℕ → ℝ) : Prop where
  unit : ∀ p ∈ T.primeFactors, 0 ≤ z p ∧ z p ≤ 1
  scaled : Scaled T.primeFactors z
  lower : (k:ℝ) + bill T.primeFactors z M s ≤
    mass T.primeFactors z T + fees T.primeFactors z

theorem cast_price (P : Finset ℕ) (z : ℕ → ℝ) (D : ℤ) (u : ℕ → ℕ)
    (e : ∀ p ∈ P, (D:ℝ)*z p = u p) (x : ℕ) :
    (totalPrice P.toList u x : ℝ) = D * mass P z x := by
  unfold totalPrice mass
  rw [← List.sum_toFinset _ P.nodup_toList,toList_toFinset,Int.cast_sum,mul_sum]
  apply sum_congr rfl
  intro p hp
  rw [Int.cast_mul,Int.cast_natCast,Int.cast_natCast,← mul_assoc,e p hp,mul_comm]

theorem Demand.prices {A : Finset ℕ} {M s k T : ℕ}
    (h : Demand A M s k T) (b : ∀ a ∈ A, 2 ≤ a ∧ a ≤ M) (hm : 2401 ≤ M) :
    ∃ z, Prices T M s k z := by
  obtain ⟨a⟩ := h.vertex b hm
  let P := T.primeFactors
  let z := fun p => (a.z p:ℝ) / a.D
  have dp : 0 < (a.D:ℝ) := by exact_mod_cast a.pos
  have e : ∀ p ∈ P, (a.D:ℝ)*z p = a.z p := fun p _ => mul_div_cancel₀ _ dp.ne'
  refine ⟨z,?_,⟨a.D,a.z,a.pos,e⟩,?_⟩
  · intro p hp
    have hi := a.zp p (mem_toList.mpr hp)
    exact ⟨div_nonneg (by positivity) dp.le,(div_le_one dp).mpr (by exact_mod_cast hi)⟩
  have r := h.lower.rounded h.pos a
  simp only [primesOf,entries,List.map_map,Function.comp_def,fee,ledgerEntry] at r
  rw [CapShift.cap_interval_sum,← List.sum_toFinset _ T.primeFactors.nodup_toList,toList_toFinset] at r
  have t := (Int.cast_le (R := ℝ)).mpr r
  simp only [hinge,Int.cast_add,Int.cast_mul,Int.cast_natCast,Int.cast_sum,Int.cast_sub,
    Int.cast_max,Int.cast_zero,cast_price T.primeFactors z a.D a.z e] at t
  apply le_of_mul_le_mul_left _ dp
  have eq : (a.D:ℝ) * fees P z = ∑ p ∈ P, ((a.D:ℝ) - a.z p) := by
    rw [fees,mul_sum]
    exact sum_congr rfl fun p hp => by rw [mul_sub,mul_one,e p hp]
  rw [mul_add,mul_add,eq]
  unfold bill
  simp only [mul_sum _ _ (a.D:ℝ),mul_max_of_nonneg _ _ dp.le,mul_sub,mul_one,mul_zero]
  unfold P at *
  linarith

end
end Erdos708.IntegralBound.Root

/-! ## Root Charge -/

namespace Erdos708.IntegralBound.Root
open Finset
open scoped Classical
noncomputable section

def layer (t : ℝ) := min 1 (max (t-1) 0)

def pure (p M : ℕ) (w : ℝ) :=
  ∑ j ∈ (Icc 1 M).filter (fun j => p^j ≤ M), layer (w*j)

def remainder (P : Finset ℕ) (z : ℕ → ℝ) (M : ℕ) :=
  ∑ p ∈ P, max (pure p M (z p) - (1-z p)) 0

theorem consecutive (p M j : ℕ) (w : ℝ) (pr : p.Prime)
    (hi : w ≤ 1) (fit : p^j ≤ M) (h : 33/20 < w*j) :
    3/10 ≤ pure p M w - (1-w) := by
  have j2 : 2 ≤ j := by
    by_contra! l
    rcases (show j = 0 ∨ j = 1 by omega) with rfl|rfl <;> norm_num at h; linarith
  have jm := (Nat.lt_two_pow_self (n := j)).le.trans
    ((Nat.pow_le_pow_left pr.two_le j).trans fit)
  let S := (Icc 1 M).filter (fun i => p^i ≤ M)
  have sub : ({j-1,j} : Finset ℕ) ⊆ S := by
    simp only [insert_subset_iff,singleton_subset_iff,S,mem_filter,mem_Icc]
    exact ⟨⟨⟨by omega,by omega⟩,(Nat.pow_le_pow_right pr.pos (by omega : j-1 ≤ j)).trans fit⟩,
      ⟨⟨by omega,jm⟩,fit⟩⟩
  have a : (∑ i ∈ ({j-1,j} : Finset ℕ), layer (w*i)) ≤ pure p M w :=
    sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ =>
      le_min (by norm_num) (le_max_right _ _))
  rw [sum_pair (by omega : j-1 ≠ j), Nat.cast_sub (by omega : 1 ≤ j), Nat.cast_one] at a
  have wp : 0 ≤ w := by
    by_contra! l
    linarith [mul_nonpos_of_nonpos_of_nonneg l.le (Nat.cast_nonneg (α := ℝ) j)]
  have b : 13/20 ≤ layer (w*j) := le_min (by norm_num)
    (le_trans (by linarith) (le_max_left _ _))
  have c : 13/20 - w ≤ layer (w*(j-1:ℝ)) := le_min (by linarith)
    (le_trans (by linarith) (le_max_left _ _))
  linarith

theorem charge_count (P : Finset ℕ) (z : ℕ → ℝ) (M : ℕ)
    (pr : ∀ p ∈ P, Nat.Prime p) (hi : ∀ p ∈ P, z p ≤ 1) :
    3/10 * ((powers P z M).card : ℝ) ≤ remainder P z M := by
  calc
    _ = ∑ _p ∈ powers P z M, (3/10 : ℝ) := by simp [mul_comm]
    _ ≤ ∑ p ∈ powers P z M, max (pure p M (z p) - (1-z p)) 0 := by
      apply sum_le_sum
      intro p hp
      obtain ⟨m,j,f,h⟩ := mem_filter.mp hp
      exact (consecutive p M j _ (pr p m) (hi p m) f h).trans (le_max_left _ _)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => le_max_right _ _)

theorem lights_subset (P : Finset ℕ) (z : ℕ → ℝ) (M : ℕ) :
    lights P z M ⊆ powers P z M := by
  intro p hp
  obtain ⟨m,h⟩ := mem_filter.mp hp
  obtain ⟨i,f⟩ := mem_filter.mp m
  exact mem_filter.mpr ⟨i,2,by rwa [sq],by push_cast; linarith⟩
end
end Erdos708.IntegralBound.Root

/-! ## Root Private -/

namespace Erdos708.IntegralBound.Root
open Finset Erdos708.ForcedMultiples

/-- A private prime in an allocated factor of any failing divisor is small. -/
theorem Record.private_bound {C n M s : ℕ} {A : Finset ℕ}
    (r : Record C n A M s) (hc : 1 ≤ C)
    (a q d T : ℕ) (ha : a ∈ A) (pr : q.Prime) (da : q*d ∣ a)
    (rest : T ∣ ∏ x ∈ A.erase a, x) (priv : ¬ q ∣ T)
    (fails : ∀ X ⊆ Ioc s (s+M), X.card < g n → ¬ q*d*T ∣ ∏ x ∈ X, x) :
    q ≤ 2*n := by
  by_contra! large
  have hn : 1 < n := lt_of_le_of_lt (by simpa using Nat.pow_le_pow_left hc 2) r.big
  let U := A.erase a
  have sub : U ⊆ A := erase_subset _ _
  have size : U.card + 1 = n := (card_erase_add_one ha).trans r.size
  have ne : U.Nonempty := card_pos.mp (by omega)
  let m := U.max' ne
  have top : m ∈ U := U.max'_mem ne
  have small := (r.bound m (sub top)).2
  have src : ∀ x ∈ U, 2 ≤ x ∧ x ≤ m := fun x h =>
    ⟨(r.bound x (sub h)).1, U.le_max' x h⟩
  obtain ⟨B,bi,bs,bd⟩ := tau_attained U m s src
  have wide : B ⊆ Ioc s (s+M) := bi.trans (Ioc_subset_Ioc_right (Nat.add_le_add_left small _))
  have l : tau U m s ≤ g (n-1) := (g_isGreatest _ (by omega : 0 < n-1)).2
    ⟨U,m,s,by omega,top,src,rfl⟩
  have b : B.card + 1 < g n := by have := r.step hc hn; omega
  have t := rest.trans bd
  obtain ⟨lo,hi⟩ := r.bound a ha
  have fit := (Nat.le_of_dvd (by omega : 0 < a) da).trans hi
  have pos : 0 < q*d := Nat.pos_of_dvd_of_pos da (by omega)
  have forced (x) (h : x ∈ Ioc s (s+M)) (v : q*d ∣ x) : x ∈ B := by
    by_contra miss
    apply fails (insert x B) (insert_subset h wide) (by rwa [card_insert_of_notMem miss])
    rw [prod_insert miss]
    exact Nat.mul_dvd_mul v t
  have ex : ∃ x ∈ Ioc s (s+M), q*d ∣ x := by
    by_contra! no
    have := forced_divisor_count s M _ pos ∅ (fun x hx dx => (no x hx dx).elim)
    simp only [card_empty] at this
    exact (Nat.div_pos fit pos).not_ge this
  obtain ⟨x,hx,dx⟩ := ex
  have dv : q ∣ ∏ y ∈ B, y := (dvd_mul_right q d).trans
    (dx.trans (dvd_prod_of_mem (fun y => y) (forced x hx dx)))
  have both := (pr.coprime_iff_not_dvd.mpr priv).mul_dvd_of_dvd_of_dvd dv t
  have dp : 0 < d := Nat.pos_of_mul_pos_left pos
  have cnt := forced_divisor_count s M d dp B (by
    intro y hy dy
    by_contra miss
    apply fails (insert y B) (insert_subset hy wide) (by rwa [card_insert_of_notMem miss])
    rw [prod_insert miss,show q*d*T = d*(q*T) by ring]
    exact Nat.mul_dvd_mul dy both)
  have := (Nat.le_div_iff_mul_le dp).mpr fit
  have := g_lt_two_mul_unconditional n r.pos
  omega
end Erdos708.IntegralBound.Root

/-! ## Root Fibers -/

namespace Erdos708.IntegralBound.Root
open Finset
noncomputable section

def cofactors (M : ℕ) := (Ioc 0 M).filter fun d => d*d ≤ M
def fiber (P : Finset ℕ) (M d : ℕ) :=
  (P.filter fun q => M < q*q ∧ q*d ≤ M).image fun q => q*d

private theorem restrict_cap (P : Finset ℕ) (z : ℕ → ℝ) (M d : ℕ)
    (h : ∀ q ∈ P, q ∣ d → q*q ≤ M) :
    hotCapped (small P M) z d = hotCapped P z d := by
  apply sum_subset (filter_subset _ _)
  intro q m out
  have nd : ¬ q ∣ d := fun e => out (mem_filter.mpr ⟨m,h q m e⟩)
  simp [Nat.factorization_eq_zero_of_not_dvd nd]

theorem fiber_bound (P : Finset ℕ) (z : ℕ → ℝ) (M : ℕ)
    (pr : ∀ p ∈ P, p.Prime) (nn : ∀ p ∈ P, 0 ≤ z p) :
    excess P z M - excess (small P M) z M ≤
      ∑ d ∈ cofactors M, ((fiber P M d).card : ℝ) * layer (hotCapped P z d) := by
  let f (d a : ℕ) := if a ∈ fiber P M d then layer (hotCapped P z d) else 0
  have pos (d a) : 0 ≤ f d a := by
    unfold f layer
    split
    · exact le_min zero_le_one (le_max_right _ _)
    · exact le_rfl
  unfold excess
  rw [← sum_sub_distrib]
  apply le_trans (b := ∑ a ∈ Ioc 0 M, ∑ d ∈ cofactors M, f d a)
  · apply sum_le_sum
    intro a ha
    obtain ⟨ap,am⟩ := mem_Ioc.mp ha
    by_cases all : ∀ q ∈ P, q ∣ a → q*q ≤ M
    · rw [restrict_cap P z M a all,sub_self]
      exact sum_nonneg fun d _ => pos d a
    push Not at all
    obtain ⟨q,m,dv,large⟩ := all
    obtain ⟨d,rfl⟩ := dv
    have dp := Nat.pos_of_mul_pos_left ap
    have dq : d ≤ q := by
      by_contra! l
      exact large.not_ge ((Nat.mul_le_mul_left q l.le).trans am)
    have dm := (Nat.mul_le_mul_right d dq).trans am
    have mem : d ∈ cofactors M := mem_filter.mpr
      ⟨mem_Ioc.mpr ⟨dp,(Nat.le_mul_of_pos_left d (pr q m).pos).trans am⟩,dm⟩
    have hit : q*d ∈ fiber P M d := mem_image.mpr ⟨q,mem_filter.mpr ⟨m,large,am⟩,rfl⟩
    apply le_trans _ (single_le_sum (f := fun i => f i (q*d)) (fun i _ => pos i _) mem)
    simp only [f,if_pos hit]
    have eq := restrict_cap P z M d (fun p _ hp =>
      Nat.mul_self_le_mul_self (Nat.le_of_dvd dp hp) |>.trans dm)
    have lo := hotCapped_mono (small P M) z (fun p h => nn p (mem_filter.mp h).1)
      d (q*d) dp ap (dvd_mul_left _ _)
    rw [eq] at lo
    have hi : hotCapped P z (q*d) ≤ hotCapped P z d + 1 := by
      unfold hotCapped
      rw [← sum_erase_add _ _ m, ← sum_erase_add P (fun p => min 1 (z p * (d.factorization p:ℝ))) m]
      rw [add_assoc]
      apply add_le_add
      · apply sum_le_sum
        intro p hp
        simp [Nat.factorization_mul (pr q m).ne_zero dp.ne', (pr q m).factorization,
          Ne.symm (mem_erase.mp hp).1]
      · exact (min_le_left _ _).trans (le_add_of_nonneg_left
          (le_min zero_le_one (mul_nonneg (nn q m) (by positivity))))
    unfold layer
    apply le_min
    · apply sub_le_iff_le_add.mpr
      apply max_le <;> linarith [le_max_left (hotCapped (small P M) z (q*d)-2) 0,
        le_max_right (hotCapped (small P M) z (q*d)-2) 0]
    · apply sub_le_iff_le_add.mpr
      apply max_le <;> linarith [le_max_right (hotCapped (small P M) z (q*d)-2) 0,
        le_max_left (hotCapped P z d-1) 0,le_max_right (hotCapped P z d-1) 0]
  · rw [sum_comm]
    apply sum_le_sum
    intro d _
    unfold f
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card
      (fun _ h => (mem_filter.mp h).2))) (le_min zero_le_one (le_max_right _ _))


/-- The sieve only has to supply lists for cofactors of positive weight. -/
structure Lists (P : Finset ℕ) (z : ℕ → ℝ) (M s L : ℕ) (B : ℕ → Finset ℕ) : Prop where
  sites : ∀ d ∈ cofactors M, ∀ x ∈ B d, x ∈ Ioc s (s+M) ∧ d ∣ x
  many : ∀ d ∈ cofactors M, 1 < hotCapped P z d → (fiber P M d).card ≤ L * (B d).card
  overlap : ∀ x ∈ Ioc s (s+M), ((cofactors M).filter fun d => x ∈ B d).card ≤ L

theorem sieve_bound (P : Finset ℕ) (z : ℕ → ℝ) (M s L : ℕ) (B : ℕ → Finset ℕ)
    (pr : ∀ p ∈ P, p.Prime) (nn : ∀ p ∈ P, 0 ≤ z p) (ls : Lists P z M s L B) :
    excess P z M - excess (small P M) z M ≤ (L:ℝ)^2 * cost P z M s := by
  let w (a : ℕ) := layer (hotCapped P z a)
  have wp (a) : 0 ≤ w a := le_min zero_le_one (le_max_right _ _)
  let I := Ioc s (s+M)
  let D := cofactors M
  apply (fiber_bound P z M pr nn).trans
  apply le_trans (b := (L:ℝ) * ∑ d ∈ D, ∑ x ∈ I, if x ∈ B d then w x else 0)
  · rw [mul_sum]
    apply sum_le_sum
    intro d hd
    rw [← sum_filter,show I.filter (fun x => x ∈ B d) = B d from by
      ext x
      exact mem_filter.trans ⟨And.right,fun h => ⟨(ls.sites d hd x h).1,h⟩⟩]
    by_cases high : 1 < hotCapped P z d
    · have cnt : ((fiber P M d).card:ℝ) ≤ (L:ℝ) * (B d).card := by
        exact_mod_cast ls.many d hd high
      apply (mul_le_mul_of_nonneg_right cnt (wp d)).trans
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      rw [← nsmul_eq_mul,← sum_const]
      apply sum_le_sum
      intro x hx
      obtain ⟨i,v⟩ := ls.sites d hd x hx
      have h := hotCapped_mono P z nn d x (mem_Ioc.mp (mem_filter.mp hd).1).1
        ((Nat.zero_le s).trans_lt (mem_Ioc.mp i).1) v
      exact min_le_min le_rfl (max_le_max (sub_le_sub h le_rfl) le_rfl)
    · have e : layer (hotCapped P z d) = 0 := by
        rw [layer,max_eq_right (sub_nonpos.mpr (le_of_not_gt high)),min_eq_right zero_le_one]
      rw [e,mul_zero]
      exact mul_nonneg (Nat.cast_nonneg _) (sum_nonneg fun x _ => wp x)
  · rw [sum_comm,sq,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    unfold cost
    rw [mul_sum]
    apply sum_le_sum
    intro x hx
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (ls.overlap x hx)) (wp x)

end
end Erdos708.IntegralBound.Root

/-! ## Root Estimates -/

namespace Erdos708.IntegralBound.Root
open Finset Filter
noncomputable section

/-- Sufficient price estimates at a fixed numerical tolerance. -/
structure Estimates (n : ℕ) (A P : Finset ℕ) (z : ℕ → ℝ) (M s k : ℕ) : Prop where
  prime : ∀ p ∈ P, Nat.Prime p
  unit : ∀ p ∈ P, 0 ≤ z p ∧ z p ≤ 1
  localize : ∀ p ∈ P, ∀ j : ℕ, p^j ≤ M → 33/20 < z p * j → M / p^j ≤ k
  few : 2 * (low A P z).card ≤ n
  width : 100 * k ≤ n.sqrt
  budget : 400 * remainder P z M ≤ (n.sqrt : ℝ)
  support : ∀ p ∈ P, p ≤ M
  scaled : Scaled P z
  comparisonGap : 200 * gap P z M s ≤ (n.sqrt : ℝ)
  sieve : ∃ L B, Lists P z M s L B ∧ 400 * (L:ℝ)^2 * gap P z M s ≤ (n.sqrt : ℝ)

theorem incompatible {n M s k : ℕ} {A P : Finset ℕ} {z : ℕ → ℝ}
    (hm : 2401 ≤ M) (hn : 0 < n) (size : A.card = n) (sub : A ⊆ Ioc 0 M)
    (e : Estimates n A P z M s k) : False := by
  have hi := fun p h => (e.unit p h).2
  have cappedBound := comparison P z M s hm e.prime e.support hi e.scaled
  have gainBound := gain_le P z M s hm e.prime e.support hi e.scaled
  obtain ⟨L,B,ls,lb⟩ := e.sieve
  have sieve := sieve_bound P z M s L B e.prime (fun p h => (e.unit p h).1) ls
  have cs := mul_le_mul_of_nonneg_left cappedBound (sq_nonneg (L:ℝ))
  have cnt := row_count A P z M s k sub e.prime e.unit e.localize
  rw [size] at cnt
  let t : ℝ := (n.sqrt : ℝ) / 100
  have nn : 0 ≤ t := by unfold t; positivity
  have small (m : ℕ) (h : 100*m ≤ n.sqrt) : (m:ℝ) ≤ t := by
    have a : 100*(m:ℝ) ≤ (n.sqrt:ℝ) := by exact_mod_cast h
    unfold t
    linarith
  have bases : 100 * (powers P z M).card ≤ n.sqrt := by
    have h := charge_count P z M e.prime (fun p hp => (e.unit p hp).2)
    have q : 100 * ((powers P z M).card:ℝ) ≤ (n.sqrt:ℝ) := by
      linarith [e.budget,Nat.cast_nonneg (α := ℝ) (powers P z M).card]
    exact_mod_cast q
  have bright := (Nat.mul_le_mul_left 100 (card_le_card (lights_subset P z M))).trans bases
  have a := mul_le_mul (small _ bases) (small _ e.width) (by positivity) nn
  have c : 0 ≤ cost P z M s :=
    sum_nonneg fun _ _ => le_min (by norm_num) (le_max_right _ _)
  have b := pow_le_pow_left₀ (mul_nonneg (by norm_num : (0:ℝ) ≤ 10) c)
    (show 10 * cost P z M s ≤ 10*t by unfold t; linarith [e.comparisonGap]) 2
  have g := large_return P z M s e.prime (fun p h => (e.unit p h).1)
  have gp : 0 ≤ gain P z M s := le_trans (by positivity) g
  have d := pow_le_pow_left₀ (by positivity)
    (show ((lights P z M).card:ℝ) + 10/9 * gain P z M s ≤ 3*t by
      have h := small _ bright
      unfold t at *
      linarith [e.comparisonGap,lb]) 2
  have f : 2 * ((low A P z).card:ℝ) ≤ n := by exact_mod_cast e.few
  have sq : (n.sqrt:ℝ)^2 ≤ n := by rw [sq]; exact_mod_cast Nat.sqrt_le n
  have sc : 10000*t^2 ≤ n := by unfold t; linarith
  have np : (0:ℝ) < n := by exact_mod_cast hn
  linarith

/-- Open analytic input. Only first failures in the narrow range are needed. -/
def PriceEstimates : Prop :=
  ∀ᶠ C : ℕ in atTop, ∀ n A M s, Record C n A M s → M < (2*n)^5 →
    ∃ P z k, Estimates n A P z M s k

theorem squareRootLaw_of_estimates (h : PriceEstimates) : SquareRootLaw := by
  by_contra bad
  obtain ⟨C,hC,h5⟩ := (Filter.Eventually.and h (eventually_ge_atTop 49)).exists
  obtain ⟨n,A,M,s,r⟩ := records bad C
  obtain ⟨P,z,k,e⟩ := hC n A M s r (r.narrow (by omega))
  have sub : A ⊆ Ioc 0 M := fun a ha => mem_Ioc.mpr
    ⟨lt_of_lt_of_le (by decide : 0 < 2) (r.bound a ha).1,(r.bound a ha).2⟩
  have b := card_le_card sub
  rw [r.size,Nat.card_Ioc] at b
  have t := (Nat.pow_le_pow_left h5 2).trans r.big.le
  exact incompatible (by omega) r.pos r.size sub e

end
end Erdos708.IntegralBound.Root
