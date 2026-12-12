import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Order.Interval.Finset.Nat
import StrictResult
import PrimeBands

/-!
# The least uniform budget, lower bound and limit
-/

/-! ## Cover Budget -/

namespace Erdos708.CoverBudget

open Finset

/-- Each positive interval of the required length has a product cover of
at most the stated size. -/
def PositiveSuffices (n k : ℕ) : Prop :=
  ∀ A : Finset ℕ, A.card = n → (∀ a ∈ A, 2 ≤ a) → ∀ s : ℕ, 1 ≤ s →
    ∃ B : Finset ℕ, B ⊆ Ico s (s + A.sup id) ∧ B.card ≤ k ∧
      (∏ a ∈ A, a) ∣ ∏ b ∈ B, b

#print axioms PositiveSuffices

end Erdos708.CoverBudget

/-! ## Exact Budget -/

/-! Agreement of the extremal definition and the uniform positive interval budget. -/
namespace Erdos708.IntegralBound
open Finset Erdos708.CoverBudget

private theorem shifted_interval (s M : ℕ) :
    Ioc s (s+M) = Ico (s+1) (s+1+M) := by
  ext x
  simp only [mem_Ioc, mem_Ico]
  omega

theorem g_exact_budget {n k : ℕ} (hn : 0 < n) :
    g n ≤ k ↔ PositiveSuffices n k := by
  constructor
  · intro hk A hc lo s hs
    let M := A.sup id
    have ne : A.Nonempty := card_pos.mp (by omega)
    have hmax : M ∈ A := by
      obtain ⟨a,ha,eq⟩ := Finset.exists_mem_eq_sup A ne id
      exact (show M = a from eq).symm ▸ ha
    have hb : ∀ a ∈ A, 2 ≤ a ∧ a ≤ M := fun a ha =>
      ⟨lo a ha, Finset.le_sup (f := id) ha⟩
    have hu : tau A M (s-1) ≤ g n :=
      (g_isGreatest n hn).2 ⟨A,M,s-1,hc,hmax,hb,rfl⟩
    obtain ⟨B,sub,card,prod⟩ := tau_attained A M (s-1) hb
    rw [shifted_interval, Nat.sub_add_cancel hs] at sub
    exact ⟨B,sub,card.trans_le (hu.trans hk),prod⟩
  · intro hk
    obtain ⟨A,M,s,hc,hM,hb,eq⟩ := (g_isGreatest n hn).1
    obtain ⟨B,sub,card,dvd⟩ := hk A hc (fun a ha => (hb a ha).1) (s+1) (by omega)
    have maxeq : A.sup id = M :=
      le_antisymm (Finset.sup_le (fun a ha => (hb a ha).2)) (Finset.le_sup (f := id) hM)
    rw [maxeq, ← shifted_interval] at sub
    rw [← eq]
    exact (Nat.sInf_le (s := coverSizes A M s) (m := B.card) ⟨B,sub,rfl,dvd⟩).trans card

theorem g_eq_min_budget (n : ℕ) (hn : 0 < n) :
    g n = sInf {k : ℕ | PositiveSuffices n k} := by
  have h : PositiveSuffices n (g n) := (g_exact_budget hn).mp le_rfl
  exact le_antisymm ((g_exact_budget hn).mpr (Nat.sInf_mem
    (s := {k : ℕ | PositiveSuffices n k}) ⟨_,h⟩)) (Nat.sInf_le h)

#print axioms g_exact_budget
end Erdos708.IntegralBound

/-! ## Band Count -/

/-!
Two prime bands. We include the squares from the first band and every
cross-product. The selected rows force at least 2n+1−(2l+r) sites.
-/
namespace Erdos708.IntegralBound
open Finset

private theorem chosen_band_witness (n l r M0 : ℕ) (hn : 0 < n) (hl : 0 < l)
    (hk : 2*n ≤ l*(l+1)+2*l*r) :
    ∃ (A : Finset ℕ) (M s : ℕ), A.card = n ∧ M ∈ A ∧
      (∀ a ∈ A, 2 ≤ a ∧ a ≤ M) ∧ M0 ≤ M ∧
      (∀ a ∈ A, ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ a = p*q) ∧
      2*n+1 ≤ tau A M s + (2*l+r) := by
  classical
  obtain ⟨T,R,hT,hR,disT,prT,narrowT,sepT,distanceT⟩ :=
    prime_bands (l+M0) r (by omega)
  have size : l ≤ (T \ range M0).card := by
    have h := card_le_card_sdiff_add_card (s := T) (t := range M0)
    rw [card_range,hT] at h
    omega
  obtain ⟨L,hsub,hL⟩ := exists_subset_card_eq size
  have ltT : L ⊆ T := hsub.trans sdiff_subset
  have dis : Disjoint L R := disT.mono_left ltT
  let P := L ∪ R
  have subT : P ⊆ T ∪ R := Finset.union_subset_union ltT Subset.rfl
  have pr (p : ℕ) (hp : p ∈ P) := prT p (subT hp)
  have narrow (p : ℕ) (hp : p ∈ P) (q : ℕ) (hq : q ∈ P) := narrowT p (subT hp) q (subT hq)
  have sep (p : ℕ) (hp : p ∈ L) := sepT p (ltT hp)
  have distance (p : ℕ) (hp : p ∈ L) := distanceT p (ltT hp)
  let F := P.sym2 \ R.sym2
  have sub : R.sym2 ⊆ P.sym2 := by
    intro x hx
    obtain ⟨⟨p,q⟩,rfl⟩ := Sym2.mk_surjective x
    obtain ⟨hp,hq⟩ := mk_mem_sym2_iff.mp hx
    exact mk_mem_sym2_iff.mpr ⟨mem_union_right _ hp,mem_union_right _ hq⟩
  have enough : n ≤ (F.image Sym2.mul).card := by
    have hP : P.card = l+r := by rw [show P = L ∪ R from rfl, card_union_of_disjoint dis,hL,hR]
    rw [card_image_of_injOn ((pair_product_injective P pr).mono (show
      (↑F : Set (Sym2 ℕ)) ⊆ ↑P.sym2 from fun _ h => (mem_sdiff.mp h).1))]
    unfold F
    rw [card_sdiff_of_subset sub, card_sym2, card_sym2, hP, hR,
      Nat.choose_two_right,Nat.choose_two_right, Nat.add_sub_cancel,Nat.add_sub_cancel]
    have eq : (l+r+1)*(l+r) = (r+1)*r + (l*(l+1)+2*l*r) := by ring
    omega
  obtain ⟨A,hA,hAc⟩ := exists_subset_card_eq enough
  have row (a : ℕ) (ha : a ∈ A) : ∃ p ∈ L, ∃ q ∈ P, a = p*q := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp (hA ha)
    obtain ⟨⟨p,q⟩,rfl⟩ := Sym2.mk_surjective x
    have ⟨hp,hq⟩ := mk_mem_sym2_iff.mp (mem_sdiff.mp hx).1
    rcases mem_union.mp hp with pl | pr'
    · exact ⟨p,pl,q,hq,rfl⟩
    rcases mem_union.mp hq with ql | qr
    · exact ⟨q,ql,p,hp,Nat.mul_comm p q⟩
    exact False.elim ((mem_sdiff.mp hx).2 (mk_mem_sym2_iff.mpr ⟨pr',qr⟩))
  have source (a : ℕ) (ha : a ∈ A) : ∃ p ∈ P, ∃ q ∈ P, a = p*q := by
    obtain ⟨p,pl,q,hq,eq⟩ := row a ha
    exact ⟨p,mem_union_left _ pl,q,hq,eq⟩
  have ⟨m,hm,he⟩ := Finset.exists_mem_eq_sup A (card_pos.mp (by omega)) id
  obtain ⟨p,pl,q,hq,em⟩ := row m hm
  have top : A.sup id = p*q := he.trans em
  have pp : p ∈ P := mem_union_left _ pl
  have diameter (u : ℕ) (hu : u ∈ P) (v : ℕ) (hv : v ∈ P) :
      A.sup id < 2*(u*v) := by
    have pos := Nat.mul_pos (pr u hu).pos (pr v hv).pos
    rw [top]
    nlinarith [Nat.mul_le_mul (narrow p pp u hu) (narrow q hq v hv)]
  have sq (w : ℕ) (hw : w ∈ R) : A.sup id + w < w^2 := by
    rw [top]
    rcases mem_union.mp hq with ql | qr
    · exact lt_of_le_of_lt (Nat.add_le_add_right (Nat.mul_le_mul_left p
        (sep q ql w hw).le) w) (distance p pl w hw w hw)
    · exact distance p pl w hw q qr
  obtain ⟨s,hs,lo,lower⟩ := lower_from_two_bands L R A n hn hAc dis pr source diameter sq
  have hmax : A.sup id ∈ A := (show A.sup id = m from he).symm ▸ hm
  have bound : ∀ a ∈ A, 2 ≤ a ∧ a ≤ A.sup id :=
    fun a ha => ⟨lo a ha,Finset.le_sup (f := id) ha⟩
  have large : M0 ≤ A.sup id := by
    have hp : M0 ≤ p := le_of_not_gt (fun h => (mem_sdiff.mp (hsub pl)).2 (mem_range.mpr h))
    rw [top]
    exact hp.trans (Nat.le_mul_of_pos_right _ (pr q hq).pos)
  refine ⟨A,A.sup id,s-1,hAc,hmax,bound,large,?_,?_⟩
  · intro a ha
    obtain ⟨u,hu,v,hv,eq⟩ := source a ha
    exact ⟨u,v,pr u hu,pr v hv,eq⟩
  · obtain ⟨B,hB,hc,hd⟩ := tau_attained A (A.sup id) (s-1) bound
    have shifted : B ⊆ Ico s (s+A.sup id) := by
      intro b hb
      have h := mem_Ioc.mp (hB hb)
      rw [mem_Ico]
      omega
    have h := lower B shifted hd
    rw [hL,hR,hc] at h
    omega

theorem bands_lower (n l r : ℕ) (hn : 0 < n) (hl : 0 < l)
    (hk : 2*n ≤ l*(l+1)+2*l*r) :
    2*n+1 ≤ g n + (2*l+r) := by
  obtain ⟨A,M,s,hA,hm,bound,_,_,cost⟩ := chosen_band_witness n l r 0 hn hl hk
  have h : tau A M s ≤ g n := (g_isGreatest n hn).2 ⟨A,M,s,hA,hm,bound,rfl⟩
  exact cost.trans (Nat.add_le_add_right h _)

/-- For a center of cost t, the best split has l = ceil(t/3) and
r = t - 2l. The row capacity is exactly floor(t(t+1)/6). -/
theorem large_band_witness (n t M0 : ℕ) (hn : 0 < n) (cap : 6*n ≤ t*(t+1)) :
    ∃ (A : Finset ℕ) (M s : ℕ), A.card = n ∧ M ∈ A ∧
      (∀ a ∈ A, 2 ≤ a ∧ a ≤ M) ∧ M0 ≤ M ∧
      (∀ a ∈ A, ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ a = p*q) ∧
      2*n+1 ≤ tau A M s + t := by
  have ht : 2 ≤ t := by
    by_contra! h
    interval_cases t <;> simp at cap <;> omega
  let l := (t+2)/3
  let r := t-2*l
  have hl : 0 < l := by unfold l; omega
  have eq : t = 2*l+r := by unfold r l; omega
  have fit : 2*n ≤ l*(l+1)+2*l*r := by
    have cases : t = 3*l ∨ t+1 = 3*l ∨ t+2 = 3*l := by unfold l; omega
    rcases cases with h|h|h
    · nlinarith [congrArg (fun x : ℕ => x*l) eq, congrArg (fun x : ℕ => x*t) h,
        congrArg (fun x : ℕ => x*l) h]
    · nlinarith [congrArg (fun x : ℕ => x*l) eq, congrArg (fun x : ℕ => x*t) h,
        congrArg (fun x : ℕ => x*l) h]
    · by_contra! bad
      have jump : 2*n ≥ l*(l+1)+2*l*r+1 := by omega
      nlinarith [congrArg (fun x : ℕ => x*l) eq, congrArg (fun x : ℕ => x*t) h,
        congrArg (fun x : ℕ => x*l) h]
  obtain ⟨A,M,s,hA,hm,bound,large,source,cost⟩ := chosen_band_witness n l r M0 hn hl fit
  rw [← eq] at cost
  exact ⟨A,M,s,hA,hm,bound,large,source,cost⟩

theorem band_cost (n t : ℕ) (hn : 0 < n) (cap : 6*n ≤ t*(t+1)) :
    2*n+1 ≤ g n + t := by
  obtain ⟨A,M,s,hA,hm,bound,_,_,cost⟩ := large_band_witness n t 0 hn cap
  have h : tau A M s ≤ g n := (g_isGreatest n hn).2 ⟨A,M,s,hA,hm,bound,rfl⟩
  exact cost.trans (Nat.add_le_add_right h _)

#print axioms large_band_witness

noncomputable def deficit (n : ℕ) := 2*n - g n

theorem deficit_product (n : ℕ) (hn : 0 < n) :
    deficit n * (deficit n + 1) < 6*n := by
  by_contra! bad
  have := band_cost n (deficit n) hn bad
  unfold deficit at this
  have := g_lt_two_mul_unconditional n hn
  omega

theorem deficit_pos (n : ℕ) (hn : 0 < n) : 0 < deficit n :=
  Nat.sub_pos_of_lt (g_lt_two_mul_unconditional n hn)

#print axioms deficit_product
end Erdos708.IntegralBound

/-! ## Square Root Limit -/

/-! Quantitative lower bound and the equivalent quadratic formulation
of the square-root asymptotic. All asymptotic statements use the same g
as StrictResult, with no external asymptotic theorem in the imports. -/
namespace Erdos708.IntegralBound
open Filter Asymptotics Real

theorem cast_deficit (n : ℕ) (hn : 0 < n) :
    (deficit n : ℝ) = 2*(n:ℝ) - (g n:ℝ) := by
  unfold deficit
  rw [Nat.cast_sub (g_lt_two_mul_unconditional n hn).le]
  push_cast
  rfl

theorem deficit_sqrt (n : ℕ) (hn : 0 < n) :
    (deficit n:ℝ) + 1/2 < √(6*(n:ℝ)) := by
  have sq : deficit n * (deficit n + 1) + 1 ≤ 6*n := deficit_product n hn
  have q : (deficit n:ℝ)*((deficit n:ℝ)+1) + 1 ≤ 6*(n:ℝ) := by exact_mod_cast sq
  apply (Real.lt_sqrt (by positivity)).mpr
  nlinarith

theorem g_sqrt_lower (n : ℕ) (hn : 0 < n) :
    2*(n:ℝ) - √(6*(n:ℝ)) + 1/2 < (g n:ℝ) := by
  linarith [cast_deficit n hn, deficit_sqrt n hn]

theorem error_bound (n : ℕ) (hn : 0 < n) :
    ‖2*(n:ℝ) - (g n:ℝ)‖ < √6 * √(n:ℝ) := by
  rw [← cast_deficit n hn, Real.norm_of_nonneg (by positivity), ← sqrt_mul (by norm_num)]
  linarith [deficit_sqrt n hn]

theorem error_bigO :
    (fun n : ℕ => 2*(n:ℝ) - (g n:ℝ)) =O[atTop] (fun n => √(n:ℝ)) := by
  apply IsBigO.of_bound √6
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [Real.norm_of_nonneg (sqrt_nonneg _)]
  exact (error_bound n hn).le

theorem ratio_error {ε : ℝ} (he : 0 < ε) (n : ℕ) (hn : 6 ≤ ε^2 * (n:ℝ)) :
    0 < 2 - (g n:ℝ) / n ∧ 2 - (g n:ℝ) / n < ε := by
  have np : 0 < (n:ℝ) := by
    by_contra! ha
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg ε) ha]
  have nn : 0 < n := by exact_mod_cast np
  have sq : √(6*(n:ℝ)) ≤ ε*n := by
    apply (Real.sqrt_le_iff).mpr
    exact ⟨by positivity,by nlinarith [mul_le_mul_of_nonneg_right hn np.le]⟩
  have lt : (g n:ℝ) < 2*(n:ℝ) := by exact_mod_cast g_lt_two_mul_unconditional n nn
  constructor
  · exact sub_pos.mpr ((div_lt_iff₀ np).mpr lt)
  · apply sub_lt_comm.mp
    exact (lt_div_iff₀ np).mpr (by nlinarith [g_sqrt_lower n nn])

theorem tendsto_ratio : Tendsto (fun n : ℕ => (g n:ℝ) / n) atTop (nhds 2) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  obtain ⟨k,hk⟩ := exists_nat_gt (6 / ε^2)
  filter_upwards [eventually_ge_atTop k] with n hn
  have hl : 6 ≤ ε^2 * (n:ℝ) := by
    rw [mul_comm]
    exact (div_le_iff₀ (by positivity : 0 < ε^2)).mp (hk.le.trans (by exact_mod_cast hn))
  have ⟨a,b⟩ := ratio_error he n hl
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- The upper estimate for the deficit is proved here. RoughFinal proves the converse. -/
def SquareRootLaw : Prop :=
  (fun n : ℕ => 2*(n:ℝ) - (g n:ℝ)) =Θ[atTop] (fun n => √(n:ℝ))

/-- The exact integer content of the missing estimate. Small n can be
included by increasing K, because the deficit is always positive. -/
theorem squareRootLaw_iff :
    SquareRootLaw ↔ ∃ K : ℕ, ∀ n : ℕ, 0 < n → n ≤ K * (deficit n)^2 := by
  constructor
  · intro h
    obtain ⟨c,hc,ev⟩ := isBigO_iff'.mp h.2
    obtain ⟨N,hN⟩ := eventually_atTop.mp ev
    obtain ⟨k,hk⟩ := exists_nat_gt (c^2)
    refine ⟨max N k, fun n hn => ?_⟩
    by_cases big : N ≤ n
    · have a := hN n big
      rw [Real.norm_of_nonneg (sqrt_nonneg _), ← cast_deficit n hn,
        Real.norm_of_nonneg (by positivity)] at a
      have hi : (n:ℝ) ≤ (k:ℝ)*(deficit n:ℝ)^2 := calc
        _ = (√(n:ℝ))^2 := (Real.sq_sqrt (by positivity)).symm
        _ ≤ (c*(deficit n:ℝ))^2 := by gcongr
        _ ≤ _ := by rw [mul_pow]; gcongr
      exact (show n ≤ k*(deficit n)^2 by exact_mod_cast hi).trans
        (Nat.mul_le_mul_right _ (le_max_right _ _))
    · exact le_trans ((le_of_not_ge big).trans (le_max_left _ _))
        (Nat.le_mul_of_pos_right _ (pow_pos (deficit_pos _ hn) _))
  · rintro ⟨K,hK⟩
    refine ⟨error_bigO,IsBigO.of_bound √(K:ℝ) ?_⟩
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [Real.norm_of_nonneg (sqrt_nonneg _), ← cast_deficit n hn,
      Real.norm_of_nonneg (by positivity)]
    have h : (n:ℝ) ≤ (K:ℝ)*(deficit n:ℝ)^2 := by exact_mod_cast hK n hn
    exact (Real.sqrt_le_iff).mpr ⟨by positivity,by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      exact h⟩

def requestedSaving (n : ℕ) := max 2 (n.sqrt / 20000000)

theorem requestedSaving_eq (n : ℕ) :
    requestedSaving n = max 2 ⌊√(n:ℝ) / 20000000⌋₊ := by
  have eq : ⌊√(n:ℝ)⌋₊ = n.sqrt := by
    have le (k : ℕ) : k ≤ ⌊√(n:ℝ)⌋₊ ↔ k ≤ n.sqrt := by
      rw [Nat.le_floor_iff (by positivity), Nat.le_sqrt,
        Real.le_sqrt (by positivity) (by positivity), pow_two]
      norm_cast
    exact le_antisymm ((le _).mp le_rfl) ((le _).mpr le_rfl)
  rw [Nat.floor_div_ofNat,eq]
  rfl

def RequestedBound : Prop := ∀ᶠ n : ℕ in atTop, g n + requestedSaving n ≤ 2*n

theorem squareRootLaw_of_requested (h : RequestedBound) : SquareRootLaw := by
  apply squareRootLaw_iff.mpr
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  refine ⟨max N (40000000^2), fun n hn => ?_⟩
  have dp := deficit_pos n hn
  by_cases big : N ≤ n
  · have h1 := hN n big
    unfold requestedSaving at h1
    have up : n.sqrt + 1 ≤ 40000000 * deficit n := by
      unfold deficit at dp ⊢
      omega
    calc
      n ≤ (n.sqrt+1)^2 := by rw [pow_two]; exact (Nat.lt_succ_sqrt n).le
      _ ≤ (40000000 * deficit n)^2 := Nat.pow_le_pow_left up 2
      _ ≤ _ := by rw [mul_pow]; exact Nat.mul_le_mul_right _ (le_max_right _ _)
  · exact le_trans ((le_of_not_ge big).trans (le_max_left _ _))
      (Nat.le_mul_of_pos_right _ (pow_pos dp _))

#print axioms g_sqrt_lower
#print axioms tendsto_ratio
#print axioms squareRootLaw_iff
#print axioms squareRootLaw_of_requested
end Erdos708.IntegralBound
