import Prices17
import Multiplicity17
import WideTwo708
import Cut17

/-!
# Reduction of the explicit constant to the local charging estimates

The prime-indexed upper envelope is taken on the full initial interval
[0,M/p]. The value at zero vanishes. Every positive level attained in
that envelope has at least p representatives on the shifted interval.
-/

namespace Erdos708.IntegralBound.Explicit
open Finset Root Erdos708.Endgame17 Erdos708.Records17 Finite17
open scoped Classical
noncomputable section

def flag (T M : ℕ) : Bool :=
  decide (∃ p ∈ T.primeFactors, T.factorization p = 1 ∧ p ≤ M.sqrt)

def peak (P : Finset ℕ) (z : ℕ → ℝ) (M p : ℕ) : ℝ :=
  (range (M/p + 1)).sup' ⟨0,mem_range.mpr (Nat.succ_pos _)⟩ (score P z)

theorem score_le_peak (P : Finset ℕ) (z : ℕ → ℝ) {M p d : ℕ} (h : d ≤ M/p) :
    score P z d ≤ peak P z M p :=
  le_sup' (score P z) (mem_range.mpr (by omega))

def ChargeEstimate : Prop :=
  ∀ {n M s T : ℕ} {A : Finset ℕ} {b : ℕ → ℕ} {z : ℕ → ℝ} {D : ℤ} {u : ℕ → ℕ},
  Obstruction n A M s → Data n A M s T b z D u → 2304 ≤ M →
  (∀ p ∈ T.primeFactors, (24/25:ℝ) * Real.sqrt M < (p:ℝ)*T.factorization p) →
  (flag T M = true → 95^2 < M) →
  (∑ a ∈ Records17.residual T.primeFactors M, Root.loss T.primeFactors z a) +
    Records17.shortfall (nonSingleton A T b) T.primeFactors z b +
    fullJ T.primeFactors M z + Root.fees T.primeFactors z ≤
    (Root.stock T.primeFactors z M + Root.shortfall A T.primeFactors z b) +
    (allowance (deficit n) (flag T M) - (deficit n:ℝ) - 1/2) +
    ∑ p ∈ T.primeFactors, peak T.primeFactors z M p

def PartnerEstimate : Prop :=
  ∀ {n M s T : ℕ} {A : Finset ℕ} {b : ℕ → ℕ} {z : ℕ → ℝ} {D : ℤ} {u : ℕ → ℕ},
  Obstruction n A M s → Data n A M s T b z D u → 2304 ≤ M →
  (∀ d, 0 < d → d < M.sqrt + 1 →
    hotCapped T.primeFactors z d ≤ 1 + cut (deficit n) (flag T M)) →
  (7/8 - 2 * cut (deficit n) (flag T M)) * ((partners M T.primeFactors z).card : ℝ) ≤
    2 * Root.gap T.primeFactors z M s


theorem peak_attained (P : Finset ℕ) (z : ℕ → ℝ) (M p : ℕ) :
    ∃ d ≤ M/p, peak P z M p = score P z d := by
  obtain ⟨d,hd,e⟩ := exists_mem_eq_sup' (s := range (M/p + 1))
    ⟨0,mem_range.mpr (Nat.succ_pos _)⟩ (score P z)
  exact ⟨d,Nat.le_of_lt_succ (mem_range.mp hd),e⟩

theorem score_range (P : Finset ℕ) (z : ℕ → ℝ) (d : ℕ) :
    0 ≤ score P z d ∧ score P z d ≤ 1 :=
  ⟨le_min zero_le_one (le_max_right _ _),min_le_left _ _⟩

theorem peak_range (P : Finset ℕ) (z : ℕ → ℝ) (M p : ℕ) :
    0 ≤ peak P z M p ∧ peak P z M p ≤ 1 := by
  obtain ⟨d,_,e⟩ := peak_attained P z M p
  rw [e]
  exact score_range P z d

theorem peak_threshold {P : Finset ℕ} {z : ℕ → ℝ} (M s : ℕ)
    (nn : ∀ p ∈ P, 0 ≤ z p) (p : ℕ) (_hp : p ∈ P)
    (t : ℝ) (ht : 0 < t) (hw : t ≤ peak P z M p) : p ≤ N P z s M t := by
  obtain ⟨d,hd,e⟩ := peak_attained P z M p
  rw [e] at hw
  have h : 0 < d := by
    by_contra! h
    have dz := Nat.eq_zero_of_le_zero h
    rw [dz,show score P z 0 = 0 by norm_num [score,layer,hotCapped]] at hw
    exact (not_le_of_gt ht) hw
  exact multiples_threshold s nn h
    ((Nat.mul_le_mul_left p hd).trans (Nat.mul_div_le M p)) hw

private theorem row_lower {n M s T : ℕ} {A : Finset ℕ} {b : ℕ → ℕ}
    {z : ℕ → ℝ} {D : ℤ} {u : ℕ → ℕ}
    (r : Obstruction n A M s) (a : Data n A M s T b z D u)
    (hm : 2304 ≤ M) (hwide : deficit n = 1 → 2400 < M) :
    n - Nat.primeCounting (2*n) +
      (if deficit n ≤ 5 then (row (deficit n) (flag T M)).excluded else 0) ≤
        (nonSingleton A T b).card := by
  have cub := r.toRecord.cubic17
  have base := a.nonSingleton14 r.toRecord cub hm
  by_cases h5 : deficit n ≤ 5
  · rw [if_pos h5,Row.excluded,row_delta (deficit_pos n r.pos) h5]
    by_cases h1 : deficit n = 1
    · rw [if_pos h1,h1]
      cases hf : flag T M with
      | false => exact a.nonSingleton15 r.toRecord cub (hwide h1)
      | true =>
        exact a.nonSingleton23 r.toRecord h1 (cub h1) (of_decide_eq_true hf)
    · rw [if_neg h1]
      exact base
  · rw [if_neg h5]
    omega


/-- Reduction of the 1/17 theorem. No hypotheses concern the final
inequality, the distribution of the score levels, or the decomposition
of rows into records. -/
theorem uniform_of_charges
    (narrow : ∀ {n M s : ℕ} {A : Finset ℕ},
      Obstruction n A M s → deficit n = 1 → 2400 < M)
    (hcharges : ChargeEstimate) (hpartners : PartnerEstimate) : Uniform := by
  by_contra fail
  obtain ⟨n,A,M,s,r⟩ := first fail
  obtain ⟨T,b,z,D,u,a⟩ := data_all r
  let P := T.primeFactors
  let A' := nonSingleton A T b
  let ε := flag T M
  have hd : 1 ≤ deficit n := deficit_pos n r.pos
  have hn : 289*deficit n*deficit n < n := by nlinarith only [r.fails]
  have hwide := narrow r
  have hm : 2304 ≤ M := by
    by_cases h : deficit n = 1
    · exact le_trans (by decide : 2304 ≤ 2401) (hwide h)
    have h2 : 2 ≤ deficit n := by omega
    have hl : 2*n ≤ M + deficit n := Nat.sub_le_iff_le_add.mp r.lower
    nlinarith only [hn,hl,h2,Nat.mul_le_mul_right (deficit n) h2]
  have hmult := a.multiplicity17 r.toRecord r.toRecord.cubic17
  have hrad (h : flag T M = true) : 95^2 < M := by
    unfold flag at h
    obtain ⟨p,hp,ep,sp⟩ := of_decide_eq_true h
    exact a.demand.large_radius_all r.toRecord p hp ep sp
  have hcharges' := hcharges r a hm hmult hrad
  obtain ⟨h₁,h₂⟩ := initial_budget r a
  have pr (p : ℕ) (hp : p ∈ P) := Nat.prime_of_mem_primeFactors hp
  have nn (p : ℕ) (hp : p ∈ P) := (a.prices.unit p hp).1
  let R := (∑ i ∈ Records17.residual P M, Root.loss P z i) +
      Records17.shortfall A' P z b + fullJ P M z
  have hr : 0 ≤ R :=
    add_nonneg (add_nonneg (sum_nonneg fun i _ => Root.loss_nonneg P z i)
      (shortfall_nonneg A' P z b)) (fullJ_nonneg P M z)
  have he : Root.gap P z M s + R ≤ allowance (deficit n) ε - 1/2 +
      ∑ p ∈ P, peak P z M p := by
    dsimp only [R,P,A',ε]
    linarith only [h₂,hcharges']
  obtain ⟨T',jx,jy,jz,hx,hy,hz',ht,_,_,hc,_,hF,thr⟩ :=
    Layers.rounding (I := Ioc s (s+M)) (g := score P z) (w := peak P z M)
      (fun i _ => score_range P z i) (fun p _ => peak_range P z M p)
      pr (peak_threshold M s nn) h₁ hr he
  have hcap := small_cap (s := s) hd ε hn r.lower hwide nn
    (fun t c hu hcn h => (thr t c hu hcn h).trans (by linarith only [hr,hc]))
  have hdpos : 0 < 7/8-2*cut (deficit n) ε := by
    linarith only [(cut_range (deficit n) ε).2]
  have hq : ((partners M P z).card : ℝ) ≤ 2*Root.gap P z M s / (7/8-2*cut (deficit n) ε) := by
    apply (le_div_iff₀ hdpos).mpr
    rw [mul_comm]
    exact hpartners r a hm hcap
  have hsub : A' ⊆ A := filter_subset _ _
  have hs : A' ⊆ Ioc 0 M := fun {x} hx => mem_Ioc.mpr
    ⟨(show 0 < 2 by decide).trans_le (r.bound x (hsub hx)).1,(r.bound x (hsub hx)).2⟩
  have mono : ∀ x ∈ A', Root.mass P z (b x) ≤ Root.mass P z x :=
    fun x hx => Root.mass_mono P z nn (mem_Ioc.mp (hs hx)).1 (a.alloc.divides x (hsub hx))
  refine bridge (s := s) ε b hd hn hm pr a.prices.unit hs mono hx hy hz' ?_
    hc hF hq (row_lower r a hm hwide)
  split_ifs <;> linarith only [ht,χ_nonneg jy,χ_nonneg jz]

end
end Erdos708.IntegralBound.Explicit
