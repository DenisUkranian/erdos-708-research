import Final17

/-! # Accounting for the full stock, paid fees, and divisor shares
Each mixed index is assigned by its prime of exponent one. The charges
from all remaining indices are retained. We then distribute the unpaid
costs over the assigned divisors of the inputs.
-/
namespace Erdos708.Endgame17
open Finset Finite17 Records17 IntegralBound
open scoped Classical
noncomputable section

def powerIndices (M p : ℕ) : Finset ℕ :=
  ((Icc 1 M).filter (fun j => p^j ≤ M)).image (fun j => p^j)

def blockIndices (P : Finset ℕ) (M q : ℕ) := powerIndices M q ∪ fiber P M q

def blockCost (P : Finset ℕ) (M : ℕ) (z : ℕ → ℝ) (q : ℕ) :=
  Root.pure q M (z q) + ∑ a ∈ fiber P M q, Root.loss P z a

private theorem factor_block {P : Finset ℕ} {q a t : ℕ} (pr : ∀ p ∈ P, Nat.Prime p)
    (hq : q ∈ P) (h : mixedIndex P q a) :
    (a.factorization t = 1 ↔ t = q) ∧
    (∃ p ∈ P, p ≠ q ∧ 2 ≤ a.factorization p) := by
  obtain ⟨p,hp,j,hn,hj,rfl⟩ := h
  have pp := pr p hp
  have pq := pr q hq
  rw [Nat.factorization_mul (pow_ne_zero _ pp.ne_zero) pq.ne_zero,pp.factorization_pow,
    pq.factorization]
  constructor
  · by_cases he : t = q
    · subst t
      simp [hn]
    by_cases he' : t = p
    · subst t
      simp [hn,show j ≠ 1 by omega]
    simp [he,he']
  · exact ⟨p,hp,hn,by simp [hn,hj]⟩

private theorem no_mixed_power {P : Finset ℕ} {q a p M : ℕ}
    (pr : ∀ b ∈ P, Nat.Prime b) (hp : p ∈ P) (hq : q ∈ P)
    (pure : a ∈ powerIndices M p) (hm : mixedIndex P q a) : False := by
  obtain ⟨h, t,_,hne,ht⟩ := factor_block (t := q) pr hq hm
  have hq1 := h.mpr rfl
  obtain ⟨j,_,rfl⟩ := mem_image.mp pure
  rw [(pr _ hp).factorization_pow] at ht hq1
  by_cases he : p = q
  · subst p
    simp [hne] at ht
  simp [Ne.symm he] at hq1

theorem disjoint_blocks {P : Finset ℕ} (M : ℕ) (pr : ∀ b ∈ P, Nat.Prime b) :
    (P : Set ℕ).PairwiseDisjoint (blockIndices P M) := by
  intro p hp q hq hne
  apply Finset.disjoint_left.mpr
  intro a ha hb
  rcases mem_union.mp ha with ha|ha <;> rcases mem_union.mp hb with hb|hb
  · obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    obtain ⟨j,_,he⟩ := mem_image.mp hb
    have hd : p ∣ p^i := dvd_pow_self _ (show i ≠ 0 from
      Nat.ne_of_gt (mem_Icc.mp (mem_filter.mp hi).1).1)
    rw [← he] at hd
    exact hne ((Nat.prime_dvd_prime_iff_eq (pr p hp) (pr q hq)).mp ((pr p hp).dvd_of_dvd_pow hd))
  · exact no_mixed_power pr hp hq ha (mem_filter.mp hb).2
  · exact no_mixed_power pr hq hp hb (mem_filter.mp ha).2
  · have h1 := (factor_block (t := p) pr hp (mem_filter.mp ha).2).1.mpr rfl
    exact hne ((factor_block pr hq (mem_filter.mp hb).2).1.mp h1)

theorem blockCost_sum {P : Finset ℕ} (M : ℕ) (z : ℕ → ℝ)
    (pr : ∀ b ∈ P, Nat.Prime b) {q : ℕ} (hq : q ∈ P) :
    blockCost P M z q = ∑ a ∈ blockIndices P M q, Root.loss P z a := by
  have dis : Disjoint (powerIndices M q) (fiber P M q) := disjoint_left.mpr
    (fun _ ha hb => no_mixed_power pr hq hq ha (mem_filter.mp hb).2)
  rw [blockCost,blockIndices,sum_union dis,powerIndices,
    sum_image (Nat.pow_right_injective (pr _ hq).two_le).injOn]
  congr 1
  unfold Root.pure
  apply sum_congr rfl
  intro j _
  have mass : Root.mass P z (q^j) = z q * (j : ℝ) := by
    unfold Root.mass
    rw [sum_eq_single_of_mem q hq]
    · simp [(pr _ hq).factorization_pow]
    intro p _ ne
    simp [(pr _ hq).factorization_pow,ne]
  have hcap : hotCapped P z (q^j) ≤ 1 := by
    unfold hotCapped
    rw [sum_eq_single_of_mem q hq]
    · exact min_le_left _ _
    intro p _ ne
    simp [(pr _ hq).factorization_pow,ne]
  have hzero : Root.layer (hotCapped P z (q^j)) = 0 := by
    unfold Root.layer
    rw [max_eq_right (sub_nonpos.mpr hcap),min_eq_right zero_le_one]
  rw [Root.loss,mass,hzero,sub_zero]

theorem stock_decomposition {P : Finset ℕ} (M : ℕ) (z : ℕ → ℝ)
    (pr : ∀ b ∈ P, Nat.Prime b) :
    (∑ p ∈ P, blockCost P M z p) + (∑ a ∈ residual P M, Root.loss P z a) ≤
      Root.stock P z M := by
  let U := P.biUnion (blockIndices P M)
  have sub : U ⊆ Ioc 0 M := by
    intro a ha
    obtain ⟨q,hq,h⟩ := mem_biUnion.mp ha
    rcases mem_union.mp h with h|h
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp h
      exact mem_Ioc.mpr ⟨pow_pos (pr _ hq).pos _,(mem_filter.mp hi).2⟩
    exact (mem_filter.mp h).1
  have dis : Disjoint U (residual P M) := by
    apply disjoint_left.mpr
    intro a ha hh
    obtain ⟨_,hn,ho⟩ := mem_filter.mp hh
    obtain ⟨q,hq,h⟩ := mem_biUnion.mp ha
    rcases mem_union.mp h with h|h
    · obtain ⟨i,_,rfl⟩ := mem_image.mp h
      exact hn ⟨q,hq,i,rfl⟩
    exact ho ⟨q,hq,(mem_filter.mp h).2⟩
  have hU : (∑ p ∈ P, blockCost P M z p) = ∑ a ∈ U, Root.loss P z a := by
    rw [show U = _ from rfl,sum_biUnion (disjoint_blocks M pr)]
    exact sum_congr rfl fun _ hp => blockCost_sum M z pr hp
  rw [hU,← sum_union dis]
  exact sum_le_sum_of_subset_of_nonneg (union_subset sub (filter_subset _ _))
    (fun a _ _ => Root.loss_nonneg _ _ a)

/-- Per-prime remainder c_q after paying the block cost and the score peak. -/
def unpaid (P : Finset ℕ) (M : ℕ) (z : ℕ → ℝ) (q : ℕ) :=
  max (1-z q-blockCost P M z q-Explicit.peak P z M q) 0

/-- σ(x), expressed as a weighted valuation so multiplicativity accounts
for each prime's unpaid portion exactly once. -/
def share (T M : ℕ) (z : ℕ → ℝ) (x : ℕ) :=
  Root.mass T.primeFactors
    (fun p => unpaid T.primeFactors M z p / T.factorization p) x

def missing (P : Finset ℕ) (z : ℕ → ℝ) (x : ℕ) :=
  max (2 - Root.mass P z x) 0

theorem share_sum {A : Finset ℕ} {b : ℕ → ℕ} {T : ℕ}
    (M : ℕ) (z : ℕ → ℝ) (alloc : Root.Allocation A T b) (pos : ∀ i ∈ A, 0 < b i) :
    ∑ i ∈ A, share T M z (b i) = ∑ q ∈ T.primeFactors, unpaid T.primeFactors M z q := by
  unfold share
  rw [← Root.mass_product _ _ _ _ pos,alloc.total]
  apply sum_congr rfl
  intro p hp
  have h : T.factorization p ≠ 0 := by
    rw [← Finsupp.mem_support_iff, Nat.support_factorization]
    exact hp
  exact div_mul_cancel₀ _ (by exact_mod_cast h)

theorem fee_split {P : Finset ℕ} (M : ℕ) (z : ℕ → ℝ)
    (pr : ∀ p ∈ P, Nat.Prime p) :
    (∑ a ∈ residual P M, Root.loss P z a) + fullJ P M z + Root.fees P z ≤
      Root.stock P z M + (∑ p ∈ P, Explicit.peak P z M p) + ∑ p ∈ P, unpaid P M z p := by
  have hp (p : ℕ) : 0 ≤ Explicit.peak P z M p :=
    le_trans (le_min zero_le_one (le_max_right _ _))
      (Explicit.score_le_peak P z (d:=0) (Nat.zero_le _))
  have hloc (p : ℕ) :
      max (blockCost P M z p - (1 - z p)) 0 + (1 - z p) ≤
      blockCost P M z p + Explicit.peak P z M p + unpaid P M z p := by
    unfold unpaid
    have := hp p
    rcases le_total (1 - z p) (blockCost P M z p) with h|h
    · rw [max_eq_left (sub_nonneg.mpr h)]
      linarith [le_max_right (1-z p-blockCost P M z p-Explicit.peak P z M p) (0:ℝ)]
    · rw [max_eq_right (sub_nonpos.mpr h)]
      linarith [le_max_left (1-z p-blockCost P M z p-Explicit.peak P z M p) (0:ℝ)]
  have hc := sum_le_sum (s:=P) (fun p _ => hloc p)
  simp only [sum_add_distrib] at hc
  change fullJ P M z + Root.fees P z ≤ _ at hc
  linarith only [hc,stock_decomposition M z pr]

theorem local_to_charge {A B : Finset ℕ} {b : ℕ → ℕ} {T M : ℕ} {z : ℕ → ℝ} {e : ℝ}
    (hB : B ⊆ A) (alloc : Root.Allocation A T b) (pos : ∀ i ∈ A, 0 < b i)
    (ordinary : ∀ i ∈ B, share T M z (b i) ≤ 9/10 * missing T.primeFactors z (b i))
    (exceptions : ∑ i ∈ A \ B, (share T M z (b i) - missing T.primeFactors z (b i)) ≤ e) :
    (∑ a ∈ residual T.primeFactors M, Root.loss T.primeFactors z a) +
      Records17.shortfall B T.primeFactors z b + fullJ T.primeFactors M z +
      Root.fees T.primeFactors z ≤
      (Root.stock T.primeFactors z M + Root.shortfall A T.primeFactors z b) + e +
      ∑ p ∈ T.primeFactors, Explicit.peak T.primeFactors z M p := by
  have hp := fee_split (P:=T.primeFactors) M z (fun _ hp => Nat.prime_of_mem_primeFactors hp)
  rw [← share_sum M z alloc pos] at hp
  have ho := sum_le_sum ordinary
  rw [← mul_sum] at ho
  have hsp := sum_sdiff (f:=fun i => share T M z (b i)) hB
  have hmiss := sum_sdiff (f:=fun i => missing T.primeFactors z (b i)) hB
  rw [sum_sub_distrib] at exceptions
  change _ + (∑ i ∈ B, missing T.primeFactors z (b i))/10 + _ + _ ≤
    (_ + ∑ i ∈ A, missing T.primeFactors z (b i)) + _ + _
  linarith only [hp,ho,hsp,hmiss,exceptions]

end
end Erdos708.Endgame17

namespace Erdos708.IntegralBound.Explicit
open Finset Root Erdos708.Endgame17
open scoped Classical

/-- The two local estimates are separated from the bookkeeping.
The first is pointwise on inputs with no singleton prime. The second
only involves inputs whose assigned divisor contains at least one singleton.
-/
def ShareEstimate : Prop :=
  ∀ {n M s T : ℕ} {A : Finset ℕ} {b : ℕ → ℕ} {z : ℕ → ℝ} {D : ℤ} {u : ℕ → ℕ},
  Obstruction n A M s → Data n A M s T b z D u → 2304 ≤ M →
  (∀ p ∈ T.primeFactors, (24/25:ℝ) * Real.sqrt M < (p:ℝ)*T.factorization p) →
  (flag T M = true → 95^2 < M) →
  (∀ i ∈ nonSingleton A T b,
    share T M z (b i) ≤ 9/10 * missing T.primeFactors z (b i)) ∧
  (∑ i ∈ A \ nonSingleton A T b,
      (share T M z (b i) - missing T.primeFactors z (b i))) ≤
      (if flag T M then 3/25 * (deficit n : ℝ) else 0)

theorem charge_of_shares (h : ShareEstimate) : ChargeEstimate := by
  intro n M s T A b z D u r a hm hmult hlarge
  obtain ⟨ord,exc⟩ := h r a hm hmult hlarge
  have pos : ∀ i ∈ A, 0 < b i := fun i hi =>
    Nat.pos_of_dvd_of_pos (a.alloc.divides i hi)
      ((show 0 < 2 by decide).trans_le (r.bound i hi).1)
  apply local_to_charge (filter_subset _ _) a.alloc pos ord
  apply le_trans exc
  have hd : 1 ≤ deficit n := by
    have := g_lt_two_mul_unconditional n (by have := r.size_lb; omega)
    unfold deficit
    omega
  unfold Erdos708.Endgame17.allowance
  by_cases h5 : deficit n ≤ 5
  · rw [if_pos h5, Finite17.budget_eq hd h5]
    split_ifs with hf he
    · simp [hf] at he
    · linarith
    · next hcase => rw [hcase.1]; norm_num
    · linarith [Nat.cast_nonneg (α:=ℝ) (deficit n)]
  · rw [if_neg h5]
    split <;> linarith [Nat.cast_nonneg (α:=ℝ) (deficit n)]

end Erdos708.IntegralBound.Explicit
