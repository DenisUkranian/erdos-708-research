import BasisMass
import PrimeLedger
import SourceFactorRows
import MinimalListPower
import NarrowBaseResidue

/-!
A reduction with concrete valuation rows and actual cofactor maxima.
The LP vertex and the comparison of the sampled sums are still inputs.
No row admissibility, charge allocation, layer counts, matrix of basis
charges or power lower bounds on the valuations are inputs.
-/
namespace Erdos708.IntegralBound

noncomputable abbrev primesOf (T : Nat) := T.primeFactors.toList
abbrev intervalList (M start : Nat) := List.range' (start+1) M
abbrev valuation (p i : Nat) := i.factorization p

def totalPrice (ps : List Nat) (z : Nat → Nat) (i : Nat) : Int :=
  (ps.map (fun p => (i.factorization p : Int) * z p)).sum

def excessPrice (D : Int) (z : Nat → Nat) (rs : List (List Nat)) : Int :=
  (rs.map (fun xs => max ((↑(xs.map z).sum : Int) - 2*D) 0)).sum

/-- A scaled vertex, its dual prices and the tight rows used for rounding. -/
structure LPData (M T : Nat) (I ps : List Nat) where
  D : Int
  pos : 0 < D
  z : Nat → Nat
  zp : ∀ p ∈ ps, (z p : Int) ≤ D
  cleared : ∀ p ∈ ps, T.factorization p ∣ (residual D (ledgerEntry M D ps z p)).toNat
  x : Nat → Int
  box : ∀ i ∈ I, 0 ≤ x i ∧ x i ≤ D
  primal : ∀ p ∈ ps, D * (T.factorization p : Int) ≤
    (I.map (fun i => x i * (valuation p i : Int))).sum
  bs : List Entry
  sub : bs.Sublist (entries M D ps z)
  rank : bs.length = (fractional D I x).length
  tight : ∀ e ∈ bs, (I.map (fun i => x i * (valuation e.p i : Int))).sum =
    D * (T.factorization e.p : Int)
  active : ∀ e ∈ bs, ∃ i ∈ fractional D I x, 0 < valuation e.p i
  slack : ∀ i ∈ fractional D I x, totalPrice ps z i ≤ D
  dual : (I.map x).sum = totalPrice ps z T -
    (I.map (fun i => hinge D (totalPrice ps z i))).sum

/-- Comparison data at the chosen vertex. The scale clears sample averages. -/
structure AnalyticData (M T : Nat) (I ps : List Nat) (rs : List (List Nat))
    extends LPData M T I ps where
  site : Nat → SampledSite
  samples : ∀ i ∈ I, SampleOK D (site i)
  raw : ∀ i ∈ I, (site i).raw = totalPrice ps z i
  full : ∀ i ∈ I, (site i).full = siteCap D ps z i
  extra : Int
  w2 : Int
  w3 : Int
  two : ∀ e ∈ entries M D ps z, e.p = 2 → witness D e ≤ w2
  three : ∀ e ∈ entries M D ps z, e.p = 3 → witness D e ≤ w3
  transfer : excessPrice D z rs + ((entries M D ps z).map (first D)).sum + extra ≤
    ((I.map site).map SampledSite.avg).sum + ((I.map site).map SampledSite.loss).sum
  power : PowerData D w2 w3 extra

private theorem sum_prices (T : Nat) (ps : List Nat) (z c : Nat → Nat) (rs : List (List Nat))
    (nd : ps.Nodup) (sub : rs.flatten ⊆ ps)
    (count : ∀ p, rs.flatten.count p = T.factorization p) :
    ((rs.map (pricedRow z c)).map Row.price).sum = totalPrice ps z T := by
  have hp := price_count_sum ps z rs.flatten nd sub
  simp only [count] at hp
  unfold totalPrice
  rw [hp]
  clear count nd sub hp
  induction rs with
  | nil => simp
  | cons r rs ih =>
    simp only [List.map_cons, List.sum_cons, List.flatten_cons, List.map_append,
      List.sum_append, Int.natCast_add, ih]
    rfl

private theorem price_surplus {M T start : Nat} {ps : List Nat} {rs : List (List Nat)}
    (a : AnalyticData M T (intervalList M start) ps rs)
    (nd : ps.Nodup) (pr : ∀ p ∈ ps, Nat.Prime p) :
    ((entries M a.D ps a.z).map (first a.D)).sum +
      ((entries M a.D ps a.z).map (witness a.D)).sum <
      ((intervalList M start).map (fun i => hinge a.D (totalPrice ps a.z i))).sum -
        excessPrice a.D a.z rs := by
  have hw := actual_witnesses start a.w2 a.w3 nd pr a.two a.three
  have weights : (((intervalList M start).map a.site).map (weight a.D)) =
      (intervalList M start).map (siteWeight a.D ps a.z) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro i hi
    simp only [Function.comp_apply, weight, siteWeight, a.full i hi]
  have raw : (((intervalList M start).map a.site).map (targetHinge a.D)) =
      (intervalList M start).map (fun i => hinge a.D (totalPrice ps a.z i)) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro i hi
    simp only [Function.comp_apply, targetHinge, a.raw i hi]
  rw [← raw]
  refine strict_surplus _ _ _ _ _ _ _ a.pos (actual_good a.zp) ?_ a.transfer ?_ a.power
  · intro s hs
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hs
    exact a.samples i hi
  · rw [weights]
    exact hw

theorem LPData.cardinality_of_surplus {M T start : Nat} {ps : List Nat} {rs : List (List Nat)}
    (a : LPData M T (intervalList M start) ps)
    (big : 2401 ≤ M) (nd : ps.Nodup) (pr : ∀ p ∈ ps, Nat.Prime p)
    (sub : rs.flatten ⊆ ps) (size : ∀ r ∈ rs, product r ≤ M)
    (count : ∀ p, rs.flatten.count p = T.factorization p)
    (expo : ∀ p ∈ ps, M^19 < (T.factorization p)^40 * p^38)
    (pay : ((entries M a.D ps a.z).map (first a.D)).sum +
      ((entries M a.D ps a.z).map (witness a.D)).sum <
      ((intervalList M start).map (fun i => hinge a.D (totalPrice ps a.z i))).sum -
        excessPrice a.D a.z rs) :
    (support (intervalList M start) a.x).length < 2 * rs.length := by
  let es := entries M a.D ps a.z
  let c := fun p => (residual a.D (ledgerEntry M a.D ps a.z p)).toNat / T.factorization p
  let rows := rs.map (pricedRow a.z c)
  have hg : ∀ e ∈ es, good a.D e := actual_good a.zp
  have ledger : LedgerBounds M a.D es a.z c (fun p => T.factorization p) := by
    refine actual_ledger c _ nd pr a.zp ?_
    intro p hp
    dsimp only [c]
    rw [Nat.mul_div_cancel' (a.cleared p hp), Int.toNat_of_nonneg]
    exact le_max_right _ _
  have lab : es.map Entry.p = ps := entry_labels _ _ _ _
  have per : ∀ e ∈ es, e.p ∈ ps := fun e he => lab ▸ List.mem_map_of_mem he
  have hnd : (es.map Entry.p).Nodup := lab.symm ▸ nd
  have admiss : ∀ r ∈ rows, admissible a.D r := by
    intro r hr
    obtain ⟨xs,hxs,rfl⟩ := List.mem_map.mp hr
    apply priced_admissible big a.pos ledger hg _ _ xs _ (size xs hxs)
    · intro e he
      have hp := pr e.p (per e he)
      exact ⟨hp.two_le, hp.eq_two_or_odd⟩
    · exact fun e he => expo e.p (per e he)
    · rw [lab]
      exact fun _ h => sub (List.mem_flatten.mpr ⟨xs,hxs,h⟩)
  have mass := basis_mass a.D _ a.x es a.bs valuation (fun p => T.factorization p)
    a.pos a.box hg a.sub a.tight a.active (by
      intro i hi
      simpa only [es, entries, ledgerEntry, List.map_map, Function.comp_def,
        totalPrice, valuation] using a.slack i hi)
  have cost := rounded_cost a.D _ a.x es a.bs hg a.box a.sub a.rank mass
  have split := fee_split a.D es hg
  have rem := collect_residuals a.D es rs a.z c (fun p => T.factorization p)
    hnd ledger.share (fun e _ => (count e.p).symm.le)
  have row := sum_rows a.D rows admiss
  have dual := a.dual
  have ident := price_identity a.D rows
  have len : rows.length = rs.length := by simp [rows]
  have prices : (rows.map Row.price).sum = totalPrice ps a.z T :=
    sum_prices T ps _ _ _ nd sub count
  have dom : (rows.map (fun r => max (r.price - 2*a.D) 0)).sum = excessPrice a.D a.z rs := by
    simp only [rows, List.map_map, Function.comp_def, pricedRow, excessPrice]
  rw [dom] at row
  rw [len, prices] at ident
  simp only [rows, es] at cost pay split rem row ident
  apply Int.ofNat_lt.mp
  apply Int.lt_of_mul_lt_mul_left _ (Int.le_of_lt a.pos)
  rw [Int.natCast_mul, show ((2 : Nat) : Int) = 2 from rfl]
  omega

theorem priced_cardinality {M T start : Nat} {ps : List Nat} {rs : List (List Nat)}
    (a : AnalyticData M T (intervalList M start) ps rs)
    (big : 2401 ≤ M) (nd : ps.Nodup) (pr : ∀ p ∈ ps, Nat.Prime p)
    (sub : rs.flatten ⊆ ps) (size : ∀ r ∈ rs, product r ≤ M)
    (count : ∀ p, rs.flatten.count p = T.factorization p)
    (expo : ∀ p ∈ ps, M^19 < (T.factorization p)^40 * p^38) :
    (support (intervalList M start) a.x).length < 2 * rs.length :=
  a.toLPData.cardinality_of_surplus big nd pr sub size count expo (price_surplus a nd pr)

/-- The remaining analytic construction. The rows are supplied to
the construction, with exact counts and the same size bound as the source.
No minimal divisor on this range has been ruled out without this input. -/
def NarrowAnalysis : Prop :=
  ∀ (A : List Nat) (M start : Nat), A.Nodup → 11 ≤ A.length →
    (∀ a ∈ A, 2 ≤ a ∧ a ≤ M) → 2*A.length ≤ M →
    2401 ≤ M → M < 2*A.length^3 →
    ∀ T : Nat, T ∣ product A →
      (∀ u : Nat, u < T → u ∣ T → Covered A.length u (intervalList M start)) →
      ¬ Covered A.length T (intervalList M start) →
      ∀ rs : List (List Nat), rs.length = A.length →
        (∀ r ∈ rs, product r ≤ M) → rs.flatten ⊆ primesOf T →
        (∀ p, rs.flatten.count p = T.factorization p) →
        Nonempty (AnalyticData M T (intervalList M start) (primesOf T) rs)

theorem cover_minimal_from_analysis (build : NarrowAnalysis)
    (A : List Nat) (M start T : Nat) (nd : A.Nodup) (hn : 11 ≤ A.length)
    (bound : ∀ a ∈ A, 2 ≤ a ∧ a ≤ M) (sparse : 2*A.length ≤ M)
    (big : 2401 ≤ M) (narrow : M < 2*A.length^3) (hd : T ∣ product A)
    (mini : ∀ u : Nat, u < T → u ∣ T → Covered A.length u (intervalList M start))
    (bad : ¬ Covered A.length T (intervalList M start)) :
    Covered A.length T (intervalList M start) := by
  have pos := Nat.pos_of_dvd_of_pos hd (product_positive A (fun a ha => (bound a ha).1))
  have allp : ∀ p, p ∈ primesOf T ↔ Nat.Prime p ∧ p ∣ T := by
    intro p
    rw [primesOf, Finset.mem_toList, Nat.mem_primeFactors_of_ne_zero pos.ne']
  have pr := fun p hp => ((allp p).mp hp).1
  have distinct : (primesOf T).Nodup := Finset.nodup_toList _
  obtain ⟨rs,len,size,labels,count⟩ := source_factor_rows A M T bound hd
  have sub : rs.flatten ⊆ primesOf T := fun p hp => (allp p).mpr (labels p hp)
  obtain ⟨a⟩ := build A M start nd hn bound sparse big narrow T hd mini bad rs len size sub count
  have expo : ∀ p ∈ primesOf T, M^19 < (T.factorization p)^40 * p^38 := by
    intro p hp
    obtain ⟨pq,pt⟩ := (allp p).mp hp
    exact exponent_scaled_of_minimal_power M p _ (A.length-1) (by omega)
      (list_prime_power A M start T p nd hn bound hd mini bad pq pt)
  have card := priced_cardinality a big distinct pr sub size count expo
  rw [len] at card
  have inc : (support (intervalList M start) a.x).Sublist (intervalList M start) :=
    List.filter_sublist
  refine ⟨_, inc, inc.nodup (List.nodup_range' 1), card, ?_⟩
  exact support_product a.D T _ (primesOf T) a.x valuation (fun p => T.factorization p)
    a.pos a.box (dvd_of_eq (factors_of_support _ distinct T pos allp).symm)
    (fun i _ => factors_of_primes _ distinct pr i) a.primal

/-- No minimal counterexample in the nonwide, large-length range. -/
def NarrowNoFailure : Prop :=
  ∀ (A : List Nat) (M start T : Nat), A.Nodup → 11 ≤ A.length →
    (∀ a ∈ A, 2 ≤ a ∧ a ≤ M) → 2*A.length ≤ M →
    2401 ≤ M → M < 2*A.length^3 → T ∣ product A →
    (∀ u : Nat, u < T → u ∣ T → Covered A.length u (intervalList M start)) →
    ¬ Covered A.length T (intervalList M start) → False

theorem reduction_no_failure (base : NarrowBaseResidue) (close : NarrowNoFailure) :
    IntervalClaim := by
  intro A M start nd pos bound
  by_cases small : M < 2*A.length
  · exact dense_cover A M start nd bound small
  by_cases one : A.length = 1
  · obtain ⟨a,rfl⟩ := List.length_eq_one_iff.mp one
    have b := bound a (by simp)
    exact singleton_cover a M start b.1 b.2
  by_cases hw : 2*A.length^3 ≤ M
  · exact wide_range_proved A M start nd pos bound hw
  by_cases special : M ≤ 2400
  · exact narrowBase_iff_residues.mpr base A M start nd (by omega) bound
      (by omega) special (by omega)
  have large : 11 ≤ A.length := by
    by_contra! h
    have h10 := Nat.pow_le_pow_left (show A.length ≤ 10 by omega) 3
    omega
  suffices h : ∀ T, T ∣ product A → Covered A.length T (intervalList M start) from
    h (product A) (Nat.dvd_refl _)
  intro T
  induction T using Nat.strongRecOn with
  | ind T ih =>
    intro hd
    by_contra bad
    exact close A M start T nd large bound (by omega)
      (by omega) (by omega) hd (fun u hu hdiv => ih u hu (Nat.dvd_trans hdiv hd)) bad

/-- Only the finite residue problem and the analytic construction are assumed. -/
theorem reduction_from_prices (base : NarrowBaseResidue) (build : NarrowAnalysis) :
    IntervalClaim := by
  apply reduction_no_failure base
  intro A M start T nd hn bound sparse big narrow hd mini bad
  exact bad (cover_minimal_from_analysis build A M start T nd hn bound sparse big narrow hd mini bad)

#check reduction_from_prices
#print axioms priced_cardinality
#print axioms cover_minimal_from_analysis
#print axioms reduction_from_prices
end Erdos708.IntegralBound
