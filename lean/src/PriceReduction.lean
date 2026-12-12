import RowBound
import MinimalDivisor

/-!
# From an uncovered product to a price obstruction
-/

/-! ## Valuation Factors -/

namespace Erdos708.IntegralBound

private theorem valuation_product (xs : List Nat) : product xs = xs.prod := by
  induction xs with
  | nil => simp [product]
  | cons x xs ih => simp [product, ih]

private theorem valuation_factors (ps : List Nat) (nd : ps.Nodup) (i : Nat) :
    factors ps (fun p => i.factorization p) = ∏ p ∈ ps.toFinset, p ^ i.factorization p := by
  rw [factors, valuation_product, List.prod_toFinset _ nd]

/-- Restricting the prime factorization of a number to any list of distinct
primes produces a divisor of the number. -/
theorem factors_of_primes (ps : List Nat) (nd : ps.Nodup)
    (pr : ∀ p ∈ ps, Nat.Prime p) (i : Nat) :
    factors ps (fun p => i.factorization p) ∣ i := by
  by_cases hi : i = 0
  · rw [hi]
    exact dvd_zero _
  rw [valuation_factors ps nd]
  let s := ps.toFinset.filter (fun p => p ∣ i)
  have hs : s ⊆ i.primeFactors := by
    intro p hp
    obtain ⟨hp, hd⟩ := Finset.mem_filter.mp hp
    exact Nat.mem_primeFactors.mpr ⟨pr p (List.mem_toFinset.mp hp), hd, hi⟩
  have eq : (∏ p ∈ s, p ^ i.factorization p) =
      ∏ p ∈ ps.toFinset, p ^ i.factorization p := by
    apply Finset.prod_subset (Finset.filter_subset _ _)
    intro p hp hn
    have hnd : ¬ p ∣ i := fun hd => hn (Finset.mem_filter.mpr ⟨hp, hd⟩)
    rw [Nat.factorization_eq_zero_of_not_dvd hnd, pow_zero]
  rw [← eq]
  exact (Finset.prod_dvd_prod_of_subset s i.primeFactors
    (fun p => p ^ i.factorization p) hs).trans (dvd_of_eq (Nat.prod_factorization_pow_eq_self hi))

/-- If the list contains precisely the prime divisors, the partial product is exact. -/
theorem factors_of_support (ps : List Nat) (nd : ps.Nodup) (T : Nat) (pos : 0 < T)
    (allp : ∀ p, p ∈ ps ↔ Nat.Prime p ∧ p ∣ T) :
    factors ps (fun p => T.factorization p) = T := by
  have eq : ps.toFinset = T.primeFactors := by
    ext p
    rw [List.mem_toFinset, allp p, Nat.mem_primeFactors_of_ne_zero pos.ne']
  rw [valuation_factors ps nd, eq]
  exact Nat.prod_factorization_pow_eq_self pos.ne'

/-- Counting prime entries computes the valuation of their product. -/
theorem count_valuation (ys : List Nat) (pr : ∀ p ∈ ys, Nat.Prime p) (p : Nat) :
    ys.count p = (product ys).factorization p := by
  have perm := Nat.primeFactorsList_unique (valuation_product ys).symm pr
  exact (perm.count_eq p).trans Nat.primeFactorsList_count_eq

end Erdos708.IntegralBound

/-! ## Witness Multiples -/

namespace Erdos708.IntegralBound

/-- The first q multiples of d strictly after start give distinct sites in
the layer. Their f-values need not be distinct. -/
theorem witness_multiples (M start q d : Nat) (f : Nat → Int) (t : Int)
    (hd : 0 < d) (hm : q*d ≤ M)
    (ht : ∀ i ∈ List.range' (start+1) M, d ∣ i → t ≤ f i) :
    (q : Int) ≤ layerCount ((List.range' (start+1) M).map f) t := by
  let J := (List.range' (start / d + 1) q).map (fun k => k*d)
  have nd : J.Nodup :=
    List.Nodup.map (fun _ _ h => Nat.mul_right_cancel hd h) (List.nodup_range' 1)
  unfold layerCount
  rw [List.filter_map, List.length_map, Nat.cast_le]
  have size : J.length = q := by simp only [J, List.length_map, List.length_range']
  rw [← size]
  apply List.Subperm.length_le
  apply List.subperm_of_subset nd
  intro i hi
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hi
  rw [List.mem_range'_1] at hk
  have site : k*d ∈ List.range' (start+1) M := by
    rw [List.mem_range'_1]
    have lo := Nat.lt_mul_div_succ start hd
    rw [Nat.mul_comm] at lo
    have lo' := Nat.mul_le_mul_right d hk.1
    have hi' := Nat.mul_le_mul_right d (show k ≤ start / d + q by omega)
    rw [Nat.add_mul] at hi'
    have := Nat.div_mul_le_self start d
    omega
  exact List.mem_filter.mpr ⟨site, decide_eq_true (ht _ site (Nat.dvd_mul_left d k))⟩

#print axioms witness_multiples
end Erdos708.IntegralBound

/-! ## Prime Ledger -/

/-! Actual prime ledger. Maximize over all positive cofactor values,
including a zero sentinel if the interval of permissible cofactors is empty.
The bound on the number of witnesses follows from the attaining divisor. -/
namespace Erdos708.IntegralBound

def siteCap (D : Int) (ps : List Nat) (z : Nat → Nat) (i : Nat) : Int :=
  (ps.map (fun p => min D ((i.factorization p : Int) * z p))).sum

def siteWeight (D : Int) (ps : List Nat) (z : Nat → Nat) (i : Nat) : Int :=
  capped D (siteCap D ps z i)

def deltaMax (M : Nat) (D : Int) (ps : List Nat) (z : Nat → Nat) (q : Nat) : Int :=
  (0 :: (List.range' 1 (M/q)).map (siteWeight D ps z)).max (by simp)

def ledgerEntry (M : Nat) (D : Int) (ps : List Nat) (z : Nat → Nat) (q : Nat) : Entry :=
  ⟨q, z q, stockSum M D ps z q, deltaMax M D ps z q⟩

def entries (M : Nat) (D : Int) (ps : List Nat) (z : Nat → Nat) : List Entry :=
  ps.map (ledgerEntry M D ps z)

@[simp] theorem entry_labels (M : Nat) (D : Int) (ps : List Nat) (z : Nat → Nat) :
    (entries M D ps z).map Entry.p = ps := by
  simp [entries, Function.comp_def, ledgerEntry]

variable {M : Nat} {D : Int} {ps : List Nat} {z : Nat → Nat}

theorem actual_good (zp : ∀ p ∈ ps, (z p : Int) ≤ D) :
    ∀ e ∈ entries M D ps z, good D e := by
  intro e he
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp he
  refine ⟨Int.natCast_nonneg _, zp q hq, (stock_parts_le M D ps z q (zp q hq)).1, ?_⟩
  change 0 ≤ deltaMax M D ps z q
  exact List.le_max_of_mem (by simp)

private theorem cap_mono (D : Int) (ps : List Nat) (z : Nat → Nat)
    {d i : Nat} (hd : 0 < d) (hi : 0 < i) (div : d ∣ i) :
    siteWeight D ps z d ≤ siteWeight D ps z i := by
  have h : siteCap D ps z d ≤ siteCap D ps z i := by
    apply sum_le
    intro p _
    have hle := (Nat.factorization_le_iff_dvd hd.ne' hi.ne').mpr div p
    exact min_le_min_left D (Int.mul_le_mul_of_nonneg_right
      (Int.ofNat_le.mpr hle) (Int.natCast_nonneg _))
  unfold siteWeight capped hinge
  omega

theorem actual_witnesses (start : Nat) (w2 w3 : Int)
    (nd : ps.Nodup) (pr : ∀ p ∈ ps, Nat.Prime p)
    (two : ∀ e ∈ entries M D ps z, e.p = 2 → witness D e ≤ w2)
    (three : ∀ e ∈ entries M D ps z, e.p = 3 → witness D e ≤ w3) :
    WitnessOK D (entries M D ps z)
      ((List.range' (start+1) M).map (siteWeight D ps z)) w2 w3 := by
  refine ⟨by simpa, ?_, ?_, two, three⟩
  · intro e he
    have hp := pr e.p (by rw [← entry_labels M D ps z]; exact List.mem_map_of_mem he)
    exact ⟨hp.two_le, hp.eq_two_or_odd⟩
  · intro e he t ht hw
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp he
    have hδ : t ≤ deltaMax M D ps z q := le_trans hw (min_le_left _ _)
    have mem := List.max_mem (l := 0 :: (List.range' 1 (M/q)).map (siteWeight D ps z)) (by simp)
    change deltaMax M D ps z q ∈ _ at mem
    rcases List.mem_cons.mp mem with hz | hd
    · omega
    obtain ⟨d,hdr,eq⟩ := List.mem_map.mp hd
    obtain ⟨j,hj,hjd⟩ := List.mem_range'.mp hdr
    have dpos : 0 < d := by omega
    have fit : q * d ≤ M := by
      rw [Nat.mul_comm]
      exact (Nat.le_div_iff_mul_le (pr q hq).pos).mp (by omega)
    apply witness_multiples M start q d _ t dpos fit
    intro i hi hdi
    obtain ⟨k,_,hik⟩ := List.mem_range'.mp hi
    rw [← eq] at hδ
    exact hδ.trans (cap_mono _ _ _ dpos (by omega) hdi)

theorem actual_ledger (c E : Nat → Nat) (nd : ps.Nodup) (pr : ∀ p ∈ ps, Nat.Prime p)
    (zp : ∀ p ∈ ps, (z p : Int) ≤ D)
    (share : ∀ p ∈ ps, (↑(E p * c p) : Int) = residual D (ledgerEntry M D ps z p)) :
    LedgerBounds M D (entries M D ps z) z c E := by
  have lo : ∀ p ∈ ps, 2 ≤ p := fun p hp => (pr p hp).two_le
  constructor
  · intro e he
    obtain ⟨q,_,rfl⟩ := List.mem_map.mp he
    rfl
  · intro e he
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp he
    exact share q hq
  · intro e he j hj hm
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp he
    exact stock_power M D ps z q j nd lo zp hq hj hm
  · intro e he ys sub hm
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp he
    rw [entry_labels] at sub
    change q * product ys ≤ M at hm
    refine ⟨cappedPrice D ps z ys, stock_cofactor M D ps z q ys nd lo zp hq sub hm, ?_⟩
    have py : ∀ p ∈ ys, Nat.Prime p := fun p hp => pr p (sub hp)
    have hy : 0 < product ys := by
      clear sub hm
      induction ys with
      | nil => decide
      | cons y ys ih =>
        exact Nat.mul_pos (py y (by simp)).pos (ih (fun a ha => py a (by simp [ha])))
    have hd : product ys ≤ M / q := (Nat.le_div_iff_mul_le (pr q hq).pos).mpr
      (by rwa [Nat.mul_comm])
    have hmem : product ys ∈ List.range' 1 (M/q) :=
      List.mem_range'.mpr ⟨product ys - 1, by omega, by omega⟩
    have hv : cappedPrice D ps z ys = siteCap D ps z (product ys) := by
      unfold cappedPrice siteCap
      simp only [count_valuation ys py]
    rw [hv]
    change siteWeight D ps z (product ys) ≤ deltaMax M D ps z q
    exact List.le_max_of_mem (List.mem_cons_of_mem _ (List.mem_map_of_mem hmem))

#print axioms actual_witnesses
#print axioms actual_ledger
end Erdos708.IntegralBound

/-! ## Source Factor Rows -/

namespace Erdos708.IntegralBound

private theorem source_product_eq_prod (A : List Nat) : product A = A.prod := by
  induction A with
  | nil => simp [product]
  | cons a as ih => simp [product, ih]

/-- Split a divisor of the source product across the original entries, keeping one
row per entry. Each assigned divisor is recorded as a list of prime factors. -/
theorem source_factor_rows_aligned (A : List Nat) (M T : Nat)
    (bound : ∀ a ∈ A, 2 ≤ a ∧ a ≤ M) (hd : T ∣ product A) :
    ∃ rs : List (List Nat), rs.length = A.length ∧
      (∀ r ∈ rs, product r ≤ M) ∧
      (∀ p ∈ rs.flatten, Nat.Prime p ∧ p ∣ T) ∧
      (∀ p, rs.flatten.count p = T.factorization p) ∧
      List.Forall₂ (fun r a => product r ∣ a) rs A := by
  induction A generalizing T with
  | nil =>
    have ht : T = 1 := Nat.dvd_one.mp hd
    subst T
    exact ⟨[], by simp⟩
  | cons a as ih =>
    obtain ⟨ha, hm⟩ := bound a (by simp)
    have tail : ∀ b ∈ as, 2 ≤ b ∧ b ≤ M := fun b hb => bound b (by simp [hb])
    rw [product] at hd
    obtain ⟨u, v, hu, hv, rfl⟩ := Nat.dvd_mul.mp hd
    have un : u ≠ 0 := (Nat.pos_of_dvd_of_pos hu (by omega)).ne'
    have vn : v ≠ 0 := by
      apply (Nat.pos_of_dvd_of_pos hv ?_).ne'
      rw [source_product_eq_prod]
      exact List.prod_pos fun b hb => Nat.lt_of_lt_of_le (by decide) (tail b hb).1
    obtain ⟨rs, len, size, primes, counts, aligned⟩ := ih v tail hv
    refine ⟨u.primeFactorsList :: rs, by simp [len], ?_, ?_, ?_, ?_⟩
    · intro r hr
      rcases List.mem_cons.mp hr with rfl | hr
      · rw [source_product_eq_prod, Nat.prod_primeFactorsList un]
        exact (Nat.le_of_dvd (by omega) hu).trans hm
      · exact size r hr
    · intro p hp
      rw [List.flatten_cons, List.mem_append] at hp
      rcases hp with hp | hp
      · obtain ⟨pp, pd⟩ := (Nat.mem_primeFactorsList un).mp hp
        exact ⟨pp, pd.trans (Nat.dvd_mul_right u v)⟩
      · obtain ⟨pp, pd⟩ := primes p hp
        exact ⟨pp, pd.trans (Nat.dvd_mul_left v u)⟩
    · intro p
      rw [List.flatten_cons, List.count_append, Nat.primeFactorsList_count_eq,
        counts p, Nat.factorization_mul un vn, Finsupp.add_apply]
    · refine .cons ?_ aligned
      rwa [source_product_eq_prod, Nat.prod_primeFactorsList un]

theorem source_factor_rows (A : List Nat) (M T : Nat)
    (bound : ∀ a ∈ A, 2 ≤ a ∧ a ≤ M) (hd : T ∣ product A) :
    ∃ rs : List (List Nat), rs.length = A.length ∧
      (∀ r ∈ rs, product r ≤ M) ∧
      (∀ p ∈ rs.flatten, Nat.Prime p ∧ p ∣ T) ∧
      (∀ p, rs.flatten.count p = T.factorization p) := by
  obtain ⟨rs, len, size, primes, counts, _⟩ := source_factor_rows_aligned A M T bound hd
  exact ⟨rs, len, size, primes, counts⟩

end Erdos708.IntegralBound

/-! ## Price Reduction -/

/-!
A reduction with concrete valuation rows and actual cofactor maxima.
LPTable and the interval comparison supply the two inputs.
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

/-! ## Top Hinge -/

namespace Erdos708.IntegralBound

private theorem source_upper (A : List Nat) (M : Nat) (bound : ∀ a ∈ A, a ≤ M) :
    product A ≤ M ^ A.length := by
  induction A with
  | nil => simp [product]
  | cons a as ih =>
    rw [product, List.length_cons, Nat.pow_succ']
    exact Nat.mul_le_mul (bound a List.mem_cons_self)
      (ih (fun b hb => bound b (List.mem_cons_of_mem a hb)))

/-- Distinctness makes the product bound strict already on the first two factors. -/
theorem source_strict (A : List Nat) (M T : Nat) (nd : A.Nodup) (hn : 2 ≤ A.length)
    (bound : ∀ a ∈ A, 2 ≤ a ∧ a ≤ M) (hd : T ∣ product A) : T < M^A.length := by
  apply lt_of_le_of_lt (Nat.le_of_dvd (product_positive A (fun a ha => (bound a ha).1)) hd)
  obtain ⟨a, tail, rfl⟩ := List.exists_cons_of_length_pos (show 0 < A.length by omega)
  obtain ⟨b, as, rfl⟩ := List.exists_cons_of_length_pos
    (show 0 < tail.length by simp only [List.length_cons] at hn; omega)
  have ha := bound a (by simp)
  have hb := bound b (by simp)
  have ne : a ≠ b := fun h => (List.nodup_cons.mp nd).1 (by simp [h])
  have pair : a*b < M*M := by
    by_cases h : a < M
    · exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right h (by omega))
        (Nat.mul_le_mul_left M hb.2)
    · exact lt_of_le_of_lt (Nat.mul_le_mul_right b ha.2)
        (Nat.mul_lt_mul_of_pos_left (by omega) (by omega))
  have rest : ∀ c ∈ as, 2 ≤ c ∧ c ≤ M := fun c hc => bound c (by simp [hc])
  simp only [product, List.length_cons, Nat.pow_succ', ← Nat.mul_assoc]
  exact lt_of_lt_of_le
    (Nat.mul_lt_mul_of_pos_right pair (product_positive as (fun c hc => (rest c hc).1)))
    (Nat.mul_le_mul_left (M*M) (source_upper as M (fun c hc => (rest c hc).2)))

private theorem interval_multiple (M start d : Nat) (hd : 0 < d) (le : d ≤ M) :
    ∃ i ∈ intervalList M start, i ≠ 0 ∧ d ∣ i := by
  have lower := Nat.lt_mul_div_succ start hd
  refine ⟨d * (start / d + 1), List.mem_range'_1.mpr ⟨lower, ?_⟩, by omega,
    Nat.dvd_mul_right _ _⟩
  have upper := Nat.mul_div_le start d
  rw [Nat.mul_add, Nat.mul_one]
  omega

/-- At a single site, the total excess covers the separate prime excesses. -/
theorem site_hinge (D : Int) (pos : 0 < D) (ps : List Nat) (z : Nat → Nat) (i : Nat) :
    (ps.map (fun p => hinge D ((i.factorization p : Int) * z p))).sum ≤
      hinge D (totalPrice ps z i) := by
  unfold totalPrice
  induction ps with
  | nil => simp [hinge]
  | cons p ps ih =>
    have hp : 0 ≤ (i.factorization p : Int) * z p := by positivity
    have ht : 0 ≤ (ps.map (fun p => (i.factorization p : Int) * z p)).sum := by
      apply List.sum_nonneg
      intro x hx
      obtain ⟨q, _, rfl⟩ := List.mem_map.mp hx
      positivity
    simp only [List.map_cons, List.sum_cons]
    unfold hinge at ih ⊢
    omega

/-- Each largest prime power at most M occurs at some site in the translated
interval. Collisions are covered by superadditivity of the hinge. -/
theorem top_hinge (M start : Nat) (D : Int) (ps : List Nat) (z : Nat → Nat) (pos : 0 < D)
    (pr : ∀ p ∈ ps, Nat.Prime p) (pm : ∀ p ∈ ps, p ≤ M) :
    (ps.map (fun p => hinge D ((Nat.log p M : Int) * z p))).sum ≤
      ((intervalList M start).map (fun i => hinge D (totalPrice ps z i))).sum := by
  apply matrix_bound ps (intervalList M start) _ _
    (fun p i => hinge D ((i.factorization p : Int) * z p))
  · intro p hp
    have prime := pr p hp
    have mpos := lt_of_lt_of_le prime.pos (pm p hp)
    obtain ⟨i, hi, ip, hpow⟩ := interval_multiple M start (p ^ Nat.log p M)
      (Nat.pow_pos prime.pos) (Nat.pow_log_le_self p mpos.ne')
    have he := (prime.pow_dvd_iff_le_factorization ip).mp hpow
    have hprice := Int.mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr he) (Int.natCast_nonneg (z p))
    refine le_trans (b := hinge D ((i.factorization p : Int) * z p)) ?_ ?_
    · unfold hinge
      omega
    · apply List.single_le_sum _ _ (List.mem_map_of_mem hi)
      intro x hx
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hx
      exact le_max_right _ _
  · exact fun i _ => site_hinge D pos ps z i

end Erdos708.IntegralBound

/-! ## Cheap Price -/

namespace Erdos708.IntegralBound

/-- The exponent-two case of the price bound uses a spare factor of M to
absorb the loss from the estimate M < 5 p². -/
private theorem price_cube (M p : Nat) (big : 2401 ≤ M) (h : M < 5*p^2) :
    M^3 ≤ p^8 := by
  have h4 := Nat.pow_le_pow_left h.le 4
  rw [Nat.mul_pow, ← Nat.pow_mul] at h4
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 5^4)
  calc
    _ ≤ M * M^3 := Nat.mul_le_mul_right _ (le_trans (by decide : 5^4 ≤ 2401) big)
    _ = M^4 := (Nat.pow_succ' (m := M) (n := 3)).symm
    _ ≤ _ := h4

/-- Power form of the price bound when the assigned exponent is cheap.
The truncated subtraction accounts for the part already paid by the stock. -/
theorem cheap_price (M p E z D : Nat) (big : 2401 ≤ M) (hp : 2 ≤ p) (pm : p ≤ M)
    (hz : z ≤ D) (expo : M^19 < E^40*p^38) (cheap : M^z ≤ p^(2*D)) :
    M^(E*z + (D-z)) ≤ (p^E)^(2*D) * M^((Nat.log p M)*z - D) := by
  let k := Nat.log p M
  have pp : 0 < p := by omega
  have mp : 0 < M := pp.trans_le pm
  by_cases high : k+1 ≤ E
  · obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le high
    have grow : M ≤ p^(k+1) := (Nat.lt_pow_succ_log_self hp M).le
    have budget : (k+1+u)*z + (D-z) ≤ 2*D + z*u + (k*z-D) := by
      rw [Nat.add_mul, Nat.add_mul, Nat.one_mul, Nat.mul_comm u z]
      omega
    calc
      _ ≤ M^(2*D + z*u + (k*z-D)) := Nat.pow_le_pow_right mp budget
      _ = (M^(2*D) * (M^z)^u) * M^(k*z-D) := by
        rw [Nat.pow_add, Nat.pow_add M (2*D), Nat.pow_mul M z]
      _ ≤ ((p^(k+1))^(2*D) * (p^(2*D))^u) * M^(k*z-D) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul
          (Nat.pow_le_pow_left grow _) (Nat.pow_le_pow_left cheap _))
      _ = _ := by
        rw [Nat.pow_add p (k+1), Nat.mul_pow, ← Nat.pow_mul p (2*D),
          Nat.mul_comm (2*D) u, Nat.pow_mul p u]
  have under : p^E ≤ M :=
    (Nat.pow_le_pow_right pp (show E ≤ k by omega)).trans (Nat.pow_log_le_self p mp.ne')
  have growth := exponent_growth p E M hp big expo
  have small : E < 3 := Nat.lt_of_not_ge fun he => under.not_gt (growth.2.2.1 he)
  have en : E ≠ 0 := by
    intro h
    simp [h] at expo
  by_cases one : E = 1
  · subst E
    have low : M ≤ p^2 := by
      apply (Nat.pow_le_pow_iff_left (by decide : 19 ≠ 0)).mp
      rw [← Nat.pow_mul]
      simp only [Nat.one_pow, Nat.one_mul] at expo
      exact expo.le
    rw [Nat.one_mul, Nat.add_sub_of_le hz, Nat.pow_one, Nat.pow_mul p 2]
    exact (Nat.pow_le_pow_left low D).trans
      (Nat.le_mul_of_pos_right _ (Nat.pow_pos mp))
  have two : E = 2 := by omega
  subst E
  have h3 := price_cube M p big (growth.1 rfl)
  have twice := Nat.mul_le_mul_right z (show 2 ≤ k by omega)
  have budget : (2*z+(D-z))*2 ≤ 3*D+(k*z-D)*2 := by omega
  apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
  calc
    _ = M^((2*z+(D-z))*2) := (Nat.pow_mul _ _ _).symm
    _ ≤ M^(3*D+(k*z-D)*2) := Nat.pow_le_pow_right mp budget
    _ = (M^3)^D * (M^(k*z-D))^2 := by rw [Nat.pow_add, Nat.pow_mul, Nat.pow_mul]
    _ ≤ (p^8)^D * (M^(k*z-D))^2 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h3 _)
    _ = _ := by
      rw [Nat.mul_pow, ← Nat.pow_mul p 8, ← Nat.pow_mul (p^2), ← Nat.pow_mul p 2,
        show 8 * D = 2 * (2 * D * 2) by omega]

end Erdos708.IntegralBound

/-! ## Expensive Prime -/

/-! Lemma 4. A cheap price satisfies M^z ≤ p^(2D). Multiplying
the separate inequalities avoids logarithms, rounding and real powers. -/
namespace Erdos708.IntegralBound

private theorem multiply_cheap (M D T : Nat) (z : Nat → Nat) (ps : List Nat)
    (big : 2401 ≤ M)
    (hp : ∀ p ∈ ps, 2 ≤ p) (pm : ∀ p ∈ ps, p ≤ M)
    (zp : ∀ p ∈ ps, z p ≤ D)
    (expo : ∀ p ∈ ps, M^19 < (T.factorization p)^40 * p^38)
    (cheap : ∀ p ∈ ps, M^(z p) ≤ p^(2*D)) :
    M^((ps.map (fun p => T.factorization p * z p + (D-z p))).sum) ≤
      (factors ps (fun p => T.factorization p))^(2*D) *
        M^((ps.map (fun p => Nat.log p M*z p-D)).sum) := by
  induction ps with
  | nil => simp [factors, product]
  | cons p ps ih =>
    have tail := ih (fun q h => hp q (by simp [h])) (fun q h => pm q (by simp [h]))
      (fun q h => zp q (by simp [h])) (fun q h => expo q (by simp [h]))
      (fun q h => cheap q (by simp [h]))
    have one := cheap_price M p (T.factorization p) (z p) D big (hp p (by simp))
      (pm p (by simp)) (zp p (by simp)) (expo p (by simp)) (cheap p (by simp))
    simp only [List.map_cons, List.sum_cons, pow_add]
    rw [show factors (p :: ps) (fun t => T.factorization t) =
      p^(T.factorization p) * factors ps (fun t => T.factorization t) from rfl,
      mul_pow, mul_mul_mul_comm]
    rw [pow_add] at one
    exact Nat.mul_le_mul one tail

private theorem summed_costs (M T : Nat) (D : Int) (z : Nat → Nat) (ps : List Nat)
    (pos : 0 < D) (zp : ∀ p ∈ ps, (z p : Int) ≤ D) :
    ((↑(ps.map (fun p => T.factorization p*z p+(D.toNat-z p))).sum : Int) =
      totalPrice ps z T + ((entries M D ps z).map (fee D)).sum) ∧
    ((↑(ps.map (fun p => Nat.log p M*z p-D.toNat)).sum : Int) =
      (ps.map (fun p => hinge D ((Nat.log p M : Int) * z p))).sum) := by
  simp only [entries, List.map_map, Function.comp_def, fee, ledgerEntry, totalPrice]
  induction ps with
  | nil => simp
  | cons p ps ih =>
    obtain ⟨a,b⟩ := ih (fun q h => zp q (by simp [h]))
    have h := zp p (by simp)
    simp only [List.map_cons, List.sum_cons, Int.natCast_add, Int.natCast_mul, a, b, hinge]
    omega

theorem LPData.expensive_prime {M T start n : Nat} {ps : List Nat}
    (a : LPData M T (intervalList M start) ps)
    (big : 2401 ≤ M) (lt : T < M^n) (pos : 0 < T)
    (nd : ps.Nodup) (allp : ∀ p, p ∈ ps ↔ Nat.Prime p ∧ p ∣ T)
    (pm : ∀ p ∈ ps, p ≤ M)
    (expo : ∀ p ∈ ps, M^19 < (T.factorization p)^40 * p^38)
    (bad : ¬ Covered n T (intervalList M start)) :
    ∃ p ∈ ps, p^(2*a.D.toNat) < M^(a.z p) := by
  have pr : ∀ p ∈ ps, Nat.Prime p := fun p hp => ((allp p).mp hp).1
  have fac := factors_of_support ps nd T pos allp
  have size : 2 * n ≤ (support (intervalList M start) a.x).length := by
    by_contra! h
    have inc : (support (intervalList M start) a.x).Sublist (intervalList M start) :=
      List.filter_sublist
    exact bad ⟨_,inc,inc.nodup (List.nodup_range' 1),h,
      support_product a.D T _ ps a.x valuation (fun p => T.factorization p)
        a.pos a.box (dvd_of_eq fac.symm) (fun i _ => factors_of_primes _ nd pr i) a.primal⟩
  have hg : ∀ e ∈ entries M a.D ps a.z, good a.D e := actual_good a.zp
  have mass := basis_mass a.D _ a.x _ a.bs valuation (fun p => T.factorization p)
    a.pos a.box hg a.sub a.tight a.active (by
      intro i hi
      simpa only [entries, ledgerEntry, List.map_map, Function.comp_def,
        totalPrice, valuation] using a.slack i hi)
  have cost := rounded_cost a.D _ a.x _ a.bs hg a.box a.sub a.rank mass
  have du := a.dual
  have top := top_hinge M start a.D ps a.z a.pos pr pm
  have low := Int.mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr size) a.pos.le
  obtain ⟨ha,hb⟩ := summed_costs M T a.D a.z ps a.pos a.zp
  have hpos := a.pos
  have coeff : (↑(n*(2*a.D.toNat)) : Int) = a.D * (↑(2*n) : Int) := by
    push_cast
    rw [Int.toNat_of_nonneg a.pos.le]
    ring
  have pay : n*(2*a.D.toNat) + (ps.map (fun p => Nat.log p M*a.z p-a.D.toNat)).sum ≤
      (ps.map (fun p => T.factorization p*a.z p+(a.D.toNat-a.z p))).sum := by
    apply Int.ofNat_le.mp
    rw [Int.natCast_add, coeff, ha, hb]
    omega
  by_contra! cheap
  have all := multiply_cheap M a.D.toNat T a.z ps big (fun p hp => (pr p hp).two_le) pm
    (fun p hp => by have := a.zp p hp; omega) expo cheap
  rw [fac] at all
  have cmp := le_trans (Nat.pow_le_pow_right (show 0 < M by omega) pay) all
  rw [pow_add, pow_mul] at cmp
  exact (Nat.not_le_of_lt (Nat.pow_lt_pow_left lt (by omega : 2*a.D.toNat ≠ 0)))
    (Nat.le_of_mul_le_mul_right cmp (pow_pos (by omega) _))

#print axioms LPData.expensive_prime
end Erdos708.IntegralBound

/-! ## Source Excess -/

namespace Erdos708.IntegralBound

/-- A prime divisor of the chosen divisor occurs in some source entry. -/
theorem prime_source_le (A : List Nat) (M T p : Nat)
    (bound : ∀ a ∈ A, 2 ≤ a ∧ a ≤ M) (hd : T ∣ product A)
    (hp : Nat.Prime p) (ht : p ∣ T) : p ≤ M := by
  have div := ht.trans hd
  clear ht hd
  induction A with
  | nil => exact (hp.not_dvd_one div).elim
  | cons a as ih =>
    rw [product] at div
    rcases hp.dvd_mul.mp div with ha | hs
    · obtain ⟨lo, hi⟩ := bound a (by simp)
      exact (Nat.le_of_dvd (by omega) ha).trans hi
    · exact ih (fun b hb => bound b (by simp [hb])) hs

private theorem aligned_excess (M : Nat) (D : Int) (A ps : List Nat) (z : Nat → Nat)
    (rs : List (List Nat)) (bound : ∀ a ∈ A, 2 ≤ a ∧ a ≤ M)
    (pd : ps.Nodup) (pr : ∀ p ∈ ps, Nat.Prime p) (sub : rs.flatten ⊆ ps)
    (align : List.Forall₂ (fun r a => product r ∣ a) rs A) :
    excessPrice D z rs ≤ (A.map (fun i => max (totalPrice ps z i - 2*D) 0)).sum := by
  induction align with
  | nil => exact le_rfl
  | @cons r a rs as div _ ih =>
    have ha : 0 < a := by have := (bound a (by simp)).1; omega
    have hr : 0 < product r := Nat.pos_of_dvd_of_pos div ha
    have head : r ⊆ ps := fun _ h => sub (by simp [h])
    have tail : rs.flatten ⊆ ps := fun _ h => sub (by simp [h])
    have prime : ∀ p ∈ r, Nat.Prime p := fun p h => pr p (head h)
    have row : (↑(r.map z).sum : Int) ≤ totalPrice ps z a := by
      rw [← price_count_sum ps z r pd head]
      apply sum_le
      intro p _
      rw [count_valuation r prime]
      exact Int.mul_le_mul_of_nonneg_right
        (Int.ofNat_le.mpr ((Nat.factorization_le_iff_dvd hr.ne' ha.ne').mpr div p))
        (Int.natCast_nonneg _)
    have rest := ih (fun b hb => bound b (by simp [hb])) tail
    simp only [excessPrice, List.map_cons, List.sum_cons] at rest ⊢
    exact add_le_add (max_le_max_right _ (by omega)) rest

/-- The sum of excesses over aligned source rows is dominated by that over
all integers from 1 through M, because the source entries are distinct. -/
theorem source_excess (M : Nat) (D : Int) (A ps : List Nat) (z : Nat → Nat)
    (rs : List (List Nat)) (nd : A.Nodup) (bound : ∀ a ∈ A, 2 ≤ a ∧ a ≤ M)
    (pd : ps.Nodup) (pr : ∀ p ∈ ps, Nat.Prime p) (sub : rs.flatten ⊆ ps)
    (align : List.Forall₂ (fun r a => product r ∣ a) rs A) :
    excessPrice D z rs ≤
      ((List.range' 1 M).map (fun i => max (totalPrice ps z i - 2*D) 0)).sum := by
  refine (aligned_excess M D A ps z rs bound pd pr sub align).trans ?_
  rw [← List.sum_toFinset _ nd, ← List.sum_toFinset _ (List.nodup_range' 1)]
  apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => le_max_right _ _)
  intro a ha
  have b := bound a (List.mem_toFinset.mp ha)
  exact List.mem_toFinset.mpr (List.mem_range'.mpr ⟨a - 1, by omega, by omega⟩)

end Erdos708.IntegralBound

/-! ## High Power -/

namespace Erdos708.IntegralBound

/-- Compare exponents by raising to integer powers. The small cofactor
condition loses at most a/100 in the exponent of M. -/
private theorem small_cofactor_power {M p z D k : Nat}
    (big : 2401 ≤ M) (hp : 2 ≤ p) (pos : 0 < D) (hk : 2 ≤ k)
    (high : p^(2*D) < M^z) (c a b : Nat) (sum : a+b = 100)
    (coef : c^100 < 2401^a) (small : M / p^k < c) :
    b * (2*D) < 100 * (k*z) := by
  have pk : 0 < p^k := Nat.pow_pos (by omega)
  have fit := (Nat.div_lt_iff_lt_mul pk).mp small
  have loss : M^b < (p^k)^100 := by
    apply Nat.lt_of_mul_lt_mul_left (a := M^a)
    calc
      M^a * M^b = M^100 := by rw [← Nat.pow_add, sum]
      _ < (c * p^k)^100 := Nat.pow_lt_pow_left fit (by decide)
      _ = c^100 * (p^k)^100 := Nat.mul_pow _ _ _
      _ ≤ M^a * (p^k)^100 := Nat.mul_le_mul_right _
        (coef.le.trans (Nat.pow_le_pow_left big a))
  apply (Nat.pow_lt_pow_iff_right (show 1 < M by omega)).mp
  calc
    M^(b * (2*D)) = (M^b)^(2*D) := Nat.pow_mul _ _ _
    _ < ((p^k)^100)^(2*D) := Nat.pow_lt_pow_left loss (by omega)
    _ = (p^(2*D))^(100*k) := by
      rw [← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul]
      rw [Nat.mul_comm (2*D), Nat.mul_comm 100 k, Nat.mul_assoc k]
    _ < (M^z)^(100*k) := Nat.pow_lt_pow_left high (by omega)
    _ = M^(100 * (k*z)) := by
      rw [← Nat.pow_mul, Nat.mul_comm z, Nat.mul_assoc]

/-- For a high price, the maximal pure power yields a large capped
contribution. Very small cofactor ranges give sharper bounds. -/
theorem high_power (M p z D : Nat) (big : 2401 ≤ M) (hp : 2 ≤ p) (pos : 0 < D)
    (hz : z ≤ D) (high : p^(2*D) < M^z) :
    let k := Nat.log p M
    let K := min (k*z) (2*D)
    let X := M / p^k
    2 ≤ k ∧ 1 ≤ X ∧ 2*D < K+z ∧ 4*D < 3*K ∧
      (X < 2 → 91*D < 50*K) ∧ (2 ≤ X → X < 4 → 82*D < 50*K) := by
  intro k K X
  have upper : M < p^(k+1) := Nat.lt_pow_succ_log_self hp M
  have exp : 2*D < k*z + z := by
    have h := high.trans_le (Nat.pow_le_pow_left upper.le z)
    rw [← Nat.pow_mul, Nat.succ_mul k z] at h
    exact (Nat.pow_lt_pow_iff_right hp).mp h
  have hk : 2 ≤ k := by
    by_contra! h
    have := Nat.mul_le_mul_right z (show k ≤ 1 by omega)
    omega
  have lo := Nat.mul_le_mul_right z hk
  have nonempty : 1 ≤ X := by
    apply (Nat.le_div_iff_mul_le (Nat.pow_pos (show 0 < p by omega))).mpr
    rw [Nat.one_mul]
    exact Nat.pow_log_le_self p (by omega)
  have zp : 0 < z := by
    by_contra! h
    rw [show z = 0 by omega, Nat.mul_zero] at exp
    omega
  unfold K
  refine ⟨hk, nonempty, by omega, by omega, ?_, ?_⟩
  · intro h
    have := small_cofactor_power big hp pos hk high 2 9 91 (by decide) (by decide) h
    omega
  · intro _ h
    have := small_cofactor_power big hp pos hk high 4 18 82 (by decide) (by decide) h
    omega

#print axioms high_power
end Erdos708.IntegralBound

/-! ## Stock Saving -/

namespace Erdos708.IntegralBound

/-- The two consecutive pure powers occupy different summands of the stock. -/
private theorem pair_in_base (M : Nat) (D : Int) (z : Nat → Nat) (p k : Nat)
    (pos : 0 < D) (hp : 2 ≤ p) (hk : 3 ≤ k) (fit : p ^ k ≤ M) :
    capped D ((k : Int) * z p) + capped D (((k - 1 : Nat) : Int) * z p) ≤
      stockBase M D z p p := by
  let f := stockTerm M D z p p
  let js := List.range' 2 (M - 1)
  have prev : p ^ (k - 1) ≤ M :=
    le_trans (Nat.pow_le_pow_right (by omega) (Nat.sub_le k 1)) fit
  have h : k ∈ js := mem_stock_range hp (by omega) fit
  have h' : k - 1 ∈ js.erase k :=
    (List.mem_erase_of_ne (by omega : k - 1 ≠ k)).mpr (mem_stock_range hp (by omega) prev)
  have b : f (k-1) ≤ ((js.erase k).map f).sum := by
    apply List.single_le_sum _ _ (List.mem_map_of_mem h')
    intro x hx
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hx
    unfold f stockTerm capped hinge
    rw [if_pos rfl]
    split <;> omega
  have e : stockBase M D z p p = f k + ((js.erase k).map f).sum := by
    change (js.map f).sum = _
    rw [((List.perm_cons_erase h).map f).sum_eq, List.map_cons, List.sum_cons]
  rw [e]
  simpa only [f, stockTerm, if_pos rfl, if_pos fit, if_pos prev]
    using Int.add_le_add_left b (f k)

/-- The two highest pure powers pay the indicated amount. For k = 2 the
second charge vanishes, since a single prime has price at most D. -/
theorem stock_adjacent (M : Nat) (D : Int) (ps : List Nat) (z : Nat → Nat) (p k : Nat)
    (pos : 0 < D) (nd : ps.Nodup) (pr : ∀ q ∈ ps, Nat.Prime q)
    (zp : ∀ q ∈ ps, (z q : Int) ≤ D) (hp : p ∈ ps) (hk : 2 ≤ k) (fit : p ^ k ≤ M) :
    let K := min ((k : Int) * z p) (2*D)
    K - D + max (K - D - z p) 0 ≤ stockSum M D ps z p := by
  dsimp only
  have zle := zp p hp
  by_cases he : k = 2
  · subst k
    have b := stock_power M D ps z p 2 nd (fun q h => (pr q h).two_le) zp hp hk fit
    unfold capped hinge at b
    simp only [Nat.cast_ofNat] at b ⊢
    omega
  · have pair := pair_in_base M D z p k pos (pr p hp).two_le (by omega) fit
    have hs := le_trans pair ((stock_parts_le M D ps z p zle).2 p hp)
    rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one, Int.sub_mul, Int.one_mul] at hs
    unfold capped hinge at hs
    omega

/-- Savings left after first charges. For every other prime its first charge
is at most its stock. The selected prime pays at most its fee. -/
theorem stock_saving (M : Nat) (D : Int) (ps : List Nat) (z : Nat → Nat) (p : Nat)
    (pos : 0 < D) (nd : ps.Nodup) (pr : ∀ q ∈ ps, Nat.Prime q)
    (zp : ∀ q ∈ ps, (z q : Int) ≤ D) (hp : p ∈ ps) (hk : 2 ≤ Nat.log p M) :
    let K := min ((Nat.log p M : Int) * z p) (2*D)
    ((entries M D ps z).map (first D)).sum + (K-D + max (K-D-z p) 0 - (D-z p)) ≤
      (ps.map (stockSum M D ps z)).sum := by
  have hM : M ≠ 0 := by
    intro h
    rw [h, Nat.log_zero_right] at hk
    omega
  have b := stock_adjacent M D ps z p (Nat.log p M) pos nd pr zp hp hk
    (Nat.pow_log_le_self p hM)
  let f := first D ∘ ledgerEntry M D ps z
  let g := stockSum M D ps z
  have rest : ((ps.erase p).map f).sum ≤ ((ps.erase p).map g).sum :=
    List.sum_le_sum (fun q _ => min_le_right (D - (z q : Int)) (g q))
  have top : f p ≤ D - (z p : Int) := min_le_left _ (g p)
  dsimp only at b ⊢
  rw [entries, List.map_map]
  change (ps.map f).sum + _ ≤ (ps.map g).sum
  rw [((List.perm_cons_erase hp).map f).sum_eq, ((List.perm_cons_erase hp).map g).sum_eq,
    List.map_cons, List.sum_cons, List.map_cons, List.sum_cons]
  change _ ≤ g p at b
  omega

end Erdos708.IntegralBound

/-! ## Stock Index -/

namespace Erdos708.IntegralBound

/-- The source integer attached to a stock term. -/
def stockIndex (q p j : Nat) := if p = q then p^j else p^j*q

/-- Difference between the capped hinge at the raw price and at the capped price. -/
def priceGap (D : Int) (ps : List Nat) (z : Nat → Nat) (i : Nat) :=
  capped D (totalPrice ps z i) - siteWeight D ps z i

end Erdos708.IntegralBound

/-! ## High Surplus -/

namespace Erdos708.IntegralBound

/-- Extend the actual witness by zero off the prime list. -/
def primeWitness (M : Nat) (D : Int) (ps : List Nat) (z : Nat → Nat) (q : Nat) : Int :=
  if q ∈ ps then witness D (ledgerEntry M D ps z q) else 0

/-- The pure-power surplus, enlarged when the two small primes are active
and four times the maximal power still fits. -/
def bonus (M : Nat) (D : Int) (ps : List Nat) (z : Nat → Nat) (p : Nat) : Int :=
  let k := Nat.log p M
  let K := min ((k : Int) * z p) (2*D)
  let X := M / p^k
  let E := K-D + max (K-D-z p) 0 - (D-z p)
  if 0 < min (primeWitness M D ps z 2) (primeWitness M D ps z 3) ∧ 4 ≤ X
  then max E (min (D-2*(z 2 : Int)) (K-D)) else E

private theorem witness_bounds (M : Nat) (D : Int) (ps : List Nat) (z : Nat → Nat)
    (pos : 0 < D) (zp : ∀ q ∈ ps, (z q : Int) ≤ D) (q : Nat) :
    0 ≤ primeWitness M D ps z q ∧ primeWitness M D ps z q ≤ D := by
  unfold primeWitness
  split
  · next h =>
      have goodq := actual_good (M := M) zp _ (List.mem_map_of_mem h)
      unfold good at goodq
      unfold witness fee
      omega
  · omega

private theorem active_witness {M : Nat} {D : Int} {ps : List Nat} {z : Nat → Nat} {q : Nat}
    (hw : 0 < primeWitness M D ps z q) :
    q ∈ ps ∧ primeWitness M D ps z q ≤ D - z q - stockSum M D ps z q := by
  unfold primeWitness at *
  split at hw
  · next h =>
      rw [if_pos h]
      simp only [witness, fee, ledgerEntry] at hw ⊢
      exact ⟨h, by omega⟩
  · omega

private theorem active_two_price {M : Nat} {D : Int} {ps : List Nat} {z : Nat → Nat}
    (big : 2401 ≤ M) (nd : ps.Nodup) (lo : ∀ q ∈ ps, 2 ≤ q)
    (zp : ∀ q ∈ ps, (z q : Int) ≤ D) (hw : 0 < primeWitness M D ps z 2) :
    6 * (z 2 : Int) < D := by
  obtain ⟨mem, left⟩ := active_witness hw
  have stock := stock_power M D ps z 2 11 nd lo zp mem (by decide)
    (le_trans (by decide : (2:Nat)^11 ≤ 2401) big)
  unfold capped hinge at stock
  omega

private theorem active_two_ne {M p k : Nat} {D : Int} {ps : List Nat} {z : Nat → Nat}
    (nd : ps.Nodup) (lo : ∀ q ∈ ps, 2 ≤ q) (zp : ∀ q ∈ ps, (z q : Int) ≤ D)
    (hp : p ∈ ps) (hk : 2 ≤ k) (fit : p^k ≤ M)
    (highK : 2*D < min ((k : Int) * z p) (2*D) + z p)
    (hw : 0 < primeWitness M D ps z 2) : p ≠ 2 := by
  have stock := stock_power M D ps z p k nd lo zp hp hk fit
  unfold capped hinge at stock
  have paid : D - z p < stockSum M D ps z p := by omega
  intro he
  rw [he] at paid
  have left := (active_witness hw).2
  omega

/-- A high price provides every numerical and witness inequality needed
in the strict-surplus argument. -/
theorem actual_power (M : Nat) (D : Int) (ps : List Nat) (z : Nat → Nat) (p : Nat)
    (big : 2401 ≤ M) (pos : 0 < D) (nd : ps.Nodup) (pr : ∀ q ∈ ps, Nat.Prime q)
    (zp : ∀ q ∈ ps, (z q : Int) ≤ D) (hp : p ∈ ps) (high : p^(2*D.toNat) < M^(z p)) :
    Nonempty (PowerData D (primeWitness M D ps z 2) (primeWitness M D ps z 3)
      (bonus M D ps z p)) := by
  let k := Nat.log p M
  let K := min ((k : Int) * z p) (2*D)
  let X := M / p^k
  have lo : ∀ q ∈ ps, 2 ≤ q := fun q hq => (pr q hq).two_le
  have pp := zp p hp
  have fit : p^k ≤ M := Nat.pow_log_le_self p (by omega)
  obtain ⟨hk, hx, htop, hthird, hsmall, hmid⟩ :=
    high_power M p (z p) D.toNat big (lo p hp) (by omega) (by omega) high
  simp only [show Nat.log p M = k from rfl] at hk hx htop hthird hsmall hmid
  have highK : 2*D < K + z p := by omega
  refine ⟨⟨X, K, z p, z 2, by omega, ⟨by omega, pp⟩, min_le_right _ _, highK, by omega,
    ?_, ?_, witness_bounds M D ps z pos zp 2, witness_bounds M D ps z pos zp 3, ?_, ?_, ?_, ?_⟩⟩
  · intro h
    have := hsmall (by omega)
    omega
  · intro h h'
    have := hmid (by omega) (by omega)
    omega
  · exact active_two_price big nd lo zp
  · intro both room
    have hw : 0 < primeWitness M D ps z 2 := lt_of_lt_of_le both (min_le_left _ _)
    obtain ⟨mem, left⟩ := active_witness hw
    have ne := active_two_ne nd lo zp hp hk fit highK hw
    have fit2 : p^k * 2 ≤ M := by
      rw [Nat.mul_comm]
      apply (Nat.le_div_iff_mul_le (Nat.pow_pos (pr p hp).pos)).mp
      omega
    have mixed := (base_parts M D z 2 p (zp 2 mem)).2 k
      (mem_stock_range (lo p hp) hk fit)
    have stock := mixed.trans ((stock_parts_le M D ps z 2 (zp 2 mem)).2 p hp)
    rw [stockTerm, if_neg ne, if_pos fit2, hinge] at stock
    omega
  · dsimp only [bonus]
    split
    · exact le_max_left _ _
    · exact le_rfl
  · intro both room
    have hx4 : 4 ≤ X := by omega
    dsimp only [bonus]
    rw [if_pos ⟨both, hx4⟩]
    exact le_max_right _ _

/-- After the first charges the pure bonus is paid by the stock savings.
The larger mixed bonus uses the extra gap at the site 4 times the power. -/
theorem bonus_paid (M : Nat) (D : Int) (ps : List Nat) (z : Nat → Nat) (p : Nat)
    (big : 2401 ≤ M) (pos : 0 < D) (nd : ps.Nodup) (pr : ∀ q ∈ ps, Nat.Prime q)
    (zp : ∀ q ∈ ps, (z q : Int) ≤ D) (hp : p ∈ ps) (high : p^(2*D.toNat) < M^(z p))
    (plain : (ps.map (stockSum M D ps z)).sum ≤ ((List.range' 1 M).map (priceGap D ps z)).sum)
    (extra : ∀ k : Nat, 2 ≤ k → 4*p^k ≤ M → 2 ∈ ps → p ≠ 2 → 2*(z 2 : Int) ≤ D →
      D ≤ (k : Int)*z p → (ps.map (stockSum M D ps z)).sum +
        min (D-2*(z 2 : Int)) (min ((k : Int)*z p) (2*D)-D) ≤
          ((List.range' 1 M).map (priceGap D ps z)).sum) :
    ((entries M D ps z).map (first D)).sum + bonus M D ps z p ≤
      ((List.range' 1 M).map (priceGap D ps z)).sum := by
  have lo : ∀ q ∈ ps, 2 ≤ q := fun q hq => (pr q hq).two_le
  have pp := zp p hp
  obtain ⟨hk, _, htop, _⟩ :=
    high_power M p (z p) D.toNat big (lo p hp) (by omega) (by omega) high
  have purePaid := (stock_saving M D ps z p pos nd pr zp hp hk).trans plain
  dsimp only [bonus]
  split
  · next h =>
      have hw : 0 < primeWitness M D ps z 2 := lt_of_lt_of_le h.1 (min_le_left _ _)
      have price := active_two_price big nd lo zp hw
      have fit := (Nat.le_div_iff_mul_le (Nat.pow_pos (pr p hp).pos)).mp h.2
      have ne := active_two_ne nd lo zp hp hk (Nat.pow_log_le_self p (by omega)) (by omega) hw
      have mixed := extra _ hk fit (active_witness hw).1 ne (by omega) (by omega)
      have first_le : ((entries M D ps z).map (first D)).sum ≤
          (ps.map (stockSum M D ps z)).sum := by
        rw [entries, List.map_map]
        exact sum_le ps _ _ (fun q _ => min_le_right (D - (z q : Int)) (stockSum M D ps z q))
      omega
  · exact purePaid

#print axioms actual_power
#print axioms bonus_paid
end Erdos708.IntegralBound
