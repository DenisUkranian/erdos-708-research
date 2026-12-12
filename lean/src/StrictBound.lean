import PriceReduction

/-!
# The extremal function and the conditional interval bound
-/

/-! ## Stock Values -/

namespace Erdos708.IntegralBound

theorem gap_nonneg (D : Int) (ps : List Nat) (z : Nat → Nat) (i : Nat) :
    0 ≤ priceGap D ps z i := by
  have le : siteCap D ps z i ≤ totalPrice ps z i := by
    apply sum_le
    exact fun _ _ => min_le_right _ _
  unfold priceGap siteWeight capped hinge
  omega

private theorem power_sum (ps : List Nat) (z : Nat → Nat) (p j : Nat)
    (nd : ps.Nodup) (pr : Nat.Prime p) (hp : p ∈ ps)
    (f : Int → Int) (zero : f 0 = 0) :
    (ps.map (fun a => f ((((p^j).factorization a) : Int) * z a))).sum =
      f ((j : Int) * z p) := by
  rw [← List.sum_toFinset _ nd, Finset.sum_eq_single_of_mem p (List.mem_toFinset.mpr hp)]
  · simp [pr.factorization_pow]
  · intro a _ ha
    simp [pr.factorization_pow, Ne.symm ha, zero]

private theorem pair_sum (ps : List Nat) (z : Nat → Nat) (p j q k : Nat)
    (nd : ps.Nodup) (pp : Nat.Prime p) (pq : Nat.Prime q)
    (hp : p ∈ ps) (hq : q ∈ ps) (ne : p ≠ q)
    (f : Int → Int) (zero : f 0 = 0) :
    (ps.map (fun a => f ((((p^j*q^k).factorization a) : Int) * z a))).sum =
      f ((j : Int) * z p) + f ((k : Int) * z q) := by
  have sub : ({p,q} : Finset Nat) ⊆ ps.toFinset := by
    intro a ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl <;> simp [hp, hq]
  rw [← List.sum_toFinset _ nd, ← Finset.sum_subset sub]
  · simp [Nat.factorization_mul (pow_ne_zero j pp.ne_zero) (pow_ne_zero k pq.ne_zero),
      pp.factorization_pow, pq.factorization_pow, Finsupp.single_apply, ne, Ne.symm ne]
  · intro a _ ha
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha
    simp [Nat.factorization_mul (pow_ne_zero j pp.ne_zero) (pow_ne_zero k pq.ne_zero),
      pp.factorization_pow, pq.factorization_pow,
      Ne.symm ha.1, Ne.symm ha.2, zero]

private theorem pair_gap (D : Int) (ps : List Nat) (z : Nat → Nat) (p j q k : Nat)
    (pos : 0 < D) (nd : ps.Nodup) (pr : ∀ a ∈ ps, Nat.Prime a)
    (hp : p ∈ ps) (hq : q ∈ ps) (ne : p ≠ q) (low : (k : Int) * z q ≤ D) :
    priceGap D ps z (p^j*q^k) = min (D - (k : Int)*z q) (hinge D ((j : Int)*z p)) := by
  have formula := pair_sum ps z p j q k nd (pr p hp) (pr q hq) hp hq ne
  have raw := formula (fun x => x) rfl
  dsimp only at raw
  have full := formula (min D) (min_eq_right pos.le)
  have nonneg := Int.mul_nonneg (Int.natCast_nonneg k) (Int.natCast_nonneg (z q))
  unfold priceGap totalPrice siteWeight siteCap
  rw [raw, full]
  unfold capped hinge
  omega

theorem stock_value (M : Nat) (D : Int) (ps : List Nat) (z : Nat → Nat) (q p j : Nat)
    (pos : 0 < D) (nd : ps.Nodup) (pr : ∀ a ∈ ps, Nat.Prime a)
    (zp : ∀ a ∈ ps, (z a : Int) ≤ D) (hq : q ∈ ps) (hp : p ∈ ps) (_hj : 2 ≤ j) :
    stockTerm M D z q p j =
      if stockIndex q p j ≤ M then priceGap D ps z (stockIndex q p j) else 0 := by
  -- The value formula also holds below the stock range.
  by_cases ne : p = q
  · simp only [stockTerm, stockIndex, if_pos ne]
    split
    · have formula := power_sum ps z p j nd (pr p hp) hp
      have raw := formula (fun x => x) rfl
      dsimp only at raw
      have full := formula (min D) (min_eq_right pos.le)
      unfold priceGap totalPrice siteWeight siteCap
      rw [raw, full]
      unfold capped hinge
      omega
    · rfl
  · have pair := pair_gap D ps z p j q 1 pos nd pr hp hq ne (by simpa using zp q hq)
    simp only [pow_one, Int.natCast_one, one_mul] at pair
    simp only [stockTerm, stockIndex, if_neg ne, pair]

theorem four_value (D : Int) (ps : List Nat) (z : Nat → Nat) (p k : Nat)
    (pos : 0 < D) (nd : ps.Nodup) (pr : ∀ a ∈ ps, Nat.Prime a)
    (h2 : 2 ∈ ps) (hp : p ∈ ps) (hne : p ≠ 2)
    (z2 : 2 * (z 2 : Int) ≤ D) (hz : D ≤ (k : Int) * z p) :
    min (D-2*(z 2 : Int)) (min ((k : Int)*z p) (2*D)-D) ≤ priceGap D ps z (4*p^k) := by
  rw [Nat.mul_comm 4, show 4 = (2 : Nat)^2 by rfl,
    pair_gap D ps z p k 2 2 pos nd pr hp h2 hne (by simpa using z2)]
  unfold hinge
  omega

end Erdos708.IntegralBound

/-! ## Stock Disjoint -/

namespace Erdos708.IntegralBound

/-- The repeated base has valuation j. Any other base can occur only once,
and then it must be the prime indexing the stock. -/
theorem stock_factorization {q p : Nat} (hq : Nat.Prime q) (hp : Nat.Prime p) (j r : Nat) :
    (stockIndex q p j).factorization r = if p = r then j else if q = r then 1 else 0 := by
  unfold stockIndex
  split
  · rename_i h
    subst q
    rw [hp.factorization_pow, Finsupp.single_apply]
    split <;> rfl
  · rename_i h
    rw [Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) hq.ne_zero, hp.factorization_pow,
      hq.factorization, Finsupp.add_apply, Finsupp.single_apply, Finsupp.single_apply]
    by_cases e : p = r
    · subst r
      simp [Ne.symm h]
    · simp [e]

theorem stock_repeated {q p j : Nat} (hq : Nat.Prime q) (hp : Nat.Prime p)
    (hj : 2 ≤ j) (r : Nat) : 2 ≤ (stockIndex q p j).factorization r ↔ p = r := by
  rw [stock_factorization hq hp]
  by_cases e : p = r <;> simp [e, hj]
  split <;> omega

/-- A stock index determines its repeated prime and exponent. The remaining
factor identifies the stock, including the pure-power case. -/
theorem stock_inj {q p j a b i : Nat} (hq : Nat.Prime q) (hp : Nat.Prime p)
    (ha : Nat.Prime a) (hb : Nat.Prime b) (hj : 2 ≤ j) (hi : 2 ≤ i)
    (eq : stockIndex q p j = stockIndex a b i) : q = a ∧ p = b ∧ j = i := by
  have hpb : p = b := by
    rw [← stock_repeated hq hp hj, eq, stock_repeated ha hb hi]
  subst b
  have hval (r : Nat) := congrArg (fun n : Nat => n.factorization r) eq
  simp only [stock_factorization hq hp, stock_factorization ha hb] at hval
  refine ⟨?_, rfl, by simpa using hval p⟩
  by_cases ep : p = q
  · by_contra h
    have ea : p ≠ a := ep.symm ▸ h
    simpa [ea, h] using hval a
  · by_contra h
    simpa [ep, Ne.symm h] using hval q

/-- The auxiliary integer 4 P^k has two distinct repeated prime factors. -/
theorem four_disjoint {q p j P k : Nat} (hq : Nat.Prime q) (hp : Nat.Prime p)
    (hP : Nat.Prime P) (hne : P ≠ 2) (hj : 2 ≤ j) (hk : 2 ≤ k) :
    stockIndex q p j ≠ 4 * P^k := by
  intro eq
  have hn : 4 * P^k ≠ 0 := mul_ne_zero (by decide) (pow_ne_zero _ hP.ne_zero)
  have two : p = 2 := by
    rw [← stock_repeated hq hp hj, eq]
    exact (Nat.prime_two.pow_dvd_iff_le_factorization hn).mp (Nat.dvd_mul_right 4 _)
  have other : p = P := by
    rw [← stock_repeated hq hp hj, eq]
    exact hk.trans ((hP.pow_dvd_iff_le_factorization hn).mp (Nat.dvd_mul_left _ _))
  exact hne (other.symm.trans two)

end Erdos708.IntegralBound

/-! ## Stock Budget -/

/-! Sum the stock terms by their distinct source integers, leaving
room for the additional term at four times a prime power. -/
namespace Erdos708.IntegralBound
open Finset

private def indexOfTerm (t : Nat × Nat × Nat) := stockIndex t.1 t.2.1 t.2.2

private def triples (M : Nat) (ps : List Nat) :=
  (ps.toFinset ×ˢ ps.toFinset ×ˢ (List.range' 2 (M-1)).toFinset).filter
    (fun t => indexOfTerm t ≤ M)

private theorem parts {t : Nat × Nat × Nat} {M : Nat} {ps : List Nat}
    (ht : t ∈ triples M ps) :
    t.1 ∈ ps ∧ t.2.1 ∈ ps ∧ 2 ≤ t.2.2 ∧ indexOfTerm t ≤ M := by
  simp only [triples, mem_filter, mem_product, List.mem_toFinset, List.mem_range'_1] at ht
  exact ⟨ht.1.1, ht.1.2.1, ht.1.2.2.1, ht.2⟩

private theorem index_subset (M : Nat) (ps : List Nat) (pr : ∀ q ∈ ps, Nat.Prime q) :
    (triples M ps).image indexOfTerm ⊆ (List.range' 1 M).toFinset := by
  intro x hx
  obtain ⟨⟨q,p,j⟩,ht,rfl⟩ := mem_image.mp hx
  obtain ⟨hq,hp,_,le⟩ := parts ht
  rw [List.mem_toFinset, List.mem_range'_1]
  refine ⟨?_,by omega⟩
  change 0 < stockIndex q p j
  unfold stockIndex
  split
  · exact pow_pos (pr p hp).pos _
  · exact Nat.mul_pos (pow_pos (pr p hp).pos _) (pr q hq).pos

theorem stock_as_sum (M : Nat) (D : Int) (ps : List Nat) (z : Nat → Nat)
    (pos : 0 < D) (nd : ps.Nodup) (pr : ∀ q ∈ ps, Nat.Prime q)
    (zp : ∀ q ∈ ps, (z q : Int) ≤ D) :
    (ps.map (stockSum M D ps z)).sum =
      ∑ i ∈ (triples M ps).image indexOfTerm, priceGap D ps z i := by
  have inj : Set.InjOn indexOfTerm (triples M ps : Set (Nat × Nat × Nat)) := by
    rintro ⟨q,p,j⟩ h ⟨a,b,i⟩ h' eq
    obtain ⟨hq,hp,hj,_⟩ := parts h
    obtain ⟨ha,hb,hi,_⟩ := parts h'
    obtain ⟨rfl,rfl,rfl⟩ := stock_inj (pr q hq) (pr p hp) (pr a ha) (pr b hb) hj hi eq
    rfl
  rw [sum_image inj, triples, sum_filter, sum_product, ← List.sum_toFinset _ nd]
  refine sum_congr rfl ?_
  intro q hq
  rw [stockSum, ← List.sum_toFinset _ nd, sum_product]
  refine sum_congr rfl ?_
  intro p hp
  rw [stockBase, ← List.sum_toFinset _ (List.nodup_range' 1)]
  refine sum_congr rfl ?_
  intro j hj
  exact stock_value M D ps z q p j pos nd pr zp (List.mem_toFinset.mp hq)
    (List.mem_toFinset.mp hp) (List.mem_range'_1.mp (List.mem_toFinset.mp hj)).1

theorem stock_budget (M : Nat) (D : Int) (ps : List Nat) (z : Nat → Nat)
    (pos : 0 < D) (nd : ps.Nodup) (pr : ∀ q ∈ ps, Nat.Prime q)
    (zp : ∀ q ∈ ps, (z q : Int) ≤ D) :
    (ps.map (stockSum M D ps z)).sum ≤ ((List.range' 1 M).map (priceGap D ps z)).sum := by
  rw [stock_as_sum M D ps z pos nd pr zp, ← List.sum_toFinset _ (List.nodup_range' 1)]
  exact sum_le_sum_of_subset_of_nonneg (index_subset M ps pr)
    (fun i _ _ => gap_nonneg D ps z i)

theorem four_budget (M : Nat) (D : Int) (ps : List Nat) (z : Nat → Nat) (p : Nat)
    (pos : 0 < D) (nd : ps.Nodup) (pr : ∀ q ∈ ps, Nat.Prime q)
    (zp : ∀ q ∈ ps, (z q : Int) ≤ D) (hp : p ∈ ps)
    (k : Nat) (hk : 2 ≤ k) (fit : 4*p^k ≤ M) (h2 : 2 ∈ ps) (hne : p ≠ 2)
    (z2 : 2*(z 2 : Int) ≤ D) (hz : D ≤ (k : Int)*z p) :
    (ps.map (stockSum M D ps z)).sum + min (D-2*(z 2 : Int)) (min ((k : Int)*z p) (2*D)-D)
    ≤ ((List.range' 1 M).map (priceGap D ps z)).sum := by
  let S := (triples M ps).image indexOfTerm
  have dis : 4*p^k ∉ S := by
    intro h
    obtain ⟨⟨q,b,j⟩,ht,eq⟩ := mem_image.mp h
    obtain ⟨hq,hb,hj,_⟩ := parts ht
    exact four_disjoint (pr q hq) (pr b hb) (pr p hp) hne hj hk eq
  have inc : insert (4*p^k) S ⊆ (List.range' 1 M).toFinset := by
    apply insert_subset _ (index_subset M ps pr)
    have h0 := pow_pos (pr p hp).pos k
    rw [List.mem_toFinset, List.mem_range'_1]
    omega
  have pay := sum_le_sum_of_subset_of_nonneg inc
    (fun i _ _ => gap_nonneg D ps z i)
  rw [sum_insert dis] at pay
  rw [stock_as_sum M D ps z pos nd pr zp, ← List.sum_toFinset _ (List.nodup_range' 1), add_comm]
  exact le_trans (add_le_add_left (four_value D ps z p k pos nd pr h2 hp hne z2 hz) _) pay

#print axioms stock_budget
noncomputable def twiceRepeated (M : ℕ) : Finset ℕ := by
  classical
  exact (Ioc 0 M).filter fun x => ∃ p q, p ≠ q ∧ 2 ≤ x.factorization p ∧ 2 ≤ x.factorization q

theorem double_budget (M : Nat) (D : Int) (ps : List Nat) (z : Nat → Nat)
    (pos : 0 < D) (nd : ps.Nodup) (pr : ∀ q ∈ ps, Nat.Prime q)
    (zp : ∀ q ∈ ps, (z q : Int) ≤ D) :
    (ps.map (stockSum M D ps z)).sum + (∑ i ∈ twiceRepeated M, priceGap D ps z i) ≤
      ((List.range' 1 M).map (priceGap D ps z)).sum := by
  classical
  let S := (triples M ps).image indexOfTerm
  have dis : Disjoint S (twiceRepeated M) := by
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨⟨q,b,j⟩,ht,rfl⟩ := mem_image.mp hx
    obtain ⟨hq,hb,hj,_⟩ := parts ht
    obtain ⟨p,r,ne,a,c⟩ := (mem_filter.mp hy).2
    have eq := stock_repeated (pr q hq) (pr b hb) hj
    exact ne (((eq p).mp a).symm.trans ((eq r).mp c))
  have inc : S ∪ twiceRepeated M ⊆ (List.range' 1 M).toFinset := by
    apply union_subset (index_subset M ps pr)
    intro x h
    obtain ⟨l,r⟩ := mem_Ioc.mp (mem_filter.mp h).1
    rw [List.mem_toFinset,List.mem_range'_1]
    omega
  rw [stock_as_sum M D ps z pos nd pr zp,← sum_union dis,
    ← List.sum_toFinset _ (List.nodup_range' 1)]
  exact sum_le_sum_of_subset_of_nonneg inc (fun i _ _ => gap_nonneg D ps z i)

#print axioms four_budget
end Erdos708.IntegralBound

/-! ## Vertex Gap -/

/-! A reduction to three independent inputs. The large-M inputs involve
the feasible valuation LP and a comparison of explicit sums.
All prices and all interval sums use the actual factorization. -/
namespace Erdos708.IntegralBound

/-- Scaled LP vertex and dual on the prime support of a feasible divisor.
The scale is allowed to depend on the instance. -/
def VertexExistence : Prop :=
  ∀ (M start T : Nat), 2401 ≤ M → 0 < T →
    T ∣ product (intervalList M start) →
    Nonempty (LPData M T (intervalList M start) (primesOf T))

/-- The comparison in Section 3, multiplied by two. It is independent
of the LP, the source set and minimality. -/
def ShiftedGap : Prop :=
  ∀ (M start : Nat) (D : Int) (ps : List Nat) (z : Nat → Nat),
    2401 ≤ M → 0 < D → ps.Nodup → (∀ p ∈ ps, Nat.Prime p) →
    (∀ p ∈ ps, p ≤ M) → (∀ p ∈ ps, (z p : Int) ≤ D) →
    2 * ((List.range' 1 M).map (fun i => max (totalPrice ps z i - 2*D) 0)).sum +
      2 * ((List.range' 1 M).map (priceGap D ps z)).sum +
      ((intervalList M start).map (siteWeight D ps z)).sum ≤
      2 * ((intervalList M start).map (fun i => hinge D (totalPrice ps z i))).sum

private theorem witness_at (M : Nat) (D : Int) (ps : List Nat) (z : Nat → Nat)
    (q : Nat) (e : Entry) (he : e ∈ entries M D ps z) (eq : e.p = q) :
    witness D e ≤ primeWitness M D ps z q := by
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp he
  change p = q at eq
  subst q
  simp only [primeWitness, if_pos hp, le_refl]

theorem gap_to_surplus (gap : ShiftedGap) (M start : Nat) (D : Int) (ps : List Nat)
    (z : Nat → Nat) (p : Nat) (big : 2401 ≤ M) (pos : 0 < D)
    (nd : ps.Nodup) (pr : ∀ q ∈ ps, Nat.Prime q) (pm : ∀ q ∈ ps, q ≤ M)
    (zp : ∀ q ∈ ps, (z q : Int) ≤ D) (hp : p ∈ ps) (high : p^(2*D.toNat) < M^(z p)) :
    ((entries M D ps z).map (first D)).sum + ((entries M D ps z).map (witness D)).sum <
      ((intervalList M start).map (fun i => hinge D (totalPrice ps z i))).sum -
        ((List.range' 1 M).map (fun i => max (totalPrice ps z i - 2*D) 0)).sum := by
  obtain ⟨u⟩ := actual_power M D ps z p big pos nd pr zp hp high
  have paid := bonus_paid M D ps z p big pos nd pr zp hp high
    (stock_budget M D ps z pos nd pr zp) (four_budget M D ps z p pos nd pr zp hp)
  have sharp := strict_power D u.X u.K u.z u.z2 _ _ _ pos u.floor u.price u.top u.high
    u.third u.small u.middle u.two u.three u.price2 u.mixed u.pure u.four
  have hw := actual_witnesses start _ _ nd pr (witness_at M D ps z 2) (witness_at M D ps z 3)
  have ov := overlap D _ _ _ _ (actual_good zp) (by
    intro t ht
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp ht
    unfold siteWeight capped hinge
    omega) u.two.1 u.three.1 hw
  have cmp := gap M start D ps z big pos nd pr pm zp
  unfold intervalList at cmp ⊢
  omega

/-- The finite base is not needed in the argument on a minimal large failure. -/
theorem no_failure_of_vertex_gap (vertex : VertexExistence) (gap : ShiftedGap) :
    NarrowNoFailure := by
  intro A M start T nd hn bound _ big _ hd mini bad
  have pos := Nat.pos_of_dvd_of_pos hd (product_positive A (fun a ha => (bound a ha).1))
  have allp : ∀ p, p ∈ primesOf T ↔ Nat.Prime p ∧ p ∣ T := by
    intro p
    rw [primesOf, Finset.mem_toList, Nat.mem_primeFactors_of_ne_zero pos.ne']
  have pr := fun p hp => ((allp p).mp hp).1
  have distinct : (primesOf T).Nodup := Finset.nodup_toList _
  have pm : ∀ p ∈ primesOf T, p ≤ M := fun p hp =>
    prime_source_le A M T p bound hd (pr p hp) ((allp p).mp hp).2
  obtain ⟨rs,len,size,labels,count,align⟩ := source_factor_rows_aligned A M T bound hd
  have sub : rs.flatten ⊆ primesOf T := fun p hp => (allp p).mpr (labels p hp)
  have expo : ∀ p ∈ primesOf T, M^19 < (T.factorization p)^40 * p^38 := by
    intro p hp
    obtain ⟨pq,pt⟩ := (allp p).mp hp
    exact exponent_scaled_of_minimal_power M p _ (A.length-1) (by omega)
      (list_prime_power A M start T p nd hn bound hd mini bad pq pt)
  obtain ⟨a⟩ := vertex M start T big pos (hd.trans (full_supply A M start nd bound))
  have lt := source_strict A M T nd (by omega) bound hd
  obtain ⟨p,hp,high⟩ := a.expensive_prime big lt pos distinct allp pm expo bad
  have pay := gap_to_surplus gap M start a.D _ a.z p big a.pos distinct pr pm a.zp hp high
  have dom := source_excess M a.D A _ a.z rs nd bound distinct pr sub align
  have card := a.cardinality_of_surplus big distinct pr sub size count expo
    (pay.trans_le (sub_le_sub_left dom _))
  rw [len] at card
  have inc : (support (intervalList M start) a.x).Sublist (intervalList M start) :=
    List.filter_sublist
  apply bad
  refine ⟨_, inc, inc.nodup (List.nodup_range' 1), card, ?_⟩
  exact support_product a.D T _ (primesOf T) a.x valuation (fun p => T.factorization p)
    a.pos a.box (dvd_of_eq (factors_of_support _ distinct T pos allp).symm)
    (fun i _ => factors_of_primes _ distinct pr i) a.primal

/-- The three inputs are discharged in StrictResult. -/
theorem interval_from_vertex_gap (base : NarrowBaseResidue)
    (vertex : VertexExistence) (gap : ShiftedGap) : IntervalClaim :=
  reduction_no_failure base (no_failure_of_vertex_gap vertex gap)

#check interval_from_vertex_gap
#print axioms gap_to_surplus
#print axioms no_failure_of_vertex_gap
#print axioms interval_from_vertex_gap
end Erdos708.IntegralBound

/-! ## Site Loss -/

namespace Erdos708.IntegralBound

open Finset PairCoverPipeline IntervalLevelCover

/-- A weighted level count, obtained by telescoping the increments of f. -/
private theorem weighted_levels (S : Finset Nat) (v : Nat → Nat) (L : Nat)
    (f : Nat → Int) (zero : f 0 = 0) (bound : ∀ i ∈ S, v i ≤ L) :
    (∑ i ∈ S, f (v i)) =
      ∑ j ∈ range L, (level S v (j+1) : Int) * (f (j+1) - f j) := by
  have point (i : Nat) (hi : i ∈ S) :
      f (v i) = ∑ j ∈ range L, if j+1 ≤ v i then f (j+1) - f j else 0 := by
    have eq : (range L).filter (fun j => j+1 ≤ v i) = range (v i) := by
      ext j
      simp only [mem_filter, mem_range]
      have := bound i hi
      omega
    rw [← sum_filter, eq, sum_range_sub, zero, sub_zero]
  rw [sum_congr rfl point, sum_comm]
  apply sum_congr rfl
  intro j _
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  rfl

private theorem loss_range (s M : Nat) (f : Nat → Int) :
    ((intervalList M s).map f).sum = ∑ i ∈ Ioc s (s+M), f i := by
  have eq : (intervalList M s).toFinset = Ioc s (s+M) := by
    ext i
    rw [List.mem_toFinset, intervalList, List.mem_range'_1, mem_Ioc]
    omega
  rw [← eq, List.sum_toFinset _ (List.nodup_range' 1)]

private theorem one_loss (M start : Nat) (D : Int) (p w : Nat)
    (pos : 0 < D) (pp : Nat.Prime p) :
    ((List.range' 1 M).map (fun i => hinge D ((i.factorization p : Int) * w))).sum ≤
      ((intervalList M start).map (fun i => hinge D ((i.factorization p : Int) * w))).sum := by
  let f := fun n : Nat => hinge D ((n : Int) * w)
  let v := fun i : Nat => i.factorization p
  have zero : f 0 = 0 := by simp [f, hinge, neg_nonpos.mpr pos.le]
  have bound (s : Nat) (hs : s ≤ start) (i : Nat) (hi : i ∈ Ioc s (s+M)) : v i ≤ start+M := by
    obtain ⟨lo, up⟩ := mem_Ioc.mp hi
    exact (Nat.factorization_lt p (by omega : i ≠ 0)).le.trans (by omega)
  change ((intervalList M 0).map (fun i => f (v i))).sum ≤
    ((intervalList M start).map (fun i => f (v i))).sum
  rw [loss_range, loss_range, weighted_levels _ v _ f zero (bound 0 (Nat.zero_le start)),
    weighted_levels _ v _ f zero (bound start le_rfl), zero_add]
  apply sum_le_sum
  intro j _
  have inc : 0 ≤ f (j+1) - f j := by
    have le := Int.mul_le_mul_of_nonneg_right
      (Int.ofNat_le.mpr (Nat.le_succ j)) (Int.natCast_nonneg w)
    exact sub_nonneg.mpr (max_le_max_right _ (sub_le_sub_right le D))
  exact Int.mul_le_mul_of_nonneg_right
    (Int.ofNat_le.mpr (intervalCapacity start M p pp (j+1))) inc

/-- Every prime-power level has at least as many representatives in the
translated interval as in the initial interval, so the site losses increase. -/
theorem site_loss_transfer (M start : Nat) (D : Int) (ps : List Nat) (z : Nat → Nat)
    (pos : 0 < D) (pr : ∀ p ∈ ps, Nat.Prime p) :
    ((List.range' 1 M).map (fun i => totalPrice ps z i - siteCap D ps z i)).sum ≤
      ((intervalList M start).map (fun i => totalPrice ps z i - siteCap D ps z i)).sum := by
  induction ps with
  | nil => simp [totalPrice, siteCap]
  | cons p ps ih =>
    have split (i : Nat) :
        totalPrice (p :: ps) z i - siteCap D (p :: ps) z i =
          hinge D ((i.factorization p : Int) * z p) + (totalPrice ps z i - siteCap D ps z i) := by
      simp only [totalPrice, siteCap, List.map_cons, List.sum_cons, hinge]
      omega
    simp only [split, List.sum_map_add]
    exact add_le_add (one_loss M start D p (z p) pos (pr p (by simp)))
      (ih (fun q hq => pr q (by simp [hq])))

end Erdos708.IntegralBound

/-! ## Capped Gap -/

namespace Erdos708.IntegralBound

/-- Interval comparison with each prime's contribution capped separately.
The excess from the removed parts transfers by prime-power divisibility. -/
def CappedGap : Prop :=
  ∀ (M start : Nat) (D : Int) (ps : List Nat) (z : Nat → Nat),
    2401 ≤ M → 0 < D → ps.Nodup → (∀ p ∈ ps, Nat.Prime p) →
    (∀ p ∈ ps, p ≤ M) → (∀ p ∈ ps, (z p : Int) ≤ D) →
    2 * ((List.range' 1 M).map (fun i => max (siteCap D ps z i - 2*D) 0)).sum +
      ((intervalList M start).map (siteWeight D ps z)).sum ≤
      2 * ((intervalList M start).map (fun i => hinge D (siteCap D ps z i))).sum

/-- Any truncation leaves at least D in the capped sum. -/
private theorem cap_floor (D : Int) (ps : List Nat) (z : Nat → Nat) (i : Nat)
    (pos : 0 < D) :
    0 ≤ siteCap D ps z i ∧ siteCap D ps z i ≤ totalPrice ps z i ∧
      (siteCap D ps z i = totalPrice ps z i ∨ D ≤ siteCap D ps z i) := by
  induction ps with
  | nil => simp [siteCap, totalPrice]
  | cons p ps ih =>
    have nn := Int.mul_nonneg (Int.natCast_nonneg (i.factorization p)) (Int.natCast_nonneg (z p))
    simp only [siteCap, totalPrice, List.map_cons, List.sum_cons] at ih ⊢
    omega

/-- Both sides of the uncapped comparison differ from their capped
versions by exactly the corresponding sum of the removed prices. -/
private theorem cap_identities (xs : List Nat) (D : Int) (ps : List Nat)
    (z : Nat → Nat) (pos : 0 < D) :
    (xs.map (fun i => hinge D (totalPrice ps z i))).sum =
      (xs.map (fun i => hinge D (siteCap D ps z i))).sum +
      (xs.map (fun i => totalPrice ps z i - siteCap D ps z i)).sum ∧
    (xs.map (fun i => max (totalPrice ps z i - 2*D) 0)).sum +
      (xs.map (priceGap D ps z)).sum =
      (xs.map (fun i => max (siteCap D ps z i - 2*D) 0)).sum +
      (xs.map (fun i => totalPrice ps z i - siteCap D ps z i)).sum := by
  induction xs with
  | nil => simp
  | cons i xs ih =>
    have h := cap_floor D ps z i pos
    have target : hinge D (totalPrice ps z i) =
        hinge D (siteCap D ps z i) + (totalPrice ps z i - siteCap D ps z i) := by
      unfold hinge
      omega
    have source : max (totalPrice ps z i - 2*D) 0 + priceGap D ps z i =
        max (siteCap D ps z i - 2*D) 0 + (totalPrice ps z i - siteCap D ps z i) := by
      unfold priceGap siteWeight capped hinge
      omega
    simp only [List.map_cons, List.sum_cons]
    omega

/-- The transfer of the removed prices restores the full comparison. -/
theorem shifted_of_capped (gap : CappedGap) : ShiftedGap := by
  intro M start D ps z big pos nd pr pm zp
  have source := (cap_identities (List.range' 1 M) D ps z pos).2
  have target := (cap_identities (intervalList M start) D ps z pos).1
  have loss := site_loss_transfer M start D ps z pos pr
  have cmp := gap M start D ps z big pos nd pr pm zp
  omega

#print axioms shifted_of_capped
end Erdos708.IntegralBound

/-! ## Clear Residuals -/

namespace Erdos708.IntegralBound

/-! The common denominator may be enlarged by any natural factor. In
particular, a single choice makes every residual divisible by the corresponding
valuation, without changing the underlying prices. -/

theorem scale_hinge (D t : Int) (L : Nat) :
    hinge (↑L*D) (↑L*t) = (↑L : Int) * hinge D t := by
  unfold hinge
  rw [mul_max_of_nonneg _ _ (Int.natCast_nonneg L), mul_zero, mul_sub]

theorem scale_capped (D t : Int) (L : Nat) :
    capped (↑L*D) (↑L*t) = (↑L : Int) * capped D t := by
  unfold capped
  rw [scale_hinge, mul_min_of_nonneg _ _ (Int.natCast_nonneg L)]

theorem scale_total (ps : List Nat) (z : Nat → Nat) (i L : Nat) :
    totalPrice ps (fun p => L*z p) i = (↑L : Int) * totalPrice ps z i := by
  unfold totalPrice
  rw [← List.sum_map_mul_left]
  apply congrArg List.sum
  apply List.map_congr_left
  intro p _
  rw [Nat.cast_mul, Int.mul_left_comm]

theorem scale_siteCap (D : Int) (ps : List Nat) (z : Nat → Nat) (i L : Nat) :
    siteCap (↑L*D) ps (fun p => L*z p) i = (↑L : Int) * siteCap D ps z i := by
  unfold siteCap
  rw [← List.sum_map_mul_left]
  apply congrArg List.sum
  apply List.map_congr_left
  intro p _
  rw [Nat.cast_mul, Int.mul_left_comm, mul_min_of_nonneg _ _ (Int.natCast_nonneg L)]

theorem scale_siteWeight (D : Int) (ps : List Nat) (z : Nat → Nat) (i L : Nat) :
    siteWeight (↑L*D) ps (fun p => L*z p) i = (↑L : Int) * siteWeight D ps z i := by
  unfold siteWeight
  rw [scale_siteCap, scale_capped]

private theorem scale_list_max (xs ys : List Int) (hx : xs ≠ []) (hy : ys ≠ []) (L : Nat)
    (eq : ys = xs.map (fun x => (L : Int) * x)) : ys.max hy = (L : Int) * xs.max hx := by
  subst ys
  apply le_antisymm
  · apply (List.max_le_iff _).mpr
    intro y h
    obtain ⟨x, hmem, rfl⟩ := List.mem_map.mp h
    exact Int.mul_le_mul_of_nonneg_left (List.le_max_of_mem hmem) (Int.natCast_nonneg L)
  · exact List.le_max_of_mem (List.mem_map_of_mem (List.max_mem hx))

theorem scale_deltaMax (M : Nat) (D : Int) (ps : List Nat) (z : Nat → Nat) (q L : Nat) :
    deltaMax M (↑L*D) ps (fun p => L*z p) q = (↑L : Int) * deltaMax M D ps z q := by
  unfold deltaMax
  apply scale_list_max
  simp only [List.map_cons, List.map_map, Function.comp_def, mul_zero]
  apply congrArg (List.cons (0 : Int))
  exact List.map_congr_left fun i _ => scale_siteWeight D ps z i L

theorem scale_stockTerm (M : Nat) (D : Int) (z : Nat → Nat) (q p j L : Nat) :
    stockTerm M (↑L*D) (fun p => L*z p) q p j = (↑L : Int) * stockTerm M D z q p j := by
  unfold stockTerm
  split
  · split
    · rw [Nat.cast_mul, Int.mul_left_comm, scale_capped]
    · rw [mul_zero]
  · split
    · rw [Nat.cast_mul, Nat.cast_mul, Int.mul_left_comm (j : Int), scale_hinge,
        mul_min_of_nonneg _ _ (Int.natCast_nonneg L), mul_sub]
    · rw [mul_zero]

theorem scale_stockSum (M : Nat) (D : Int) (ps : List Nat) (z : Nat → Nat) (q L : Nat) :
    stockSum M (↑L*D) ps (fun p => L*z p) q = (↑L : Int) * stockSum M D ps z q := by
  unfold stockSum stockBase
  rw [← List.sum_map_mul_left]
  apply congrArg List.sum
  apply List.map_congr_left
  intro p _
  rw [← List.sum_map_mul_left]
  apply congrArg List.sum
  exact List.map_congr_left fun j _ => scale_stockTerm M D z q p j L

theorem scale_residual (M : Nat) (D : Int) (ps : List Nat) (z : Nat → Nat) (q L : Nat) :
    residual (↑L * D) (ledgerEntry M (↑L * D) ps (fun p => L * z p) q) =
      (↑L : Int) * residual D (ledgerEntry M D ps z q) := by
  simp only [residual, fee, ledgerEntry, scale_stockSum, scale_deltaMax, Nat.cast_mul]
  rw [mul_max_of_nonneg _ _ (Int.natCast_nonneg L), mul_zero, mul_sub, mul_sub, mul_sub]

/-- The product of the positive valuations clears all residual charges at once. -/
theorem clear_residuals (M T : Nat) (D : Int) (ps : List Nat) (z : Nat → Nat)
    (ep : ∀ p ∈ ps, 0 < T.factorization p) :
    ∃ L : Nat, 0 < L ∧ ∀ p ∈ ps, T.factorization p ∣
      (residual (↑L * D) (ledgerEntry M (↑L * D) ps (fun p => L * z p) p)).toNat := by
  let L := (ps.map (fun p => T.factorization p)).prod
  refine ⟨L, List.prod_pos ?_, ?_⟩
  · intro a ha
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha
    exact ep p hp
  · intro p hp
    have hd : T.factorization p ∣ L := List.dvd_prod (List.mem_map_of_mem hp)
    have nn : 0 ≤ residual D (ledgerEntry M D ps z p) := le_max_right _ _
    rw [scale_residual, Int.toNat_mul (Int.natCast_nonneg L) nn, Int.toNat_natCast]
    exact hd.trans (Nat.dvd_mul_right _ _)

end Erdos708.IntegralBound

/-! ## Scaled Vertex -/

/-! Separating the valuation LP from all cofactor and ledger bookkeeping. -/
namespace Erdos708.IntegralBound

/-- Common integer scale for the primal vertex and the dual prices.
The basis is specified by prime labels. No divisibility of residuals is required. -/
structure ScaledVertex (T : Nat) (I ps : List Nat) where
  D : Int
  pos : 0 < D
  z : Nat → Nat
  zp : ∀ p ∈ ps, (z p : Int) ≤ D
  x : Nat → Int
  box : ∀ i ∈ I, 0 ≤ x i ∧ x i ≤ D
  primal : ∀ p ∈ ps, D * (T.factorization p : Int) ≤
    (I.map (fun i => x i * (valuation p i : Int))).sum
  bs : List Nat
  sub : bs.Sublist ps
  rank : bs.length = (fractional D I x).length
  tight : ∀ p ∈ bs, (I.map (fun i => x i * (valuation p i : Int))).sum =
    D * (T.factorization p : Int)
  active : ∀ p ∈ bs, ∃ i ∈ fractional D I x, 0 < valuation p i
  slack : ∀ i ∈ fractional D I x, totalPrice ps z i ≤ D
  dual : (I.map x).sum = totalPrice ps z T -
    (I.map (fun i => hinge D (totalPrice ps z i))).sum

def ScaledVertexExistence : Prop :=
  ∀ (M start T : Nat), 2401 ≤ M → 0 < T →
    T ∣ product (intervalList M start) →
    Nonempty (ScaledVertex T (intervalList M start) (primesOf T))

private theorem mul_sum (I : List Nat) (x : Nat → Int) (b : Int) :
    (I.map (fun i => b * x i)).sum = b * (I.map x).sum := by
  induction I with
  | nil => simp
  | cons i I ih => simp only [List.map_cons, List.sum_cons, ih, mul_add]

private theorem scale_val_sum (I : List Nat) (x : Nat → Int) (p : Nat) (b : Int) :
    (I.map (fun i => b * x i * (valuation p i : Int))).sum =
    b * (I.map (fun i => x i * (valuation p i : Int))).sum := by
  simp only [mul_assoc]
  exact mul_sum _ _ _

private theorem scale_fractional (D : Int) (I : List Nat) (x : Nat → Int)
    (b : Int) (pos : 0 < b) :
    fractional (b * D) I (fun i => b * x i) = fractional D I x := by
  unfold fractional
  apply List.filter_congr
  intro i _
  simp only [mul_pos_iff_of_pos_left pos, mul_lt_mul_iff_right₀ pos]

theorem ScaledVertex.clear {T : Nat} {I ps : List Nat} (a : ScaledVertex T I ps)
    (M : Nat) (ep : ∀ p ∈ ps, 0 < T.factorization p) : Nonempty (LPData M T I ps) := by
  obtain ⟨L,hL,hc⟩ := clear_residuals M T a.D ps a.z ep
  have hl : 0 < (L : Int) := by omega
  have fract := scale_fractional a.D I a.x L hl
  let z := fun p => L * a.z p
  refine ⟨{ D := L * a.D, pos := mul_pos hl a.pos, z := z, zp := ?_, cleared := hc
            x := fun i => L * a.x i, box := ?_, primal := ?_
            bs := a.bs.map (ledgerEntry M (L*a.D) ps z)
            sub := a.sub.map _, rank := ?_, tight := ?_, active := ?_, slack := ?_
            dual := ?_ }⟩
  · intro p hp
    rw [show z p = L * a.z p by rfl, Int.natCast_mul]
    exact mul_le_mul_of_nonneg_left (a.zp p hp) hl.le
  · intro i hi
    exact ⟨mul_nonneg hl.le (a.box i hi).1, mul_le_mul_of_nonneg_left (a.box i hi).2 hl.le⟩
  · intro p hp
    rw [scale_val_sum, mul_assoc]
    exact mul_le_mul_of_nonneg_left (a.primal p hp) hl.le
  · rw [List.length_map, fract, a.rank]
  · intro e he
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp he
    simp only [ledgerEntry, mul_sum, a.tight p hp, mul_assoc]
  · intro e he
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp he
    rw [fract]
    exact a.active p hp
  · rw [fract]
    intro i hi
    rw [show totalPrice ps z i = L * totalPrice ps a.z i from scale_total _ _ _ _]
    exact mul_le_mul_of_nonneg_left (a.slack i hi) hl.le
  · simp only [z, scale_total, scale_hinge, mul_sum, a.dual, mul_sub]

theorem vertex_of_scaled (h : ScaledVertexExistence) : VertexExistence := by
  intro M start T big pos hd
  obtain ⟨a⟩ := h M start T big pos hd
  apply a.clear M
  intro p hp
  rw [primesOf, Finset.mem_toList] at hp
  rw [← Nat.support_factorization] at hp
  exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp)

#print axioms vertex_of_scaled
end Erdos708.IntegralBound

/-! ## Strict Bound -/

/-!
The at-most version of the Erdős–Surányi interval product problem.
The reduction takes three hypotheses. StrictResult supplies all three proofs.
-/
namespace Erdos708.IntegralBound
open Finset

def coverSizes (A : Finset Nat) (M start : Nat) : Set Nat :=
  {k | ∃ B : Finset Nat, B ⊆ Ioc start (start+M) ∧ B.card = k ∧
    (∏ a ∈ A, a) ∣ (∏ b ∈ B, b)}

noncomputable def tau (A : Finset Nat) (M start : Nat) : Nat :=
  sInf (coverSizes A M start)

/-- The maximum size parameter is exactly max A. -/
def gValues (n : Nat) : Set Nat :=
  {k | ∃ (A : Finset Nat) (M start : Nat), A.card = n ∧ M ∈ A ∧
    (∀ a ∈ A, 2 ≤ a ∧ a ≤ M) ∧ tau A M start = k}

noncomputable def g (n : Nat) : Nat := sSup (gValues n)

/-- The minimum is attained. In particular it never uses the default
natural-number infimum of the empty set on a valid instance. -/
theorem tau_attained (A : Finset Nat) (M start : Nat)
    (bound : ∀ a ∈ A, 2 ≤ a ∧ a ≤ M) : tau A M start ∈ coverSizes A M start := by
  apply Nat.sInf_mem
  exact ⟨_, Ioc start (start+M), Subset.rfl, rfl, full_supply_finset A M start bound⟩

theorem positive_cover_of_claim (claim : IntervalClaim) (A : Finset Nat) (M start : Nat)
    (hn : 0 < A.card) (bound : ∀ a ∈ A, 2 ≤ a ∧ a ≤ M) :
    ∃ B : Finset Nat, B ⊆ Ioc start (start+M) ∧ B.card < 2*A.card ∧
      (∏ a ∈ A, a) ∣ (∏ b ∈ B, b) := by
  have h := claim A.toList M start (nodup_toList A) (by simpa using hn)
    (fun a ha => bound a (mem_toList.mp ha))
  have eq := list_product_eq A.toList (nodup_toList A)
  rw [toList_toFinset] at eq
  rw [← eq, length_toList] at h
  obtain ⟨B, sub, card, div⟩ := (list_finset_cover_iff A.card M start _ hn).mp h
  exact ⟨B, sub, by omega, div⟩

/-- The upper bound is proved on the entire set of attainable minima
before taking its supremum, so boundedness is a conclusion. -/
theorem g_bound_of_claim (claim : IntervalClaim) (n : Nat) (hn : 0 < n) :
    BddAbove (gValues n) ∧ g n < 2*n := by
  have upper : 2*n-1 ∈ upperBounds (gValues n) := by
    rintro k ⟨A,M,start,card,_,bound,rfl⟩
    obtain ⟨B,sub,size,div⟩ := positive_cover_of_claim claim A M start (by omega) bound
    exact le_trans (Nat.sInf_le (s := coverSizes A M start) (m := B.card)
      ⟨B,sub,rfl,div⟩) (by omega)
  exact ⟨⟨_,upper⟩, lt_of_le_of_lt (csSup_le' upper) (by omega)⟩

theorem interval_from_three (base : NarrowBaseResidue) (lp : ScaledVertexExistence)
    (gap : CappedGap) : IntervalClaim :=
  interval_from_vertex_gap base (vertex_of_scaled lp) (shifted_of_capped gap)

theorem g_lt_two_mul (base : NarrowBaseResidue) (lp : ScaledVertexExistence)
    (gap : CappedGap) (n : Nat) (hn : 0 < n) : g n < 2*n :=
  (g_bound_of_claim (interval_from_three base lp gap) n hn).2

/-- Reflection handles an all-negative interval. If zero is available,
a singleton suffices. -/
theorem signed_cover_of_claim (claim : IntervalClaim) (A : Finset Nat)
    (M : Nat) (s : Int) (hn : 0 < A.card) (bound : ∀ a ∈ A, 2 ≤ a ∧ a ≤ M) :
    ∃ B : Finset Int, B ⊆ Ioc s (s+M) ∧ B.card < 2*A.card ∧
      (↑(∏ a ∈ A, a) : Int) ∣ (∏ b ∈ B, b) := by
  by_cases hz : 0 ∈ Ioc s (s+M)
  · exact ⟨{0}, singleton_subset_iff.mpr hz, by simp; omega, by simp⟩
  rw [mem_Ioc] at hz
  by_cases hs : 0 ≤ s
  · obtain ⟨B,sub,card,div⟩ := positive_cover_of_claim claim A M s.toNat hn bound
    refine ⟨B.image (fun b : Nat => (b : Int)), ?_, lt_of_le_of_lt card_image_le card, ?_⟩
    · intro y hy
      obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
      have := mem_Ioc.mp (sub hb)
      rw [mem_Ioc]
      omega
    · rw [prod_image (by intro x _ y _ h; simpa using h : Set.InjOn (fun b : Nat => (b : Int)) ↑B)]
      simpa only [Nat.cast_prod] using Int.natCast_dvd_natCast.mpr div
  · obtain ⟨B,sub,card,div⟩ := positive_cover_of_claim claim A M (-s-M-1).toNat hn bound
    refine ⟨B.image (fun b : Nat => -(b : Int)), ?_, lt_of_le_of_lt card_image_le card, ?_⟩
    · intro y hy
      obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
      have := mem_Ioc.mp (sub hb)
      rw [mem_Ioc]
      omega
    · rw [prod_image (by intro x _ y _ h; simpa using h : Set.InjOn (fun b : Nat => -(b : Int)) ↑B)]
      have he : (fun b : Nat => -(b : Int)) = (fun b : Nat => (-1 : Int) * b) := by
        funext b
        simp
      rw [he, prod_mul_distrib]
      apply dvd_mul_of_dvd_right
      simpa only [Nat.cast_prod] using Int.natCast_dvd_natCast.mpr div

#check g_lt_two_mul
#print axioms tau_attained
#print axioms signed_cover_of_claim
#print axioms g_lt_two_mul
end Erdos708.IntegralBound
