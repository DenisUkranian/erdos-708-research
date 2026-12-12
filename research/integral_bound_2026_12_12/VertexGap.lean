import ExpensivePrime
import SourceExcess
import HighSurplus
import StockBudget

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

/-- Conditional reduction. Each of the three hypotheses still requires proof. -/
theorem interval_from_vertex_gap (base : NarrowBaseResidue)
    (vertex : VertexExistence) (gap : ShiftedGap) : IntervalClaim :=
  reduction_no_failure base (no_failure_of_vertex_gap vertex gap)

#check interval_from_vertex_gap
#print axioms gap_to_surplus
#print axioms no_failure_of_vertex_gap
#print axioms interval_from_vertex_gap
end Erdos708.IntegralBound
