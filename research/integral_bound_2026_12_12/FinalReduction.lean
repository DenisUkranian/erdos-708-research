import IntervalSupply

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

/-- Open construction problem on a minimal counterexample. This is a
hypothesis of reduction, not an axiom or a claimed theorem. -/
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
