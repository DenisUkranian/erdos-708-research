import Mathlib.Tactic

/-! A bounded program with rational coefficients attains its minimum at
a rational vertex. Only the finitely many possible sets of tight rows
are used, so no compactness argument over the reals is needed. -/
namespace Erdos708.IntegralBound
namespace VertexProof
open Finset

variable {ι κ : Type} [Fintype ι] [Fintype κ]

def value (r x : κ → ℚ) : ℚ := ∑ j, r j * x j

def active (A : ι → κ → ℚ) (b : ι → ℚ) (x : κ → ℚ) : Finset ι :=
  univ.filter fun i => b i = value (A i) x

def feasible (A : ι → κ → ℚ) (b : ι → ℚ) (x : κ → ℚ) :=
  ∀ i, b i ≤ value (A i) x

def uniqueDir (A : ι → κ → ℚ) (b : ι → ℚ) (x : κ → ℚ) :=
  ∀ y : κ → ℚ, (∀ i, b i = value (A i) x → value (A i) y = 0) → y = 0

theorem active_iff (A : ι → κ → ℚ) (b : ι → ℚ) (x : κ → ℚ) (i : ι) :
    i ∈ active A b x ↔ b i = value (A i) x := by
  simp [active]

theorem value_move (r x y : κ → ℚ) (t : ℚ) :
    value r (fun j => x j + t*y j) = value r x + t*value r y := by
  unfold value
  rw [mul_sum, ← sum_add_distrib]
  exact sum_congr rfl (fun j _ => by ring)

theorem value_neg (r y : κ → ℚ) : value r (-y) = -value r y := by
  simp [value, sum_neg_distrib]

theorem value_sub (r x y : κ → ℚ) : value r (x-y) = value r x - value r y := by
  simp [value, mul_sub, sum_sub_distrib]

/-- Every nonzero ray eventually exits the unit box. -/
theorem declining_row (A : ι → κ → ℚ) (b : ι → ℚ)
    (box : ∀ x, feasible A b x → ∀ j, 0 ≤ x j ∧ x j ≤ 1)
    (x y : κ → ℚ) (hx : feasible A b x) (hy : y ≠ 0) :
    ∃ i, value (A i) y < 0 := by
  by_contra! h
  have along (t : ℚ) (ht : 0 ≤ t) : feasible A b (fun j => x j + t*y j) := by
    intro i
    rw [value_move]
    exact (hx i).trans (le_add_of_nonneg_right (mul_nonneg ht (h i)))
  have hne : ∃ j, y j ≠ 0 := by
    by_contra! hall
    exact hy (funext hall)
  obtain ⟨j,hj⟩ := hne
  have h0 := box x hx j
  rcases lt_or_gt_of_ne hj with hn | hp
  · have h' := (box _ (along (-2 / y j) (div_nonneg_of_nonpos (by norm_num) hn.le)) j).1
    rw [div_mul_cancel₀ _ hj] at h'
    linarith
  · have h' := (box _ (along (2 / y j) (div_nonneg (by norm_num) hp.le)) j).2
    rw [div_mul_cancel₀ _ hj] at h'
    linarith

/-- A direction compatible with the tight rows reaches a new constraint
after a strictly positive rational step. -/
theorem boundary_step (A : ι → κ → ℚ) (b : ι → ℚ)
    (box : ∀ x, feasible A b x → ∀ j, 0 ≤ x j ∧ x j ≤ 1)
    (x y : κ → ℚ) (hx : feasible A b x) (hy : y ≠ 0)
    (ok : ∀ i, b i = value (A i) x → 0 ≤ value (A i) y) :
    ∃ t : ℚ, 0 < t ∧ feasible A b (fun j => x j + t*y j) ∧
      ∃ i, b i = value (A i) (fun j => x j + t*y j) ∧ b i ≠ value (A i) x := by
  let rows := univ.filter (fun i => value (A i) y < 0)
  have ne : rows.Nonempty := by
    obtain ⟨i, hi⟩ := declining_row A b box x y hx hy
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  let step := fun i => (value (A i) x - b i) / (-value (A i) y)
  obtain ⟨r,hr,hmin⟩ := exists_min_image rows step ne
  have neg := (mem_filter.mp hr).2
  have gap : b r < value (A r) x := lt_of_le_of_ne (hx r)
    (fun eq => (not_le.mpr neg) (ok r eq))
  have pos : 0 < step r := div_pos (sub_pos.mpr gap) (neg_pos.mpr neg)
  refine ⟨step r,pos,?_,r,?_,gap.ne⟩
  · intro i
    rw [value_move]
    by_cases hn : value (A i) y < 0
    · have le := hmin i (mem_filter.mpr ⟨mem_univ _, hn⟩)
      have hmul : step r * (-value (A i) y) ≤ value (A i) x - b i :=
        (le_div_iff₀ (neg_pos.mpr hn)).mp le
      linarith
    · exact (hx i).trans (le_add_of_nonneg_right (mul_nonneg pos.le (le_of_not_gt hn)))
  · rw [value_move]
    have eq : step r * (-value (A r) y) = value (A r) x - b r :=
      div_mul_cancel₀ _ (neg_pos.mpr neg).ne'
    linarith

/-- Every feasible point admits a vertex at no greater cost.
We maximize the number of tight constraints among such points. -/
theorem dominate (A : ι → κ → ℚ) (b : ι → ℚ) (c : κ → ℚ)
    (box : ∀ x, feasible A b x → ∀ j, 0 ≤ x j ∧ x j ≤ 1)
    (u : κ → ℚ) (hu : feasible A b u) :
    ∃ x, feasible A b x ∧ uniqueDir A b x ∧ value c x ≤ value c u := by
  classical
  let options := (univ : Finset (Finset ι)).filter
    (fun s => ∃ x, feasible A b x ∧ value c x ≤ value c u ∧ active A b x = s)
  have ne : options.Nonempty :=
    ⟨active A b u, mem_filter.mpr ⟨mem_univ _,u,hu,le_rfl,rfl⟩⟩
  obtain ⟨s,hs,hmax⟩ := exists_max_image options Finset.card ne
  obtain ⟨x,hx,cx,rfl⟩ := (mem_filter.mp hs).2
  refine ⟨x,hx,?_,cx⟩
  have impossible (v : κ → ℚ) (hv : v ≠ 0)
      (flat : ∀ i, b i = value (A i) x → value (A i) v = 0)
      (cost : value c v ≤ 0) : False := by
    obtain ⟨t,ht,feas,r,tight,loose⟩ := boundary_step A b box x v hx hv
      (fun i hi => (flat i hi).ge)
    let z := fun j => x j + t*v j
    have better : active A b z ∈ options := by
      have hcost : value c z ≤ value c u := by
        unfold z
        rw [value_move]
        exact (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos ht.le cost)).trans cx
      exact mem_filter.mpr ⟨mem_univ _, z, feas, hcost, rfl⟩
    have sub : active A b x ⊆ active A b z := by
      intro i hi
      rw [active_iff] at hi ⊢
      unfold z
      rw [value_move, flat i hi, mul_zero, add_zero, hi]
    have proper : active A b x ⊂ active A b z :=
      (ssubset_iff_of_subset sub).mpr
        ⟨r, (active_iff A b z r).mpr tight, fun h => loose ((active_iff _ _ _ _).mp h)⟩
    exact (not_lt.mpr (hmax _ better)) (card_lt_card proper)
  intro y hy
  by_contra hne
  rcases le_total (value c y) 0 with h | h
  · exact impossible y hne hy h
  · exact impossible (-y) (neg_ne_zero.mpr hne)
      (fun i hi => by rw [value_neg, hy i hi, neg_zero]) (by rw [value_neg]; exact neg_nonpos.mpr h)

/-- A vertex is uniquely determined by the set of its tight row labels. -/
theorem vertex_eq (A : ι → κ → ℚ) (b : ι → ℚ) {x x' : κ → ℚ}
    (vertex : uniqueDir A b x) (same : active A b x = active A b x') : x = x' := by
  refine sub_eq_zero.mp (vertex (x-x') ?_)
  intro i hi
  have hm : i ∈ active A b x' := same ▸ (active_iff _ _ _ _).mpr hi
  have hi' := (active_iff _ _ _ _).mp hm
  rw [value_sub, ← hi, ← hi', sub_self]

end VertexProof

open Finset VertexProof

/-- A rational minimum on a nonempty bounded feasible polytope, with
trivial nullspace for the tight rows and no descending feasible direction. -/
theorem rational_vertex {ι κ : Type} [Fintype ι] [Fintype κ]
    (A : ι → κ → ℚ) (b : ι → ℚ) (c : κ → ℚ)
    (feas : ∃ x : κ → ℚ, ∀ i, b i ≤ ∑ j, A i j * x j)
    (box : ∀ x : κ → ℚ, (∀ i, b i ≤ ∑ j, A i j * x j) → ∀ j, 0 ≤ x j ∧ x j ≤ 1) :
    ∃ x : κ → ℚ, (∀ i, b i ≤ ∑ j, A i j * x j) ∧
      (∀ y : κ → ℚ, (∀ i, b i = ∑ j, A i j * x j → (∑ j, A i j * y j) = 0) → y = 0) ∧
      (∀ y : κ → ℚ, (∀ i, b i = ∑ j, A i j * x j → 0 ≤ ∑ j, A i j * y j) →
        0 ≤ ∑ j, c j * y j) := by
  classical
  let V := {x : κ → ℚ // feasible A b x ∧ uniqueDir A b x}
  let label := fun x : V => active A b x.val
  have inj : Function.Injective label :=
    fun x _ same => Subtype.ext (vertex_eq A b x.property.2 same)
  letI : Fintype V := Fintype.ofInjective label inj
  obtain ⟨u,hu⟩ := feas
  obtain ⟨x,hx,vx,_⟩ := dominate A b c box u hu
  have ne : (univ : Finset V).Nonempty := ⟨⟨x,hx,vx⟩, mem_univ _⟩
  obtain ⟨v,_,best⟩ := exists_min_image univ (fun w : V => value c w.val) ne
  refine ⟨v.val, v.property.1, v.property.2, ?_⟩
  intro y hy
  change 0 ≤ value c y
  by_contra! h
  have nonzero : y ≠ 0 := by
    intro hz
    simp [value, hz] at h
  obtain ⟨t,ht,step,_⟩ := boundary_step A b box v.val y v.property.1 nonzero hy
  obtain ⟨z,hz,vz,cost⟩ := dominate A b c box _ step
  have cmp : value c v.val ≤ value c z := best ⟨z,hz,vz⟩ (mem_univ _)
  rw [value_move] at cost
  exact (not_lt.mpr (cmp.trans cost)) (add_lt_of_neg_right _ (mul_neg_of_pos_of_neg ht h))

#print axioms rational_vertex
end Erdos708.IntegralBound
