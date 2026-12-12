import VertexRank
import RationalScale

/-! A bounded rational solution for the valuation table produces every
field of the scaled vertex used by the integral estimate. -/
namespace Erdos708.IntegralBound

/-- Finite covering LP in table form. The null-direction condition expresses
that the primal point is a vertex after fixing all integral coordinates. -/
def TableSolution : Prop :=
  ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (V : ι → κ → ℕ) (d : ι → ℕ),
    (∀ p, d p ≤ ∑ i, V p i) →
    ∃ x : κ → ℚ, ∃ z : ι → ℚ,
    (∀ i, 0 ≤ x i ∧ x i ≤ 1) ∧
    (∀ p, 0 ≤ z p ∧ z p ≤ 1) ∧
    (∀ p, (d p : ℚ) ≤ ∑ i, x i * (V p i : ℚ)) ∧
    (∀ y : κ → ℚ, (∀ i, ¬ (0 < x i ∧ x i < 1) → y i = 0) →
      (∀ p, (∑ i, x i * (V p i : ℚ)) = (d p : ℚ) →
        (∑ i, y i * (V p i : ℚ)) = 0) → y = 0) ∧
    (∀ i, 0 < x i ∧ x i < 1 → (∑ p, (V p i : ℚ) * z p) ≤ 1) ∧
    (∑ i, x i) = (∑ p, (d p : ℚ) * z p) - ∑ i, max ((∑ p, (V p i : ℚ)*z p) - 1) 0

private theorem table_sum {xs : List Nat} (nd : xs.Nodup)
    (f : xs.toFinset → ℚ) (g : Nat → ℚ) (eq : ∀ i, g i.val = f i) :
    (xs.map g).sum = ∑ i, f i := by
  rw [← List.sum_toFinset _ nd, ← Finset.sum_coe_sort]
  exact Finset.sum_congr rfl (fun i _ => eq i)

/-- Divisibility by the interval product is precisely the required supply
inequality for each of the prime rows. -/
private theorem table_capacity (T : Nat) (I : List Nat) (ni : I.Nodup)
    (ip : ∀ i ∈ I, 0 < i) (tp : 0 < T) (hd : T ∣ product I) (p : Nat) :
    T.factorization p ≤ ∑ i : I.toFinset, valuation p i.val := by
  have nz : ∀ i ∈ I.toFinset, i ≠ 0 := fun i h => (ip i (List.mem_toFinset.mp h)).ne'
  rw [← list_product_eq I ni] at hd
  have hs := (Nat.factorization_le_iff_dvd tp.ne'
    ((Finset.prod_ne_zero_iff (f := fun i => i)).mpr nz)).mpr hd p
  rw [Nat.factorization_prod_apply (g := fun i => i) nz] at hs
  rw [Finset.sum_coe_sort]
  exact hs

private theorem scaled_vertex_of_table (h : TableSolution) (T : Nat) (I ps : List Nat)
    (ni : I.Nodup) (np : ps.Nodup) (ip : ∀ i ∈ I, 0 < i) (tp : 0 < T)
    (hd : T ∣ product I) : Nonempty (ScaledVertex T I ps) := by
  let V : ps.toFinset → I.toFinset → ℕ := fun p i => valuation p.val i.val
  let d : ps.toFinset → ℕ := fun p => T.factorization p.val
  obtain ⟨X,Z,bx,bz,pr,nu,sl,du⟩ := h V d (fun p => table_capacity T I ni ip tp hd p.val)
  let x := fun i => if hi : i ∈ I.toFinset then X ⟨i,hi⟩ else 0
  let z := fun p => if hp : p ∈ ps.toFinset then Z ⟨p,hp⟩ else 0
  have hx (i : I.toFinset) : x i.val = X i := dif_pos i.property
  have hz (p : ps.toFinset) : z p.val = Z p := dif_pos p.property
  have sumX (p : ps.toFinset) :
      (I.map (fun i => x i * (valuation p.val i : ℚ))).sum =
        ∑ i, X i * (V p i : ℚ) :=
    table_sum ni _ _ (fun i => by rw [hx])
  have sumZ (i : Nat) :
      rationalPrice ps z i = ∑ p : ps.toFinset, (valuation p.val i : ℚ) * Z p :=
    table_sum np _ _ (fun p => by rw [hz])
  obtain ⟨bs,sub,rank,tight,active⟩ := vertex_basis T I ps ni np x (by
    intro y supp ker
    have eq : (fun i : I.toFinset => y i.val) = 0 := by
      apply nu
      · intro i hi
        exact supp i.val (Or.inr (by rw [hx]; exact hi))
      · intro p ht
        rw [← table_sum ni _ (fun i => y i * (valuation p.val i : ℚ)) (fun _ => rfl)]
        exact ker p.val (List.mem_toFinset.mp p.property) (by rw [sumX]; exact ht)
    funext i
    by_cases hi : i ∈ I
    · exact congrFun eq ⟨i, List.mem_toFinset.mpr hi⟩
    · exact supp i (Or.inl hi))
  refine rational_scale T I ps x z bs ?_ ?_ ?_ sub rank tight active ?_ ?_
  · intro i hi
    simpa only [x, dif_pos (List.mem_toFinset.mpr hi)] using bx ⟨i,List.mem_toFinset.mpr hi⟩
  · intro p hp
    simpa only [z, dif_pos (List.mem_toFinset.mpr hp)] using bz ⟨p,List.mem_toFinset.mpr hp⟩
  · intro p hp
    let q : ps.toFinset := ⟨p,List.mem_toFinset.mpr hp⟩
    exact le_trans (pr q) (sumX q).symm.le
  · intro i hi hf
    let j : I.toFinset := ⟨i,List.mem_toFinset.mpr hi⟩
    rw [sumZ]
    exact sl j (by rw [← hx]; exact hf)
  · rw [table_sum ni X x hx, sumZ, table_sum ni
      (fun i => max ((∑ p, (V p i : ℚ) * Z p) - 1) 0) _ (fun i => by rw [sumZ])]
    exact du

theorem vertex_from_table (h : TableSolution) : ScaledVertexExistence := by
  intro M start T _ tp hd
  refine scaled_vertex_of_table h T _ _ (List.nodup_range' 1) (Finset.nodup_toList _) ?_ tp hd
  intro i hi
  have := List.mem_range'_1.mp hi
  omega

#print axioms vertex_from_table
end Erdos708.IntegralBound
