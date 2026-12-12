import ClearResiduals
import VertexGap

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
