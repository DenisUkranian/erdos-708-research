import RowAccounting
import RowBound

/-! Connect the prime ledger to Lemma 9. Here c p is the scaled share
per occurrence. Cofactor tests allow repeated factors. -/
namespace Erdos708.IntegralBound

structure LedgerBounds (M : Nat) (D : Int) (ps : List Entry)
    (z c E : Nat → Nat) : Prop where
  prices : ∀ e ∈ ps, e.z = (z e.p : Int)
  share : ∀ e ∈ ps, (↑(E e.p * c e.p) : Int) = residual D e
  pure : ∀ e ∈ ps, ∀ j : Nat, 2 ≤ j → e.p ^ j ≤ M →
    capped D (↑j * e.z) ≤ e.stock
  cofactor : ∀ e ∈ ps, ∀ ys : List Nat, ys ⊆ ps.map Entry.p → e.p * product ys ≤ M →
    ∃ V : Int, (e.stock ≥ (↑(ys.map z).sum : Int) - V ∨ e.stock ≥ fee D e) ∧
      e.delta ≥ capped D V

private theorem pos_residual_cap (D j : Int) (e : Entry)
    (he : good D e) (hr : 0 < residual D e) (hs : capped D (j * e.z) ≤ e.stock) :
    residual D e + j * e.z + e.z ≤ 2 * D := by
  unfold good at he
  unfold residual fee at hr ⊢
  unfold capped hinge at hs
  omega

theorem ledger_factor {M : Nat} {D : Int} {ps : List Entry} {z c E : Nat → Nat}
    (big : 2401 ≤ M) (h : LedgerBounds M D ps z c E)
    (e : Entry) (he : e ∈ ps) (hg : good D e)
    (parity : 2 ≤ e.p ∧ (e.p = 2 ∨ e.p % 2 = 1))
    (expo : M^19 < E e.p ^ 40 * e.p ^ 38) : FactorOK M D.toNat z c E e.p := by
  have hz := h.prices e he
  have hc := h.share e he
  have ep : 0 < E e.p := by
    by_cases h0 : E e.p = 0
    · simp [h0] at expo
    · omega
  have cap (j : Nat) (hj : 2 ≤ j) (hm : e.p ^ j ≤ M) (pos : 0 < c e.p) :
      residual D e + (j : Int) * e.z + e.z ≤ 2 * D := by
    have hp := Nat.mul_pos ep pos
    exact pos_residual_cap D j e hg (by omega) (h.pure e he j hj hm)
  refine ⟨parity, expo, ?_, ?_, ?_, ?_⟩
  · unfold good at hg
    unfold residual fee at hc
    omega
  · intro hm pos
    have hb := cap 2 (by decide) hm pos
    omega
  · intro eq pos
    have hb := cap 11 (by decide) (by rw [eq]; exact Nat.le_trans (by decide) big) pos
    omega
  · intro eq pos
    have hb := cap 7 (by decide) (by rw [eq]; exact Nat.le_trans (by decide) big) pos
    omega

theorem priced_admissible {M : Nat} {D : Int} {ps : List Entry} {z c E : Nat → Nat}
    (big : 2401 ≤ M) (pos : 0 < D) (h : LedgerBounds M D ps z c E)
    (hg : ∀ e ∈ ps, good D e)
    (parity : ∀ e ∈ ps, 2 ≤ e.p ∧ (e.p = 2 ∨ e.p % 2 = 1))
    (expo : ∀ e ∈ ps, M^19 < E e.p ^ 40 * e.p ^ 38)
    (xs : List Nat) (sub : xs ⊆ ps.map Entry.p) (size : product xs ≤ M) :
    admissible D (pricedRow z c xs) := by
  have ok : ∀ p ∈ xs, FactorOK M D.toNat z c E p := by
    intro p hp
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp (sub hp)
    exact ledger_factor big h e he (hg e he) (parity e he) (expo e he)
  have test : Tests M D.toNat z c E xs := by
    intro p hp ys hy hm
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp (sub hp)
    obtain ⟨V,hs,hd⟩ := h.cofactor e he ys (fun _ hq => sub (hy hq)) hm
    have ht := residual_test D _ V e (hg e he) hs hd
    have hc := h.share e he
    have hz := h.prices e he
    omega
  have hb := row_cost M D.toNat z c E xs big ok size test
  simp only [admissible, pricedRow]
  omega

#print axioms ledger_factor
#print axioms priced_admissible
end Erdos708.IntegralBound
