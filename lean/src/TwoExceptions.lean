import RowBasics

namespace Erdos708.IntegralBound

/-- Two exponent-two occurrences may leave a cofactor of size at most four.
The two prices and the small-base estimates pay for this remainder. -/
theorem pair_cost (M D : Nat) (z c E : Nat → Nat) (p q : Nat) (s : List Nat)
    (hm : 2401 ≤ M) (h : ∀ r ∈ p::q::s, FactorOK M D z c E r)
    (hp : p^2 ≤ M) (hq : q^2 ≤ M) (ep : E p = 2) (eq : E q = 2)
    (sz : product s ≤ 4)
    (cap : ∀ r ∈ p::q::s, E r * c r ≤ 2*D - ((p::q::s).map z).sum) :
    ((p::q::s).map c).sum ≤ 2*D - ((p::q::s).map z).sum := by
  simp only [List.forall_mem_cons, List.map_cons, List.sum_cons] at h cap ⊢
  have pp := h.1
  have pq := h.2.1
  have hs := h.2.2
  have ht := short_cost s _ hm hs cap.2.2 (by omega)
  obtain ⟨cp,cq,_⟩ := cap
  rw [ep] at cp
  rw [eq] at cq
  by_cases a : c p = 0
  · omega
  by_cases b : c q = 0
  · omega
  by_cases zc : (s.map c).sum = 0
  · omega
  have zp := pp.price_bound hp (by omega)
  have zq := pq.price_bound hq (by omega)
  have fp := pp.fee
  have fq := pq.fee
  rw [ep] at fp
  rw [eq] at fq
  rcases tiny_shape s (fun r hr => (hs r hr).parity) sz with rfl|rfl|rfl|rfl
  · simp at zc
  · simp at zc ⊢
    have := price2 (hs 2 (by simp)) hm (by omega)
    omega
  · simp at zc ⊢
    have := price3 (hs 3 (by simp)) hm (by omega)
    omega
  · simp at zc ⊢
    have := price2 (hs 2 (by simp)) hm (by omega)
    omega

end Erdos708.IntegralBound
