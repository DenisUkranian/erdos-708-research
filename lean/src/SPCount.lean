import SPGraph
import SPUnion
import SPBad

/-! Count each surviving edge in both orientations, and charge each loop to T. -/
namespace Erdos708.IntegralBound.SPGraph
open Finset

private theorem oriented_count (a b m : ℕ) (h : 2*m + a*a ≤ (a+b)*(a+b)) :
    6*m ≤ (a+b+b)^2 := by
  zify at h ⊢
  nlinarith [sq_nonneg ((a:ℤ)-b)]

private theorem retained (G : SPGraph) (U C : Finset ℕ)
    (ok : ∀ a ∈ C, a ∈ G.A ∧ G.p a ≠ G.q a ∧ G.p a ∈ U ∧ G.q a ∈ U ∧ G.p a ∈ G.T) :
    6*C.card ≤ (U.card + G.T.card)^2 := by
  let up (a : ℕ) := (G.p a, G.q a)
  let down (a : ℕ) := (G.q a, G.p a)
  have inj : Set.InjOn up ↑C := by
    intro a ha b hb e
    exact (G.row a (ok a ha).1).trans
      ((congrArg (fun w : ℕ × ℕ => w.1 * w.2) e).trans (G.row b (ok b hb).1).symm)
  have inj' : Set.InjOn down ↑C := by
    intro a ha b hb e
    exact inj ha hb (congrArg Prod.swap e)
  have sep : Disjoint (C.image up) (C.image down) := by
    rw [disjoint_left]
    intro w hw hw'
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hw
    obtain ⟨b,hb,e⟩ := mem_image.mp hw'
    have al := lt_of_le_of_ne (G.ord a (ok a ha).1) (ok a ha).2.1
    have bl := G.ord b (ok b hb).1
    have h : G.q b = G.p a ∧ G.p b = G.q a := Prod.mk.inj e
    omega
  let D := U \ G.T
  have incl : C.image up ∪ C.image down ⊆ (U ×ˢ U) \ (D ×ˢ D) := by
    intro x hx
    rcases mem_union.mp hx with hs | hs
    · obtain ⟨a,ha,rfl⟩ := mem_image.mp hs
      obtain ⟨_,_,p,q,t⟩ := ok a ha
      exact mem_sdiff.mpr ⟨mem_product.mpr ⟨p,q⟩,fun f =>
        (mem_sdiff.mp (mem_product.mp f).1).2 t⟩
    · obtain ⟨a,ha,rfl⟩ := mem_image.mp hs
      obtain ⟨_,_,p,q,t⟩ := ok a ha
      exact mem_sdiff.mpr ⟨mem_product.mpr ⟨q,p⟩,fun f =>
        (mem_sdiff.mp (mem_product.mp f).2).2 t⟩
  have ds : D ⊆ U := sdiff_subset
  have ct := (Nat.add_le_add_right (card_le_card incl) (D ×ˢ D).card).trans_eq
    (card_sdiff_add_card_eq_card (product_subset_product ds ds))
  rw [card_union_of_disjoint sep,card_image_of_injOn inj,card_image_of_injOn inj',
    card_product,card_product,← two_mul] at ct
  have split : D.card + (U ∩ G.T).card = U.card := card_sdiff_add_card_inter _ _
  have it : (U ∩ G.T).card ≤ G.T.card := card_le_card inter_subset_right
  have res := oriented_count D.card (U ∩ G.T).card C.card (by rwa [split])
  rw [split] at res
  exact res.trans (Nat.pow_le_pow_left (Nat.add_le_add_left it _) _)

private theorem loop_count (G : SPGraph) :
    (G.A.filter (fun a => G.p a = G.q a)).card ≤ G.T.card := by
  have loop (a : ℕ) (ha : a ∈ G.A.filter (fun a => G.p a = G.q a)) :
      G.p a ∈ G.T ∧ a = G.p a ^ 2 := by
    obtain ⟨mem,e⟩ := mem_filter.mp ha
    have sq : a = G.p a ^ 2 := (G.row a mem).trans (by rw [pow_two,e])
    exact ⟨mem_filter.mpr ⟨mem_union.mpr (.inl (mem_image_of_mem G.p mem)),
      Or.inl (sq ▸ mem)⟩,sq⟩
  exact card_le_card_of_injOn G.p (fun a h => (loop a h).1)
    (fun a ha b hb e => (loop a ha).2.trans
      ((congrArg (fun x : ℕ => x^2) e).trans (loop b hb).2.symm))

theorem count_edges (G : SPGraph) :
    6*G.A.card ≤ (G.S + G.T.card)^2 + 30*(G.S+G.T.card) := by
  obtain ⟨U,small,lost⟩ := G.union_bound_strong
  let L := G.A.filter (fun a => G.p a = G.q a)
  let X := G.A.filter (fun a => G.p a ≠ G.q a ∧ (G.p a ∉ U ∨ G.q a ∉ U))
  let Y := G.A.filter (fun a => G.p a ≠ G.q a ∧ G.p a ∉ G.T)
  let C := G.A.filter (fun a => G.p a ≠ G.q a ∧ G.p a ∈ U ∧ G.q a ∈ U ∧ G.p a ∈ G.T)
  have hL : L.card ≤ G.T.card := loop_count G
  have hX : X.card ≤ G.S := lost
  have hY : Y.card ≤ 4*G.S := G.bad_card
  have hC : 6*C.card ≤ (G.S + G.T.card)^2 :=
    (retained G U C (fun _ h => mem_filter.mp h)).trans
      (Nat.pow_le_pow_left (Nat.add_le_add_right small _) _)
  have sub : G.A ⊆ L ∪ X ∪ Y ∪ C := by
    intro a ha
    simp only [mem_union,L,X,Y,C,mem_filter,ha,true_and]
    tauto
  have h := card_le_card sub
  have hx := card_union_le L X
  have hy := card_union_le (L ∪ X) Y
  have hc := card_union_le (L ∪ X ∪ Y) C
  omega

#print axioms count_edges
end Erdos708.IntegralBound.SPGraph
