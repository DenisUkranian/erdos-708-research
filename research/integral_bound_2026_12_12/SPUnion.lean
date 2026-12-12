import SPGraph

/-! Remove one label per occupied site. Each nonloop edge lost at that
site is determined by its other endpoint, regardless of orientation. -/
namespace Erdos708.IntegralBound.SPGraph
open Finset

theorem union_bound_strong (G : SPGraph) :
    ∃ U : Finset ℕ, U.card ≤ G.S ∧
      (G.A.filter (fun a => G.p a ≠ G.q a ∧ (G.p a ∉ U ∨ G.q a ∉ U))).card ≤ G.S := by
  let pick (x : ℕ) := (G.labels x).sup id
  let keep (x : ℕ) := (G.labels x).erase (pick x)
  let U := G.sites.biUnion keep
  let cost (x : ℕ) := (keep x).image (fun p => pick x * p)
  have budget : (∑ x ∈ G.sites, (keep x).card) ≤ G.S := by
    apply sum_le_sum
    intro x hx
    obtain ⟨a,ha,eq⟩ := mem_image.mp hx
    have ar : a ∈ G.rows x := mem_filter.mpr ⟨ha,eq⟩
    have ne : (G.labels x).Nonempty := ⟨G.p a,mem_union_left _ (mem_image_of_mem _ ar)⟩
    obtain ⟨p,hp,eqp⟩ := exists_mem_eq_sup _ ne id
    have picked : pick x ∈ G.labels x := (show pick x = p from eqp).symm ▸ hp
    exact (card_erase_of_mem picked).le
  refine ⟨U,card_biUnion_le.trans budget,?_⟩
  have sub : G.A.filter (fun a => G.p a ≠ G.q a ∧ (G.p a ∉ U ∨ G.q a ∉ U)) ⊆
      G.sites.biUnion cost := by
    intro a ha
    obtain ⟨ma,ne,miss⟩ := mem_filter.mp ha
    have site : G.f a ∈ G.sites := mem_image_of_mem _ ma
    have ar : a ∈ G.rows (G.f a) := mem_filter.mpr ⟨ma,rfl⟩
    have left : G.p a ∈ G.labels (G.f a) := mem_union_left _ (mem_image_of_mem _ ar)
    have right : G.q a ∈ G.labels (G.f a) := mem_union_right _ (mem_image_of_mem _ ar)
    have outside (p : ℕ) (hp : p ∈ G.labels (G.f a)) (out : p ∉ U) : p = pick (G.f a) := by
      by_contra h
      exact out (mem_biUnion.mpr ⟨_,site,mem_erase.mpr ⟨h,hp⟩⟩)
    refine mem_biUnion.mpr ⟨_,site,mem_image.mpr ?_⟩
    rcases miss with h | h
    · have eq := outside _ left h
      exact ⟨G.q a,mem_erase.mpr ⟨eq ▸ ne.symm,right⟩,by rw [← eq,← G.row a ma]⟩
    · have eq := outside _ right h
      exact ⟨G.p a,mem_erase.mpr ⟨eq ▸ ne,left⟩,by rw [← eq,mul_comm,← G.row a ma]⟩
  calc
    _ ≤ (G.sites.biUnion cost).card := card_le_card sub
    _ ≤ ∑ x ∈ G.sites, (cost x).card := card_biUnion_le
    _ ≤ ∑ x ∈ G.sites, (keep x).card := sum_le_sum (fun _ _ => card_image_le)
    _ ≤ G.S := budget

theorem union_bound (G : SPGraph) :
    ∃ U : Finset ℕ, U.card ≤ G.S ∧
      (G.A.filter (fun a => G.p a ≠ G.q a ∧ (G.p a ∉ U ∨ G.q a ∉ U))).card ≤ 2*G.S := by
  obtain ⟨U,hu,h⟩ := G.union_bound_strong
  exact ⟨U,hu,by omega⟩

#print axioms union_bound_strong
end Erdos708.IntegralBound.SPGraph
