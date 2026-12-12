import IntervalLevelCover

/-! A partial assignment of source-prime pairs can be extended at a cost of
at most one site per unassigned pair. -/
namespace Erdos708.IntegralBound
open Finset Erdos708.IntervalLevelCover Erdos708.PairCoverPipeline

theorem atom_lift (A : Finset ℕ) (M s : ℕ) (bound : ∀ a ∈ A, 2 ≤ a ∧ a ≤ M)
    (paid : Finset (ℕ × ℕ)) (sub : paid ⊆ atoms A) (f : ℕ × ℕ → ℕ)
    (site : ∀ x ∈ paid, f x ∈ Ioc s (s+M) ∧ x.1 ∣ f x)
    (inj : Set.InjOn (fun x => (f x, x.2)) ↑paid) :
    ∃ B ⊆ Ioc s (s+M), B.card + paid.card ≤ (paid.image f).card + (atoms A).card ∧
      (∏ a ∈ A, a) ∣ ∏ b ∈ B, b := by
  let bases := ((atoms A).image Prod.snd).filter Nat.Prime
  have hA : A ⊆ Ioc 0 M := by
    intro a ha
    have := bound a ha
    exact mem_Ioc.mpr (by omega)
  have hB : paid.image f ⊆ Ioc s (s+M) := by
    intro b hb
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hb
    exact (site x hx).1
  have pos : ∀ b ∈ Ioc s (s+M), b ≠ 0 := by
    intro b hb
    have := mem_Ioc.mp hb
    omega
  have credit (p : ℕ) (_ : p ∈ bases) (j : ℕ) :
      chargeCount paid Prod.snd (fun x => x.1.factorization x.2) p j ≤
        level (paid.image f) (fun b => b.factorization p) j := by
    unfold chargeCount level
    apply card_le_card_of_injOn f
    · intro x hx
      obtain ⟨hx,eq,level⟩ := mem_filter.mp hx
      have nz := pos _ (site _ hx).1
      have dvd := (site _ hx).2
      have le := (Nat.factorization_le_iff_dvd (ne_zero_of_dvd_ne_zero nz dvd) nz).mpr dvd
      refine mem_filter.mpr ⟨mem_image_of_mem _ hx,?_⟩
      rw [← eq]
      exact level.trans (le _)
    · intro x hx y hy eq
      obtain ⟨hx,px,_⟩ := mem_filter.mp hx
      obtain ⟨hy,py,_⟩ := mem_filter.mp hy
      exact inj hx hy (Prod.ext eq (px.trans py.symm))
  obtain ⟨B,hI,_,size,levels⟩ := coverFromCredits bases _ _ hB _ _ sub
    (fun p b => b.factorization p) Prod.snd (fun x => x.1.factorization x.2)
    (fun p hp j => atomCapacity hA s p j (mem_filter.mp hp).2) credit
  refine ⟨B,hI,?_,productOfLevelCover A B (fun a ha => (mem_Ioc.mp (hA ha)).1.ne')
    (fun b hb => pos _ (hI hb)) ?_⟩
  · rw [card_sdiff_of_subset sub] at size
    have := card_le_card sub
    omega
  · intro p hp j hj
    rw [← charge_eq_level A p j hj]
    by_cases h : p ∈ bases
    · exact levels p h j
    unfold chargeCount
    apply le_trans _ (Nat.zero_le _)
    apply Nat.le_of_eq
    apply card_eq_zero.mpr
    apply filter_false_of_mem
    intro x hx he
    exact h (mem_filter.mpr ⟨mem_image.mpr ⟨x,hx,he.1⟩,hp⟩)

#print axioms atom_lift
end Erdos708.IntegralBound
