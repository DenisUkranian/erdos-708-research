import IntervalLevelCover

/-! Retain one representative per pair of a site and a prime label.
Every site reached by a row with two distinct prime factors has at least
two retained labels, even if several rows choose the same site. -/
namespace Erdos708.IntegralBound
open Finset Erdos708.IntervalLevelCover

private theorem atom_iff {A : Finset ℕ} {a p : ℕ} :
    (a,p) ∈ atoms A ↔ a ∈ A ∧ p ∈ a.primeFactors := by
  simp [atoms,mem_biUnion,mem_image]

private theorem representatives (R : Finset (ℕ × ℕ)) (k : ℕ × ℕ → ℕ × ℕ) :
    ∃ P ⊆ R, Set.InjOn k ↑P ∧ ∀ x ∈ R, ∃ y ∈ P, k y = k x := by
  have exists_rep : ∀ z ∈ R.image k, ∃ y ∈ R, k y = z := fun _ h => mem_image.mp h
  choose! rep hr eq using exists_rep
  refine ⟨(R.image k).image rep, ?_, ?_, ?_⟩
  · intro y hy
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
    exact hr z hz
  · intro a ha b hb h
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
    exact congrArg rep ((eq x hx).symm.trans (h.trans (eq y hy)))
  · intro x hx
    have h := mem_image_of_mem k hx
    exact ⟨_,mem_image_of_mem rep h,eq _ h⟩

theorem atom_sites (A R : Finset ℕ) (M s : ℕ)
    (bound : ∀ a ∈ A, 2 ≤ a ∧ a ≤ M) (sub : R ⊆ A)
    (rank : ∀ a ∈ R, 2 ≤ a.primeFactors.card) :
    ∃ (paid : Finset (ℕ × ℕ)) (f : ℕ × ℕ → ℕ), paid ⊆ atoms A ∧
      (∀ x ∈ paid, f x ∈ Ioc s (s+M) ∧ x.1 ∣ f x) ∧
      Set.InjOn (fun x => (f x, x.2)) ↑paid ∧
      (R.biUnion Nat.primeFactors).card + 2*(paid.image f).card ≤ 2*paid.card := by
  let f (x : ℕ × ℕ) := (s/x.1+1)*x.1
  let k (x : ℕ × ℕ) := (f x,x.2)
  obtain ⟨paid,inc,inj,sur⟩ := representatives (atoms R) k
  have label (a p : ℕ) (ha : a ∈ R) (hp : p ∈ a.primeFactors) :
      ∃ y ∈ paid, f y = f (a,p) ∧ y.2 = p := by
    obtain ⟨y,hy,e⟩ := sur (a,p) (atom_iff.mpr ⟨ha,hp⟩)
    exact ⟨y,hy,Prod.mk.inj e⟩
  refine ⟨paid,f,?_,?_,inj,?_⟩
  · rintro ⟨a,p⟩ h
    obtain ⟨ha,hp⟩ := atom_iff.mp (inc h)
    exact atom_iff.mpr ⟨sub ha,hp⟩
  · rintro ⟨a,p⟩ h
    obtain ⟨lo,hi⟩ := bound a (sub (atom_iff.mp (inc h)).1)
    refine ⟨mem_Ioc.mpr ⟨(Nat.div_lt_iff_lt_mul (by omega : 0 < a)).mp
      (Nat.lt_succ_self _),?_⟩,dvd_mul_left _ _⟩
    change (s/a+1)*a ≤ s+M
    rw [Nat.succ_mul]
    exact Nat.add_le_add (Nat.div_mul_le_self _ _) hi
  · have all : (R.biUnion Nat.primeFactors).card ≤ paid.card := by
      apply card_le_card_of_surjOn Prod.snd
      intro p hp
      obtain ⟨a,ha,hp⟩ := mem_biUnion.mp hp
      obtain ⟨y,hy,_,e⟩ := label a p ha hp
      exact ⟨y,hy,e⟩
    have two (t : ℕ) (ht : t ∈ paid.image f) :
        2 ≤ (paid.filter (fun x => f x = t)).card := by
      obtain ⟨⟨a,p⟩,h,rfl⟩ := mem_image.mp ht
      have ha := (atom_iff.mp (inc h)).1
      apply (rank a ha).trans
      apply card_le_card_of_surjOn Prod.snd
      intro q hq
      obtain ⟨y,hy,e,eq⟩ := label a q ha hq
      exact ⟨y,mem_filter.mpr ⟨hy,e⟩,eq⟩
    have cnt := sum_le_sum two
    have mp : Set.MapsTo f ↑paid ↑(paid.image f) := fun _ h => mem_image_of_mem f h
    rw [sum_const,smul_eq_mul,← card_eq_sum_card_fiberwise mp] at cnt
    omega

#print axioms atom_sites
end Erdos708.IntegralBound
