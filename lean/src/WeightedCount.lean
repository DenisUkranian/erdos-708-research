import PrimeReturn

/-! A finite inequality with no assumptions on LP optimality, the distribution
of primes, the density of the input, or the translate. -/
namespace Erdos708.IntegralBound.Root
open Finset
noncomputable section
open scoped Classical

def powers (P : Finset ℕ) (z : ℕ → ℝ) (M : ℕ) :=
  P.filter fun p => ∃ j : ℕ, p^j ≤ M ∧ 33/20 < z p * j

def cost (P : Finset ℕ) (z : ℕ → ℝ) (M s : ℕ) :=
  ∑ x ∈ Ioc s (s+M), min 1 (max (hotCapped P z x - 1) 0)

def low (A P : Finset ℕ) (z : ℕ → ℝ) :=
  A.filter fun a => mass P z a < 39/20

theorem power_count (A P : Finset ℕ) (z : ℕ → ℝ) (M k : ℕ)
    (ha : A ⊆ Ioc 0 M) (pr : ∀ p ∈ P, Nat.Prime p)
    (localize : ∀ p ∈ P, ∀ j : ℕ, p^j ≤ M → 33/20 < z p * j → M / p^j ≤ k) :
    (A.filter (strong P z)).card ≤ (powers P z M).card * k := by
  let T := powers P z M
  have first (p : ℕ) (h : p ∈ T) :
      ∃ j : ℕ, (p^j ≤ M ∧ 33/20 < z p * j) ∧
        ∀ i : ℕ, p^i ≤ M → 33/20 < z p * i → j ≤ i := by
    have e : ∃ j : ℕ, p^j ≤ M ∧ 33/20 < z p * j := (mem_filter.mp h).2
    exact ⟨Nat.find e,Nat.find_spec e,fun i u v => Nat.find_min' e ⟨u,v⟩⟩
  choose! j hj least using first
  let decode := fun t : ℕ × ℕ => t.1 ^ j t.1 * t.2
  have i : A.filter (strong P z) ⊆ (T ×ˢ Ioc 0 k).image decode := by
    intro a h
    obtain ⟨m,p,hp,w⟩ := mem_filter.mp h
    obtain ⟨pos,hi⟩ := mem_Ioc.mp (ha m)
    have fit := (Nat.le_of_dvd pos (Nat.ordProj_dvd a p)).trans hi
    have t : p ∈ T := mem_filter.mpr ⟨hp,_,fit,w⟩
    have d : p^(j p) ∣ a := (pow_dvd_pow p (least p t _ fit w)).trans (Nat.ordProj_dvd a p)
    have e := Nat.mul_div_cancel' d
    have pp := pow_pos (pr p hp).pos (j p)
    refine mem_image.mpr ⟨(p,a / p^(j p)),mem_product.mpr ⟨t,mem_Ioc.mpr ⟨?_,?_⟩⟩,e⟩
    · exact Nat.div_pos (Nat.le_of_dvd pos d) pp
    · exact (Nat.div_le_div_right hi).trans (localize p hp _ (hj p t).1 (hj p t).2)
  simpa [T] using (card_le_card i).trans card_image_le

theorem row_count (A P : Finset ℕ) (z : ℕ → ℝ) (M s k : ℕ)
    (ha : A ⊆ Ioc 0 M) (pr : ∀ p ∈ P, Nat.Prime p)
    (hz : ∀ p ∈ P, 0 ≤ z p ∧ z p ≤ 1)
    (localize : ∀ p ∈ P, ∀ j : ℕ, p^j ≤ M → 33/20 < z p * j → M / p^j ≤ k) :
    (A.card : ℝ) ≤ (low A P z).card + ((powers P z M).card : ℝ) * k +
      (10 * cost P z M s)^2 + (((lights P z M).card : ℝ) + 10/9 * gain P z M s)^2 := by
  let U := A.filter (strong P z)
  let H := A.filter (marked P z)
  let D := A.filter fun a => 3 ≤ a.primeFactorsList.length ∧ 19/10 ≤ hotCapped P z a
  let T := paid P z M
  let E := (T ×ˢ T).image fun i => i.1*i.2
  have cover : A ⊆ (((low A P z ∪ U) ∪ H) ∪ D) ∪ E := by
    intro a h
    obtain ⟨pos,hi⟩ := mem_Ioc.mp (ha h)
    simp only [mem_union]
    by_cases l : mass P z a < 39/20
    · exact Or.inl (Or.inl (Or.inl (Or.inl (mem_filter.mpr ⟨h,l⟩))))
    rcases classify P z pr hz a pos (le_of_not_gt l) with u|v|w|⟨p,hp,q,hq,e,b,c⟩
    · exact Or.inl (Or.inl (Or.inl (Or.inr (mem_filter.mpr ⟨h,u⟩))))
    · exact Or.inl (Or.inl (Or.inr (mem_filter.mpr ⟨h,v⟩)))
    · exact Or.inl (Or.inr (mem_filter.mpr ⟨h,w⟩))
    · right
      rw [e] at hi
      exact mem_image.mpr ⟨(p,q),mem_product.mpr ⟨paid_mem P z M p q hp hq b c hi,
        paid_mem P z M q p hq hp c b (by rwa [mul_comm])⟩,e.symm⟩
  have count : A.card ≤ (low A P z).card + (powers P z M).card*k + H.card + D.card + T.card^2 := by
    have u : U.card ≤ _ := power_count A P z M k ha pr localize
    have y : E.card ≤ T.card^2 := by simpa [pow_two] using
      (card_image_le (s := T ×ˢ T) (f := fun i => i.1*i.2))
    have := card_le_card cover
    have c1 := card_union_le (low A P z) U
    have c2 := card_union_le (low A P z ∪ U) H
    have c3 := card_union_le (low A P z ∪ U ∪ H) D
    have c4 := card_union_le (low A P z ∪ U ∪ H ∪ D) E
    omega
  have nn := fun p h => (hz p h).1
  have h1 := hot_weight_bound H M s (hotCapped P z) (cost P z M s)
    ((filter_subset _ _).trans ha) le_rfl (by
      intro a h
      obtain ⟨d,pos,lt,dv,high⟩ := (mem_filter.mp h).2
      exact ⟨d,pos,lt,dv,fun x hx dx => high.trans
        (hotCapped_mono P z nn d x pos ((Nat.zero_le s).trans_lt (mem_Ioc.mp hx).1) dx)⟩)
  have h2 := hot_capped_triples D M s P z (cost P z M s)
    ((filter_subset _ _).trans ha) nn le_rfl (fun a h => (mem_filter.mp h).2)
  have b : (T.card : ℝ) ≤ (lights P z M).card + 10/9 * gain P z M s := by
    have u : (T.card : ℝ) ≤ ((lights P z M).card : ℝ) + (large P z M).card := by
      exact_mod_cast card_union_le (lights P z M) (large P z M)
    linarith [large_return P z M s pr nn]
  have h3 := pow_le_pow_left₀ (by positivity) b 2
  have realCount := Nat.cast_le (α := ℝ) |>.mpr count
  push_cast at realCount
  linarith

end
end Erdos708.IntegralBound.Root
