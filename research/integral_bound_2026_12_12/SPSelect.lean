import SPFacts

/-! Counting the prime occurrences already covered by a semiprime graph.
Each chosen square supplies one extra unit at an old site or two at a new
site. Several squares may use the same new site. -/
namespace Erdos708.IntegralBound.SPGraph
open Finset

private theorem supply (B L : Finset ℕ) (p : ℕ) (hp : p.Prime)
    (pos : ∀ b ∈ B, b ≠ 0) (sub : L ⊆ B) (dvd : ∀ b ∈ L, p ∣ b) :
    L.card ≤ ∑ b ∈ B, b.factorization p := by
  calc
    _ = ∑ _ ∈ L, (1:ℕ) := by simp
    _ ≤ ∑ b ∈ L, b.factorization p := by
      apply sum_le_sum
      intro b hb
      exact (hp.pow_dvd_iff_le_factorization (pos b (sub hb))).mp (by simpa using dvd b hb)
    _ ≤ _ := sum_le_sum_of_subset sub

private theorem supply_square (B L : Finset ℕ) (p x : ℕ) (hp : p.Prime)
    (pos : ∀ b ∈ B, b ≠ 0) (sub : L ⊆ B) (dvd : ∀ b ∈ L, p ∣ b)
    (hx : x ∈ B) (sq : p^2 ∣ x) :
    L.card + 1 + (if x ∉ L then 1 else 0) ≤ ∑ b ∈ B, b.factorization p := by
  have extra : 2 ≤ x.factorization p := (hp.pow_dvd_iff_le_factorization (pos x hx)).mp sq
  have base := supply (B.erase x) (L.erase x) p hp
    (fun b hb => pos b (mem_of_mem_erase hb)) (erase_subset_erase _ sub)
    (fun b hb => dvd b (mem_of_mem_erase hb))
  rw [← sum_erase_add _ _ hx]
  by_cases h : x ∈ L
  · rw [card_erase_of_mem h] at base
    simp only [h,not_true_eq_false,if_false]
    omega
  · rw [erase_eq_of_notMem h] at base
    simp only [h,not_false_eq_true,if_true]
    omega

private theorem square_site (G : SPGraph) (p : ℕ) (hp : p ∈ G.T)
    (pri : p.Prime) (loop : p^2 ∈ G.A → G.used p < G.demand p) :
    ∃ x ∈ Ioc G.s (G.s+G.M), p^2 ∣ x ∧
      G.used p + 1 + (if x ∉ G.sites then 1 else 0) ≤ G.demand p := by
  rcases (mem_filter.mp hp).2 with h | ⟨le,hi⟩
  · have mem : G.f (p^2) ∈ G.sites := mem_image_of_mem _ h
    refine ⟨_,G.site _ h,G.fit _ h,?_⟩
    simp only [mem,not_true_eq_false,if_false,Nat.add_zero]
    exact loop h
  · have lo : 0 < p^2 := pow_pos pri.pos _
    refine ⟨p^2*(G.s/p^2+1),mem_Ioc.mpr ?_,Nat.dvd_mul_right _ _,?_⟩
    · rw [Nat.mul_comm]
      exact ⟨(Nat.div_lt_iff_lt_mul lo).mp (Nat.lt_succ_self _),
        by rw [Nat.add_mul,one_mul]; exact Nat.add_le_add (Nat.div_mul_le_self _ _) le⟩
    · split <;> omega

private theorem sum_members (P U : Finset ℕ) (sub : U ⊆ P) :
    (∑ p ∈ P, if p ∈ U then (1:ℕ) else 0) = U.card := by
  have eq : P.filter (fun p => p ∈ U) = U := by
    ext p
    exact mem_filter.trans (and_iff_right_of_imp (fun h => sub h))
  rw [sum_boole,eq,Nat.cast_id]

/-- Every active square adds at least one net prime occurrence to the
saving already obtained from the labels at the selected sites. -/
theorem select (G : SPGraph) :
    ∃ B ⊆ Ioc G.s (G.s+G.M), G.S + G.T.card + B.card ≤
      ∑ p ∈ G.primes, min (G.demand p) ((∏ i ∈ B, i).factorization p) := by
  have ht : G.T ⊆ G.primes := filter_subset _ _
  choose! x site sq ok using fun p (h : p ∈ G.T) =>
    square_site G p h (G.mem_prime (ht h)) (G.loop_used_lt (ht h))
  let U := G.T.filter (fun p => x p ∉ G.sites)
  have hu : U ⊆ G.T := filter_subset _ _
  let B := G.sites ∪ U.image x
  have sub : B ⊆ Ioc G.s (G.s+G.M) := by
    intro b hb
    rcases mem_union.mp hb with old | fresh
    · exact G.site_mem old
    obtain ⟨p,hp,rfl⟩ := mem_image.mp fresh
    exact site p (hu hp)
  have pos : ∀ b ∈ B, b ≠ 0 := fun b hb => (lt_of_le_of_lt (Nat.zero_le G.s)
    (mem_Ioc.mp (sub hb)).1).ne'
  have point (p : ℕ) (hp : p ∈ G.primes) :
      G.used p + (if p ∈ G.T then 1 else 0) + (if p ∈ U then 1 else 0) ≤
      min (G.demand p) ((∏ i ∈ B, i).factorization p) := by
    let L := G.sites.filter (fun b => p ∈ G.labels b)
    have inc : L ⊆ G.sites := filter_subset _ _
    have lb : L ⊆ B := fun b hb => mem_union_left _ (inc hb)
    have dv : ∀ b ∈ L, p ∣ b := fun b hb => G.label_dvd (mem_filter.mp hb).2
    have pr := G.mem_prime hp
    rw [Nat.factorization_prod_apply pos]
    by_cases h : p ∈ G.T
    · have new : p ∈ U ↔ x p ∉ G.sites := mem_filter.trans (and_iff_right h)
      have mem : x p ∈ B := by
        by_cases old : x p ∈ G.sites
        · exact mem_union_left _ old
        · exact mem_union_right _ (mem_image_of_mem _ (new.mpr old))
      rw [if_pos h,if_congr new rfl rfl]
      refine le_min (ok p h) (le_trans ?_ (supply_square B L p (x p) pr pos lb dv mem (sq p h)))
      apply Nat.add_le_add_left
      by_cases old : x p ∈ G.sites
      · rw [if_neg (not_not.mpr old)]
        exact Nat.zero_le _
      rw [if_pos old,if_pos (mt (@inc (x p)) old)]
    · rw [if_neg h,if_neg (mt (@hu p) h),Nat.add_zero]
      exact le_min (G.used_le p) (supply B L p pr pos lb dv)
  refine ⟨B,sub,le_trans ?_ (sum_le_sum point)⟩
  rw [sum_add_distrib,sum_add_distrib,G.sum_used,sum_members _ _ ht,sum_members _ _ (hu.trans ht)]
  have count : B.card ≤ G.sites.card + U.card :=
    (card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)
  omega

#print axioms select

end Erdos708.IntegralBound.SPGraph
