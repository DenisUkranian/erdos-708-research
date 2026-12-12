import SPGraph

/-! Prime occurrences in a graph of semiprime products. -/
namespace Erdos708.IntegralBound.SPGraph
open Finset
variable (G : SPGraph) {x p : ℕ}

theorem site_mem (h : x ∈ G.sites) : x ∈ Ioc G.s (G.s+G.M) := by
  obtain ⟨a,ha,rfl⟩ := mem_image.mp h
  exact G.site a ha

theorem labels_nonempty (h : x ∈ G.sites) : (G.labels x).Nonempty := by
  obtain ⟨a,ha,rfl⟩ := mem_image.mp h
  have hr : a ∈ G.rows (G.f a) := mem_filter.mpr ⟨ha,rfl⟩
  exact ⟨G.p a,mem_union_left _ (mem_image_of_mem _ hr)⟩

theorem mem_prime (h : p ∈ G.primes) : p.Prime := by
  rcases mem_union.mp h with h | h
  · obtain ⟨a,ha,rfl⟩ := mem_image.mp h
    exact G.P a ha
  · obtain ⟨a,ha,rfl⟩ := mem_image.mp h
    exact G.Q a ha

theorem label_mem (h : p ∈ G.labels x) : p ∈ G.primes :=
  union_subset_union (image_mono G.p (filter_subset _ _)) (image_mono G.q (filter_subset _ _)) h

theorem label_prime (h : p ∈ G.labels x) : p.Prime := G.mem_prime (G.label_mem h)

theorem label_row (h : p ∈ G.labels x) : ∃ a ∈ G.A, G.f a = x ∧ p ∣ a := by
  rcases mem_union.mp h with h | h
  · obtain ⟨a,ha,rfl⟩ := mem_image.mp h
    obtain ⟨ha,eq⟩ := mem_filter.mp ha
    exact ⟨a,ha,eq,(dvd_mul_right _ _).trans (dvd_of_eq (G.row a ha).symm)⟩
  · obtain ⟨a,ha,rfl⟩ := mem_image.mp h
    obtain ⟨ha,eq⟩ := mem_filter.mp ha
    exact ⟨a,ha,eq,(dvd_mul_left _ _).trans (dvd_of_eq (G.row a ha).symm)⟩

theorem label_dvd (h : p ∈ G.labels x) : p ∣ x := by
  obtain ⟨a,ha,rfl,dvd⟩ := G.label_row h
  exact dvd.trans (G.fit a ha)

theorem used_image (hp : p.Prime) :
    G.sites.filter (fun x => p ∈ G.labels x) =
      (G.A.filter (fun a => p ∣ a)).image G.f := by
  ext y
  constructor
  · intro hy
    obtain ⟨a,ha,eq,dvd⟩ := G.label_row (mem_filter.mp hy).2
    exact mem_image.mpr ⟨a,mem_filter.mpr ⟨ha,dvd⟩,eq⟩
  · intro hy
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hy
    obtain ⟨ha,dvd⟩ := mem_filter.mp ha
    have hr : a ∈ G.rows (G.f a) := mem_filter.mpr ⟨ha,rfl⟩
    refine mem_filter.mpr ⟨mem_image_of_mem _ ha, ?_⟩
    rw [G.row a ha] at dvd
    rcases hp.dvd_mul.mp dvd with h | h
    · rw [(Nat.prime_dvd_prime_iff_eq hp (G.P a ha)).mp h]
      exact mem_union_left _ (mem_image_of_mem _ hr)
    · rw [(Nat.prime_dvd_prime_iff_eq hp (G.Q a ha)).mp h]
      exact mem_union_right _ (mem_image_of_mem _ hr)

theorem demand_sum (p : ℕ) : G.demand p = ∑ a ∈ G.A, a.factorization p :=
  Nat.factorization_prod_apply fun a ha => by have := (G.bound a ha).1; omega

private theorem used_upper (hp : p.Prime) :
    G.used p ≤ ∑ a ∈ G.A, if p ∣ a then 1 else 0 := by
  rw [used, G.used_image hp, Finset.sum_boole, Nat.cast_id]
  exact card_image_le

private theorem row_bound (hp : p.Prime) (a : ℕ) (ha : a ∈ G.A) :
    (if p ∣ a then 1 else 0) ≤ a.factorization p := by
  split
  · next h => exact hp.factorization_pos_of_dvd (by have := (G.bound a ha).1; omega) h
  · exact Nat.zero_le _

theorem used_le (p : ℕ) : G.used p ≤ G.demand p := by
  by_cases hp : p.Prime
  · rw [G.demand_sum]
    exact (G.used_upper hp).trans (sum_le_sum (G.row_bound hp))
  · have empty : G.sites.filter (fun x => p ∈ G.labels x) = ∅ :=
      eq_empty_of_forall_notMem fun _ hx => hp (G.label_prime (mem_filter.mp hx).2)
    simp [used,empty]

theorem loop_used_lt (hp : p ∈ G.primes) (h : p^2 ∈ G.A) : G.used p < G.demand p := by
  have pr := G.mem_prime hp
  rw [G.demand_sum]
  refine (G.used_upper pr).trans_lt (sum_lt_sum (G.row_bound pr) ⟨p^2,h,?_⟩)
  rw [pr.factorization_pow, Finsupp.single_eq_same]
  split <;> decide

theorem sum_used : ∑ p ∈ G.primes, G.used p = G.S + G.sites.card := by
  have one (p : ℕ) : G.used p = ∑ x ∈ G.sites, if p ∈ G.labels x then 1 else 0 := by
    simp [used, Finset.sum_boole]
  rw [sum_congr rfl (fun p _ => one p), sum_comm]
  have site (x : ℕ) (hx : x ∈ G.sites) :
      (∑ p ∈ G.primes, if p ∈ G.labels x then 1 else 0) = (G.labels x).card - 1 + 1 := by
    have eq : G.primes.filter (fun p => p ∈ G.labels x) = G.labels x := by
      ext p
      exact mem_filter.trans ⟨And.right,fun h => ⟨G.label_mem h,h⟩⟩
    rw [Finset.sum_boole, Nat.cast_id, eq, Nat.sub_add_cancel (card_pos.mpr (G.labels_nonempty hx))]
  rw [sum_congr rfl site,sum_add_distrib]
  simp [S]

#print axioms loop_used_lt
#print axioms sum_used
end Erdos708.IntegralBound.SPGraph
