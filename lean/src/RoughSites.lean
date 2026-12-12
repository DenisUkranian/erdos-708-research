import RoughCount
namespace Erdos708.IntegralBound.Root
open Finset Filter Real
noncomputable section
open scoped Classical

def middleSet (Z T : ℕ) := Nat.primesLE T \ Nat.primesLE Z

theorem mid_mem {p Z T : ℕ} :
    p ∈ middleSet Z T ↔ Nat.Prime p ∧ Z < p ∧ p ≤ T := by
  unfold middleSet
  rw [Finset.mem_sdiff,Nat.mem_primesLE,Nat.mem_primesLE]
  grind

theorem few_divisors (a Z T D : ℕ) (ap : 0 < a) (sm : a < (Z+1)^D) :
    divHits (middleSet Z T) a ≤ D := by
  let S := (middleSet Z T).filter (fun p => p ∣ a)
  have sub : S ⊆ a.primeFactors := by
    intro p m
    obtain ⟨u,d⟩ := mem_filter.mp m
    exact Nat.mem_primeFactors.mpr ⟨(mid_mem.mp u).1,d,ap.ne'⟩
  have l : (Z+1)^S.card ≤ ∏ p ∈ S, p := by
    rw [← prod_const]
    exact prod_le_prod' fun p m => (mid_mem.mp (mem_filter.mp m).1).2.1
  have h := Nat.le_of_dvd ap ((prod_dvd_prod_of_subset _ _ (fun x => x) sub).trans (Nat.prod_primeFactors_dvd a))
  change S.card ≤ D
  by_contra! bad
  exact sm.not_ge ((Nat.pow_le_pow_right (Nat.succ_pos Z) bad.le).trans (l.trans h))

theorem band_estimate (w : Windows) (d y k a Z T D B : ℕ)
    (cut : w.cut k = Z) (top : w.top k = T)
    (ka : d = k*a) (ap : 0 < a) (sm : a < (Z+1)^D)
    (avoid : ∀ p ∈ middleSet Z T, ¬ p ∣ k)
    (few : divHits (middleSet Z T) y ≤ 32*B) :
    (band w k (d*y)).card ≤ D+32*B := by
  let G := middleSet Z T
  have sub : band w k (d*y) ⊆ (G.filter fun p => p ∣ a) ∪ (G.filter fun p => p ∣ y) := by
    intro p m
    obtain ⟨mem,l,u⟩ := mem_filter.mp m
    rw [cut] at l
    rw [top] at u
    obtain ⟨pr,dv,_⟩ := Nat.mem_primeFactors.mp mem
    have pm := mid_mem.mpr ⟨pr,l,u⟩
    rw [ka] at dv
    rcases pr.dvd_mul.mp dv with dd | dy
    · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨pm,(pr.dvd_mul.mp dd).resolve_left (avoid p pm)⟩))
    exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨pm,dy⟩))
  exact (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add (few_divisors a Z T D ap sm) few))

theorem sift_fiber_bound (P : Finset ℕ) (M d L Z : ℕ) (sv : SieveRange L)
    (pr : ∀ q ∈ P, Nat.Prime q) (zp : 1 ≤ Z) (zr : Z ≤ M.sqrt)
    (dp : 0 < d) (n : Z^L ≤ M/d) :
    ((fiber P M d).card:ℝ) ≤ 2*(↑(M/d:ℕ):ℝ)*volume Z := by
  refine (Nat.cast_le.mpr card_image_le).trans ((Nat.cast_le.mpr (card_le_card ?_)).trans
    (sv Z 0 _ zp n).2)
  intro q m
  obtain ⟨u,l,h⟩ := mem_filter.mp m
  have pq := pr q u
  refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨pq.pos,by rw [zero_add]; exact (Nat.le_div_iff_mul_le dp).mpr h⟩,?_⟩
  intro p pm dv
  obtain ⟨pz,pp⟩ := Nat.mem_primesLE.mp pm
  have eq := ((Nat.dvd_prime pq).mp dv).resolve_left pp.ne_one
  subst p
  exact l.not_ge (Nat.le_sqrt.mp (pz.trans zr))

end
end Erdos708.IntegralBound.Root
