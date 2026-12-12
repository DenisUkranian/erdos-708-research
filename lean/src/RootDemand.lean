import RootRecords

namespace Erdos708.IntegralBound.Root
open Finset
open scoped Classical

def Requires (T M s k : ℕ) : Prop :=
  ∀ B ⊆ Ioc s (s+M), T ∣ ∏ x ∈ B, x → k ≤ B.card

structure Demand (A : Finset ℕ) (M s k T : ℕ) : Prop where
  pos : 0 < T
  divides : T ∣ ∏ a ∈ A, a
  lower : Requires T M s k
  minimal : ∀ t, t ∣ T → t < T → ∃ B ⊆ Ioc s (s+M), t ∣ ∏ x ∈ B, x ∧ B.card < k

variable {C n M s k T : ℕ} {A : Finset ℕ}

theorem Record.demand (r : Record C n A M s) : ∃ T, Demand A M s (g n) T := by
  have pp : 0 < ∏ a ∈ A, a := prod_pos fun a h => (show 0 < 2 by decide).trans_le (r.bound a h).1
  have ex : ∃ t, t ∣ ∏ a ∈ A, a ∧ Requires t M s (g n) := by
    refine ⟨_,dvd_refl _,fun B i d => ?_⟩
    rw [← r.attains]
    exact Nat.sInf_le (s := coverSizes A M s) ⟨B,i,rfl,d⟩
  obtain ⟨d,h⟩ := Nat.find_spec ex
  refine ⟨Nat.find ex,Nat.pos_of_dvd_of_pos d pp,d,h,?_⟩
  intro t dt lt
  by_contra! no
  exact Nat.find_min ex lt ⟨dt.trans d,no⟩

theorem Demand.bound (h : Demand A M s k T) (b : ∀ a ∈ A, 2 ≤ a ∧ a ≤ M) :
    ∀ p ∈ T.primeFactors, p ≤ M := by
  intro p hp
  have d := h.divides
  rw [← toList_toFinset A, list_product_eq _ A.nodup_toList] at d
  obtain ⟨pr,dv,_⟩ := Nat.mem_primeFactors.mp hp
  exact prime_source_le A.toList M T p (fun a ha => b a (mem_toList.mp ha)) d pr dv

theorem Demand.vertex (h : Demand A M s k T) (b : ∀ a ∈ A, 2 ≤ a ∧ a ≤ M)
    (hm : 2401 ≤ M) : Nonempty (LPData M T (intervalList M s) (primesOf T)) := by
  apply vertex_of_scaled scaled_vertex_existence M s T hm h.pos
  apply h.divides.trans
  have t := full_supply A.toList M s A.nodup_toList (fun a ha => b a (mem_toList.mp ha))
  rwa [← list_product_eq _ A.nodup_toList,toList_toFinset] at t

theorem Requires.rounded (h : Requires T M s k) (pos : 0 < T)
    (a : LPData M T (intervalList M s) (primesOf T)) :
    a.D * (k:ℤ) ≤ totalPrice (primesOf T) a.z T -
      ((intervalList M s).map (fun i => hinge a.D (totalPrice (primesOf T) a.z i))).sum +
      ((entries M a.D (primesOf T) a.z).map (fee a.D)).sum := by
  have allp : ∀ p, p ∈ primesOf T ↔ Nat.Prime p ∧ p ∣ T := by
    intro p
    rw [primesOf,mem_toList,Nat.mem_primeFactors_of_ne_zero pos.ne']
  have nd : (primesOf T).Nodup := nodup_toList _
  have pr := fun p hp => ((allp p).mp hp).1
  let B := support (intervalList M s) a.x
  have inc : B.Sublist (intervalList M s) := List.filter_sublist
  have nb := inc.nodup (List.nodup_range' 1)
  have sub : B.toFinset ⊆ Ioc s (s+M) := by
    intro x hx
    have i := inc.subset (List.mem_toFinset.mp hx)
    rw [intervalList,List.mem_range'_1] at i
    exact mem_Ioc.mpr (by omega)
  have d : T ∣ product B := support_product a.D T _ _ a.x valuation (fun p => T.factorization p)
    a.pos a.box (dvd_of_eq (factors_of_support _ nd T pos allp).symm)
    (fun i _ => factors_of_primes _ nd pr i) a.primal
  rw [← list_product_eq B nb] at d
  have sz := h _ sub d
  rw [List.toFinset_card_of_nodup nb] at sz
  have hg : ∀ e ∈ entries M a.D (primesOf T) a.z, good a.D e := actual_good a.zp
  have basis := basis_mass a.D _ a.x _ a.bs valuation (fun p => T.factorization p)
    a.pos a.box hg a.sub a.tight a.active (by
      intro i hi
      simpa only [entries, ledgerEntry, List.map_map, Function.comp_def,
        totalPrice, valuation] using a.slack i hi)
  rw [← a.dual]
  exact (Int.mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr sz) a.pos.le).trans
    (rounded_cost a.D _ a.x _ a.bs hg a.box a.sub a.rank basis)

end Erdos708.IntegralBound.Root
