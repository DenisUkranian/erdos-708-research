import RootEnds

namespace Erdos708.IntegralBound.Root
open Finset Filter
noncomputable section

variable {C n M s T : ℕ} {A : Finset ℕ} {b : ℕ → ℕ} {z : ℕ → ℝ} {D : ℤ} {u : ℕ → ℕ}

theorem Data.split_ends (a : Data n A M s T b z D u) (r : Record C n A M s)
    (hc : 600 ≤ C) (B : ℕ) :
    (remaining T.primeFactors M D u:ℝ)/D ≤ (∑ p ∈ middle T B, charge M T D u p) +
      ((Nat.primesLE (2*n)).card:ℝ) + (frequent T B).card := by
  have eq : (remaining T.primeFactors M D u:ℝ)/D = ∑ p ∈ T.primeFactors, charge M T D u p := by
    unfold remaining entries
    rw [List.map_map,← List.sum_toFinset _ T.primeFactors.nodup_toList,
      toList_toFinset,Int.cast_sum,sum_div]
    rfl
  let U := T.primeFactors \ middle T B
  have sub : U ⊆ Nat.primesLE (2*n) ∪ frequent T B := by
    intro p m
    obtain ⟨hp,ne⟩ := mem_sdiff.mp m
    obtain ⟨pr,dv,_⟩ := Nat.mem_primeFactors.mp hp
    have l : 1 ≤ T.factorization p := (pr.pow_dvd_iff_le_factorization a.demand.pos.ne').mp
      (by simpa using dv : p^1 ∣ T)
    by_cases big : B ≤ T.factorization p
    · exact mem_union_right _ (mem_filter.mpr ⟨hp,big⟩)
    have e : T.factorization p = 1 := by
      by_contra no
      exact ne (mem_filter.mpr ⟨hp,by omega,by omega⟩)
    exact mem_union_left _ (Nat.mem_primesLE.mpr ⟨a.private_le r (by omega) p hp e,pr⟩)
  have h : (∑ p ∈ U, charge M T D u p) ≤ ∑ _p ∈ U, (1:ℝ) := by
    apply sum_le_sum
    intro p m
    have hp := (mem_sdiff.mp m).1
    exact (a.charge_le p hp).trans (sub_le_self _ (a.prices.unit p hp).1)
  have cnt := Nat.cast_le (α := ℝ) |>.mpr ((card_le_card sub).trans (card_union_le _ _))
  rw [Nat.cast_add] at cnt
  rw [sum_const,nsmul_eq_mul,mul_one] at h
  rw [eq,← sum_sdiff (show middle T B ⊆ T.primeFactors from filter_subset _ _)]
  unfold U at *
  linarith

theorem Record.deficit_small (r : Record C n A M s) (hc : 3000 ≤ C) :
    1000*((deficit n:ℝ)+2) ≤ n := by
  have l := Nat.le_sqrt.mpr (by rw [← sq]; exact r.fails.le : C * deficit n * (C * deficit n) ≤ n)
  have h := (Nat.mul_le_mul_right (deficit n) hc).trans (l.trans (Nat.sqrt_le_self n))
  have := deficit_pos n r.pos
  exact_mod_cast (show 1000*(deficit n + 2) ≤ n by omega)

theorem allowance_small :
    ∀ᶠ C : ℕ in atTop, ∀ n A M s T b z D u k,
      Record C n A M s → Data n A M s T b z D u →
      Local T.primeFactors z M k → k < M.sqrt →
      1000 * cost T.primeFactors z M s ≤ (M.sqrt:ℝ) →
      40 * allowance n M T D u ≤ (n:ℝ) := by
  obtain ⟨B,hb,pow⟩ := frequent_threshold
  obtain ⟨N,hN⟩ := eventually_atTop.mp rare_private
  filter_upwards [eventually_ge_atTop 3000,eventually_ge_atTop N,
    eventually_ge_atTop ((B^40)^200 * (B^40)^200)] with C hc cN cB
  intro n A M s T b z D u k r a loc le cheap
  have cn : C ≤ n := (Nat.le_self_pow (by decide : 2 ≠ 0) C).trans r.big.le
  have sub : A ⊆ Ioc 0 M := fun x m => mem_Ioc.mpr
    ⟨(show 0 < 2 by decide).trans_le (r.bound x m).1,(r.bound x m).2⟩
  have nm := card_le_card sub
  rw [r.size,Nat.card_Ioc,Nat.sub_zero] at nm
  have hm : 2401 ≤ M := by omega
  have size := cB.trans (cn.trans nm)
  have tiny (x : ℕ) (xp : 0 < x) (sm : x ≤ B^40) : mass T.primeFactors z x ≤ 1/100 := by
    have f := (Nat.mul_self_le_mul_self (Nat.pow_le_pow_left sm 200)).trans size
    have h := small_mass_bound _ z M s k (x^200) (fun _ h => (Nat.mem_primeFactors.mp h).1)
      (fun p h => (a.prices.unit p h).1) loc (pow_pos xp 200) f le cheap
    rw [mass_power _ _ _ _ xp] at h
    push_cast at h
    linarith
  have h := a.middle_total r (by omega) B size hb tiny
  have high := Nat.cast_le (α := ℝ) |>.mpr (a.frequent_le r (by omega) hb pow)
  have priv := Nat.cast_le (α := ℝ) |>.mpr (hN n (cN.trans cn))
  push_cast at high priv
  have bal := a.balance r hm
  have cp := comparison _ z M s hm (fun _ m => (Nat.mem_primeFactors.mp m).1)
    (a.demand.bound r.bound) (fun p m => (a.prices.unit p m).2) a.prices.scaled
  have c : 0 ≤ cost T.primeFactors z M s := sum_nonneg fun _ _ => le_min zero_le_one (le_max_right _ _)
  have rem0 : 0 ≤ remainder T.primeFactors z M := sum_nonneg fun _ _ => le_max_right _ _
  have e := extra_nonneg T.primeFactors z M
  have ends := a.split_ends r (by omega) B
  unfold allowance at bal ⊢
  linarith [r.deficit_small hc,Nat.cast_nonneg (α := ℝ) n]

end
end Erdos708.IntegralBound.Root
