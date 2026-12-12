import BaseHallTable

/-!
Weighted Hall certificates. Every label sequence gives a disjoint collection of
private banks. Summing the associated bounds with nonnegative coefficients
handles every selected family of labels at once. The orders may be incomplete,
and the checker also permits repetitions.
-/
namespace Erdos708.IntegralBound
open Finset

def hallWeight : HallMix → Nat
  | [] => 0
  | w :: ws => w.1 + hallWeight ws

def hallGain (f : Nat → List Nat → Nat) (d : Nat) (prev : List Nat) : List Nat → Nat
  | [] => 0
  | q :: qs => (if d == q then f q prev else 0) + hallGain f d (q :: prev) qs

def hallWeighted (f : Nat → List Nat → Nat) (prev : List Nat) (d : Nat) : HallMix → Nat
  | [] => 0
  | w :: ws => w.1 * hallGain f d prev w.2 + hallWeighted f prev d ws

def hallPositive (w : HallMix) : Bool := w.all fun row => row.2.all fun q => !(q == 0)

def hallGlobal (f : Nat → List Nat → Nat) (t : HallTable) (w : HallMix) : Bool :=
  hallPositive w && t.all fun r => Nat.blt (hallWeight w * r.2) (hallWeighted f [] r.1 w)

/-- A lower bound on private sites. A separate arithmetic checker supplies f. -/
def PrivateLower (M : Nat) (f : Nat → List Nat → Nat) : Prop :=
  ∀ (s d : Nat) (prev : List Nat), 0 < d → (∀ e ∈ prev, 0 < e) →
    f d prev ≤ (privateBank M s d prev).card

private def remaining (M s : Nat) (D : Finset Nat) (prev : List Nat) :=
  D.biUnion (baseBank M s) \ prev.toFinset.biUnion (baseBank M s)

private theorem remaining_step (M s : Nat) (D : Finset Nat) (prev : List Nat) (q : Nat) :
    (if q ∈ D then (privateBank M s q prev).card else 0) +
      (remaining M s D (q :: prev)).card ≤ (remaining M s D prev).card := by
  have eq : remaining M s D (q :: prev) = remaining M s D prev \ baseBank M s q := by
    unfold remaining
    ext b
    simp only [List.toFinset_cons, biUnion_insert, mem_sdiff, mem_union]
    tauto
  rw [eq]
  by_cases h : q ∈ D
  · have inc : privateBank M s q prev ⊆ remaining M s D prev ∩ baseBank M s q := by
      intro x hx
      obtain ⟨hq,hprev⟩ := mem_sdiff.mp hx
      exact mem_inter.mpr ⟨mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨q,h,hq⟩,hprev⟩,hq⟩
    rw [if_pos h, add_comm]
    exact (Nat.add_le_add_left (card_le_card inc) _).trans_eq (card_sdiff_add_card_inter _ _)
  · rw [if_neg h, zero_add]
    exact card_le_card sdiff_subset

private theorem gain_le {M : Nat} {f : Nat → List Nat → Nat} (lb : PrivateLower M f)
    (s : Nat) (D : Finset Nat) (prev order : List Nat) (hp : ∀ e ∈ prev, 0 < e)
    (ho : ∀ e ∈ order, 0 < e) :
    ∑ d ∈ D, hallGain f d prev order ≤ (remaining M s D prev).card := by
  induction order generalizing prev with
  | nil => simp [hallGain]
  | cons q qs ih =>
    have hq := ho q List.mem_cons_self
    have hqs : ∀ e ∈ qs, 0 < e := fun e he => ho e (List.mem_cons_of_mem q he)
    have hp' : ∀ e ∈ q :: prev, 0 < e := by
      intro e he
      rcases List.mem_cons.mp he with rfl | h
      · exact hq
      · exact hp e h
    calc
      _ ≤ ∑ d ∈ D, ((if d = q then f q prev else 0) + hallGain f d (q::prev) qs) := by
        apply sum_le_sum
        intro d _
        by_cases eq : d = q <;> simp [hallGain,eq]
      _ ≤ _ := by
        rw [sum_add_distrib,sum_ite_eq']
        have step : (if q ∈ D then f q prev else 0) ≤
            (if q ∈ D then (privateBank M s q prev).card else 0) := by
          split
          · exact lb s q prev hq hp
          · exact le_rfl
        exact (Nat.add_le_add step (ih _ hp' hqs)).trans (remaining_step M s D prev q)

private theorem weighted_le {M : Nat} {f : Nat → List Nat → Nat} (lb : PrivateLower M f)
    (s : Nat) (D : Finset Nat) (prev : List Nat) (hp : ∀ e ∈ prev, 0 < e)
    (w : HallMix) (pos : hallPositive w = true) :
    ∑ d ∈ D, hallWeighted f prev d w ≤ hallWeight w * (remaining M s D prev).card := by
  induction w with
  | nil => simp [hallWeight,hallWeighted]
  | cons row ws ih =>
    rw [hallPositive,List.all_cons,Bool.and_eq_true] at pos
    have ho : ∀ e ∈ row.2, 0 < e := by
      intro e he
      have := List.all_eq_true.mp pos.1 e he
      simp at this
      omega
    simp only [hallWeight, hallWeighted, sum_add_distrib, ← Finset.mul_sum, add_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (gain_le lb s D prev row.2 hp ho)) (ih pos.2)

theorem hall_global_sound {M : Nat} {f : Nat → List Nat → Nat} {t : HallTable} {w : HallMix}
    (lb : PrivateLower M f) (tab : CoversTable M t) (checked : hallGlobal f t w = true) :
    BaseHallAt M := by
  intro s D ne sub
  obtain ⟨pos,ok⟩ := Bool.and_eq_true_iff.mp checked
  have strict : ∑ d ∈ D, hallWeight w * baseDemand M d < ∑ d ∈ D, hallWeighted f [] d w := by
    apply sum_lt_sum_of_nonempty ne
    intro d hd
    obtain ⟨u,hu,ud⟩ := tab d (sub hd)
    have h := List.all_eq_true.mp ok (d,u) hu
    exact lt_of_le_of_lt (Nat.mul_le_mul_left _ ud) (Nat.blt_eq.mp h)
  have r := weighted_le lb s D [] (by simp) w pos
  simp [remaining] at r
  rw [← Finset.mul_sum] at strict
  rw [add_comm]
  exact Nat.lt_of_mul_lt_mul_left (lt_of_lt_of_le strict r)

#print axioms hall_global_sound
end Erdos708.IntegralBound
