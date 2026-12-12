import BaseHallWeighted
import BasePrivate
import BaseWheel

/-! Bound sites outside earlier banks. Only periods dividing six
are used to estimate the overlaps of the obstructing moduli. -/
namespace Erdos708.IntegralBound
open Finset

def hitsMod (m : Nat) : List Nat → Bool
  | [] => false
  | e :: es => (m % e == 0) || hitsMod m es

private theorem hits_iff (m : Nat) (es : List Nat) :
    hitsMod m es = true ↔ ∃ e ∈ es, e ∣ m := by
  induction es with
  | nil => simp [hitsMod]
  | cons e es ih =>
    simp only [hitsMod, Bool.or_eq_true, beq_iff_eq, ih, List.mem_cons, Nat.dvd_iff_mod_eq_zero]
    aesop

def wheelAt (q : Nat) (prev : List Nat) : List Nat :=
  [1,2,3,6].filter (fun t => hitsMod (t*q) prev)

private theorem wheel_cov (q : Nat) (hq : 0 < q) (prev : List Nat)
    (t : Nat) (ht : t ∈ wheelAt q prev) : ∃ e ∈ prev, e / Nat.gcd q e ∣ t := by
  obtain ⟨e,he,h⟩ := (hits_iff _ _).mp (List.mem_filter.mp ht).2
  refine ⟨e,he,?_⟩
  have g := Nat.gcd_pos_of_pos_left e hq
  apply (Nat.coprime_div_gcd_div_gcd g).symm.dvd_of_dvd_mul_right
  apply Nat.dvd_of_mul_dvd_mul_left g
  rw [Nat.mul_div_cancel' (Nat.gcd_dvd_right q e), mul_left_comm,
    Nat.mul_div_cancel' (Nat.gcd_dvd_left q e)]
  exact h

private theorem wheel_six (q : Nat) (prev : List Nat) :
    ∀ t ∈ wheelAt q prev, t ∣ 6 := by
  intro t ht
  have h := (List.mem_filter.mp ht).1
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl|rfl|rfl|rfl <;> decide

/-- Insert a new modulus in descending order. Subsumed smaller
constraints can be retained since their contribution will be zero. -/
def insertMod (q : Nat) : List Nat → List Nat
  | [] => [q]
  | e :: es => if q == e then e :: es
    else if e < q then q :: e :: es else e :: insertMod q es

private theorem mem_insertMod (q t : Nat) (es : List Nat) :
    t ∈ insertMod q es ↔ t = q ∨ t ∈ es := by
  induction es with
  | nil => simp [insertMod]
  | cons e es ih =>
    rw [insertMod]
    split
    · next h => simp [beq_iff_eq.mp h]
    · split
      · simp
      · simp only [List.mem_cons, ih]
        tauto

def reducedMods (d : Nat) : List Nat → List Nat
  | [] => []
  | e :: es => insertMod (e / Nat.gcd d e) (reducedMods d es)

private theorem mem_reduced (d t : Nat) (prev : List Nat) :
    t ∈ reducedMods d prev ↔ ∃ e ∈ prev, t = e / Nat.gcd d e := by
  induction prev with
  | nil => simp [reducedMods]
  | cons e es ih =>
    rw [reducedMods, mem_insertMod, ih]
    simp only [List.mem_cons]
    aesop

def upperLoss (m : Nat) : List Nat → Nat
  | [] => 0
  | q :: qs => upperLoss m qs + wheelUpper ((m+q-1)/q) (wheelAt q qs)

private theorem loss_correct (m r : Nat) (qs : List Nat) (pos : ∀ q ∈ qs, 0 < q) :
    (qs.toFinset.biUnion (baseBank m r)).card ≤ upperLoss m qs := by
  induction qs with
  | nil => simp [upperLoss]
  | cons q qs ih =>
    have hp := pos q (by simp)
    have step := private_upper m r q qs (wheelAt q qs) ((m+q-1)/q) _ hp
      le_rfl (wheel_cov q hp qs) (fun u => wheel_upper _ u _ (wheel_six q qs))
    have tail := ih (fun t ht => pos t (by simp [ht]))
    rw [List.toFinset_cons, biUnion_insert, upperLoss, union_comm]
    have ub := card_union_le (qs.toFinset.biUnion (baseBank m r))
      (baseBank m r q \ qs.toFinset.biUnion (baseBank m r))
    rw [union_sdiff_self_eq_union] at ub
    exact ub.trans (Nat.add_le_add tail step)

def privateFloor (L d : Nat) (prev : List Nat) : Nat :=
  L / d - upperLoss (L / d) (reducedMods d prev)

theorem privateFloor_le {L M : Nat} (h : L ≤ M) : PrivateLower M (privateFloor L) := by
  intro s d prev hd hp
  refine private_sites M s d prev (reducedMods d prev) (L / d) _ hd
    (Nat.div_le_div_right h) ?_ ?_
  · intro e he
    exact ⟨_, (mem_reduced d _ prev).mpr ⟨e,he,rfl⟩, dvd_refl _⟩
  · intro r
    apply loss_correct
    intro t ht
    obtain ⟨e,he,rfl⟩ := (mem_reduced d _ prev).mp ht
    rw [Nat.gcd_comm]
    exact Nat.div_gcd_pos_of_pos_left _ (hp e he)

#print axioms privateFloor_le
end Erdos708.IntegralBound
