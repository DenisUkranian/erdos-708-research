import BaseFloor
import BaseHallPacked

namespace Erdos708.IntegralBound

/-! Reducible evaluation of the private-site bound. The kernel can evaluate
the ordered sieve by structural list recursors and direct Boolean tests. -/

noncomputable def quickHit (m : Nat) (xs : List Nat) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun e _ g => bif Nat.beq (Nat.mod m e) 0 then true else g) xs

noncomputable def quickWheel (m q : Nat) (xs : List Nat) : Nat :=
  bif quickHit q xs then 0
  else bif quickHit (Nat.mul 2 q) xs then
    bif quickHit (Nat.mul 3 q) xs then
      Nat.add (Nat.mul 2 (Nat.div m 6))
        (bif Nat.ble 3 (Nat.mod m 6) then 2 else bif Nat.ble 1 (Nat.mod m 6) then 1 else 0)
    else Nat.sub m (Nat.div m 2)
  else bif quickHit (Nat.mul 3 q) xs then Nat.sub m (Nat.div m 3)
  else bif quickHit (Nat.mul 6 q) xs then Nat.sub m (Nat.div m 6)
  else m

noncomputable def quickInsert (q : Nat) (xs : List Nat) : List Nat :=
  List.rec (motive := fun _ => List Nat) [q] (fun e es g =>
    bif Nat.beq q e then e :: es
    else bif Nat.blt e q then q :: e :: es else e :: g) xs

noncomputable def quickMods (d : Nat) (xs : List Nat) : List Nat :=
  List.rec (motive := fun _ => List Nat) []
    (fun e _ g => quickInsert (Nat.div e (Nat.gcd d e)) g) xs

noncomputable def quickLoss (m : Nat) (xs : List Nat) : Nat :=
  List.rec (motive := fun _ => Nat) 0
    (fun q qs g => Nat.add g (quickWheel (Nat.div (Nat.sub (Nat.add m q) 1) q) q qs)) xs

noncomputable def quickFloor (L d : Nat) (prev : List Nat) : Nat :=
  Nat.sub (Nat.div L d) (quickLoss (Nat.div L d) (quickMods d prev))
private theorem beq_bridge (x y : Nat) : Nat.beq x y = (x == y) := by
  apply Bool.eq_iff_iff.mpr
  simp only [Nat.beq_eq, beq_iff_eq]

private theorem qh_eq (m : Nat) (xs : List Nat) : quickHit m xs = hitsMod m xs := by
  induction xs with
  | nil => rfl
  | cons q qs ih =>
    change (bif Nat.beq (m % q) 0 then true else quickHit m qs) = _
    rw [beq_bridge,ih,hitsMod]
    cases m % q == 0 <;> rfl

private theorem hit_at_iff (m q : Nat) (xs : List Nat) (hm : m ∈ ([1,2,3,6] : List Nat)) :
    m ∈ wheelAt q xs ↔ quickHit (m*q) xs = true := by
  rw [wheelAt,List.mem_filter, qh_eq]
  exact ⟨And.right,fun h => ⟨hm,h⟩⟩

private theorem qw_eq (m q : Nat) (xs : List Nat) :
    quickWheel m q xs = wheelUpper m (wheelAt q xs) := by
  unfold quickWheel wheelUpper
  simp only [hit_at_iff 1 q xs (by decide), hit_at_iff 2 q xs (by decide),
    hit_at_iff 3 q xs (by decide), hit_at_iff 6 q xs (by decide), one_mul]
  change (bif quickHit q xs then 0 else
       bif quickHit (2*q) xs then
        bif quickHit (3*q) xs then
          2*(m/6) + (bif Nat.ble 3 (m%6) then 2 else bif Nat.ble 1 (m%6) then 1 else 0)
        else m - m/2
       else bif quickHit (3*q) xs then m - m/3
       else bif quickHit (6*q) xs then m - m/6 else m) = _
  simp only [Bool.cond_eq_ite,Nat.ble_eq]

private theorem qi_eq (q : Nat) (xs : List Nat) : quickInsert q xs = insertMod q xs := by
  induction xs with
  | nil => rfl
  | cons e es ih =>
    change (bif Nat.beq q e then e :: es else bif Nat.blt e q then q :: e :: es else
             e :: quickInsert q es) = _
    simp only [beq_bridge,insertMod,Bool.cond_eq_ite,Nat.blt_eq,ih]

private theorem qm_eq (d : Nat) (xs : List Nat) : quickMods d xs = reducedMods d xs := by
  induction xs with
  | nil => rfl
  | cons e es ih =>
    change quickInsert (e / Nat.gcd d e) (quickMods d es) = _
    rw [qi_eq,ih,reducedMods]

private theorem ql_eq (m : Nat) (xs : List Nat) : quickLoss m xs = upperLoss m xs := by
  induction xs with
  | nil => rfl
  | cons q qs ih =>
    change quickLoss m qs + quickWheel ((m+q-1)/q) q qs = _
    rw [ih,qw_eq,upperLoss]

theorem quickFloor_eq (L d : Nat) (prev : List Nat) :
    quickFloor L d prev = privateFloor L d prev := by
  unfold quickFloor privateFloor
  rw [qm_eq,ql_eq]
  rfl

theorem quickFloor_le {L M : Nat} (h : L ≤ M) : PrivateLower M (quickFloor L) := by
  intro s d prev hd hp
  rw [quickFloor_eq]
  exact privateFloor_le h s d prev hd hp

#print axioms quickFloor_le
end Erdos708.IntegralBound
