import BaseHall

/-! Exact worst-case count of positions avoiding divisors of six.
Only the membership tests and constant divisions enter the evaluator. -/
namespace Erdos708.IntegralBound
open Finset IntervalLevelCover

def wheelUpper (m : Nat) (qs : List Nat) : Nat :=
  if 1 ∈ qs then 0
  else if 2 ∈ qs then
    if 3 ∈ qs then
      2 * (m / 6) + (if 3 ≤ m % 6 then 2 else if 1 ≤ m % 6 then 1 else 0)
    else m - m / 2
  else if 3 ∈ qs then m - m / 3
  else if 6 ∈ qs then m - m / 6
  else m

private theorem wheel_avoid_one (m r q : Nat) (qs : List Nat) (hp : 0 < q) (h : q ∈ qs) :
    ((Ioc r (r+m)).filter (fun x => ∀ a ∈ qs, ¬a ∣ x)).card ≤ m - m/q := by
  have low : m/q ≤ (r+m)/q - r/q := by
    have add : r/q + m/q ≤ (r+m)/q := by
      rw [Nat.le_div_iff_mul_le hp, add_mul]
      exact Nat.add_le_add (Nat.div_mul_le_self _ _) (Nat.div_mul_le_self _ _)
    omega
  apply le_trans (b := ((Ioc r (r+m)).filter (fun x => ¬ q ∣ x)).card)
  · apply card_le_card
    intro x hx
    obtain ⟨mem, ok⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨mem,ok q h⟩
  have split := card_filter_add_card_filter_not (s := Ioc r (r+m)) (fun x => q ∣ x)
  rw [countMultiples _ _ _ hp, Nat.card_Ioc] at split
  omega


private def prefixCount (n : Nat) : Int :=
  n - (↑(n/2) : Int) - (↑(n/3) : Int) + (↑(n/6) : Int)

private theorem prefix_add (r t : Nat) :
    prefixCount (r + 6*t) = prefixCount r + 2*(t : Int) := by
  have h2 : (r + 6*t)/2 = r/2 + 3*t := by omega
  have h3 : (r + 6*t)/3 = r/3 + 2*t := by omega
  have h6 : (r + 6*t)/6 = r/6 + t := by omega
  unfold prefixCount
  rw [h2,h3,h6]
  omega

private theorem prefix_diff (m r : Nat) :
    prefixCount (r+m) - prefixCount r ≤
      (↑(2 * (m / 6) + (if 3 ≤ m % 6 then 2 else if 1 ≤ m % 6 then 1 else 0)) : Int) := by
  have small : ∀ a b : Fin 6, prefixCount (a.val+b.val) - prefixCount a.val ≤
      (↑(if 3 ≤ b.val then 2 else if 1 ≤ b.val then 1 else 0 : Nat) : Int) := by decide
  have h := small ⟨r%6, by omega⟩ ⟨m%6, by omega⟩
  have one := prefix_add (r%6) (r/6)
  have two := prefix_add (r%6 + m%6) (r/6 + m/6)
  rw [show r%6 + 6*(r/6) = r by omega] at one
  rw [show r%6 + m%6 + 6*(r/6 + m/6) = r + m by omega] at two
  rw [two,one,Int.natCast_add]
  dsimp only at h
  omega

private theorem wheel_avoid_both (m r : Nat) (qs : List Nat)
    (h2 : 2 ∈ qs) (h3 : 3 ∈ qs) :
    ((Ioc r (r+m)).filter (fun x => ∀ q ∈ qs, ¬q ∣ x)).card ≤
      2 * (m / 6) + (if 3 ≤ m % 6 then 2 else if 1 ≤ m % 6 then 1 else 0) := by
  let J := Ioc r (r+m)
  let P := J.filter (fun x => ∀ q ∈ qs, ¬q ∣ x)
  let B := fun q : Nat => J.filter (fun x => q ∣ x)
  have cap : P.card + (B 2 ∪ B 3).card ≤ m := by
    have dis : Disjoint P (B 2 ∪ B 3) := by
      rw [disjoint_left]
      intro x hx hit
      have avoid := (mem_filter.mp hx).2
      rcases mem_union.mp hit with h | h
      · exact avoid 2 h2 (mem_filter.mp h).2
      · exact avoid 3 h3 (mem_filter.mp h).2
    rw [← card_union_of_disjoint dis]
    have inc : P ∪ (B 2 ∪ B 3) ⊆ J :=
      union_subset (filter_subset _ _) (union_subset (filter_subset _ _) (filter_subset _ _))
    exact (card_le_card inc).trans (by simp [J])
  have inter : B 2 ∩ B 3 = B 6 := by
    ext x
    simp only [B, mem_inter, mem_filter]
    constructor
    · rintro ⟨⟨hx,h⟩,_,k⟩
      exact ⟨hx,Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 2 3) h k⟩
    · rintro ⟨hx,h⟩
      exact ⟨⟨hx,Nat.dvd_trans (by decide : 2 ∣ 6) h⟩,hx,Nat.dvd_trans (by decide : 3 ∣ 6) h⟩
  have eq := card_union_add_card_inter (B 2) (B 3)
  rw [inter] at eq
  have cnt (q : Nat) (pos : 0 < q) : (B q).card = (r+m)/q - r/q := countMultiples r m q pos
  rw [cnt 2 (by decide), cnt 3 (by decide), cnt 6 (by decide)] at eq
  change P.card ≤ _
  have pd := prefix_diff m r
  unfold prefixCount at pd
  have h2' : r/2 ≤ (r+m)/2 := Nat.div_le_div_right (Nat.le_add_right _ _)
  have h3' : r/3 ≤ (r+m)/3 := Nat.div_le_div_right (Nat.le_add_right _ _)
  have h6' : r/6 ≤ (r+m)/6 := Nat.div_le_div_right (Nat.le_add_right _ _)
  omega

theorem wheel_upper (m r : Nat) (qs : List Nat) (_hq : ∀ q ∈ qs, q ∣ 6) :
    ((Finset.Ioc r (r+m)).filter (fun x => ∀ q ∈ qs, ¬q ∣ x)).card ≤ wheelUpper m qs := by
  unfold wheelUpper
  split
  · next h => simpa using wheel_avoid_one m r 1 qs (by decide) h
  split
  · next h =>
    split
    · next k => exact wheel_avoid_both m r qs h k
    · exact wheel_avoid_one m r 2 qs (by decide) h
  split
  · next h => exact wheel_avoid_one m r 3 qs (by decide) h
  split
  · next h => exact wheel_avoid_one m r 6 qs (by decide) h
  exact (card_le_card (filter_subset _ _)).trans (by simp)

#print axioms wheel_upper
end Erdos708.IntegralBound
