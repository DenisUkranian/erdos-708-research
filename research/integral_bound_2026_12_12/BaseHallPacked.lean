import BaseHallWeighted

/-!
A packed evaluation of the weighted-order certificate. The coefficient at
position d records the weighted availability of label d. Choosing a radix
above the sum of all coefficients rules out carries into any tested digit.
Each order is traversed just twice, independently of the number of labels.
-/
namespace Erdos708.IntegralBound

noncomputable def packOrder (f : Nat → List Nat → Nat) (B : Nat) (prev xs : List Nat) : Nat :=
  List.rec (motive := fun _ => List Nat → Nat) (fun _ => 0)
    (fun q _ g h => f q h * B^q + g (q :: h)) xs prev

noncomputable def packMix (f : Nat → List Nat → Nat) (B : Nat) (xs : HallMix) : Nat :=
  List.rec (motive := fun _ => Nat) 0
    (fun w _ g => w.1 * packOrder f B [] w.2 + g) xs

noncomputable def hallPacked (f : Nat → List Nat → Nat) (t : HallTable) (w : HallMix) : Bool :=
  let B := packMix f 1 w + 1
  let slots := packMix f B w
  hallPositive w && t.all fun r => Nat.blt (hallWeight w * r.2) ((slots / B^r.1)%B)

private def Packed (B d x y C : Nat) : Prop :=
  ∃ k l : Nat, x = l + (y + k*B)*B^d ∧ B*l ≤ C*B^d

private theorem packed_zero (B d : Nat) : Packed B d 0 0 0 := by
  exact ⟨0,0,by simp,by simp⟩

private theorem packed_single (B d q v : Nat) (hb : 0 < B) :
    Packed B d (v*B^q) (if d == q then v else 0) (v*1^q) := by
  rcases lt_trichotomy d q with lt | eq | gt
  · obtain ⟨k,hk⟩ := Nat.pow_dvd_pow B (show d+1 ≤ q from lt)
    rw [hk, pow_succ]
    exact ⟨v*k,0,by simp [lt.ne]; ring, by simp⟩
  · subst q
    exact ⟨0,0,by simp,by simp⟩
  · refine ⟨0,v*B^q,by simp [gt.ne'],?_⟩
    rw [one_pow,mul_one,show B*(v*B^q) = v*B^(q+1) by rw [pow_succ]; ring]
    exact Nat.mul_le_mul_left v (Nat.pow_le_pow_right hb gt)

private theorem packed_add {B d x y c u v h : Nat}
    (hx : Packed B d x y c) (hu : Packed B d u v h) :
    Packed B d (x+u) (y+v) (c+h) := by
  obtain ⟨k,l,rfl,hx⟩ := hx
  obtain ⟨i,j,rfl,hu⟩ := hu
  exact ⟨k+i,l+j,by ring,by rw [mul_add, add_mul]; exact Nat.add_le_add hx hu⟩

private theorem packed_scale {B d x y c : Nat} (a : Nat) (hx : Packed B d x y c) :
    Packed B d (a*x) (a*y) (a*c) := by
  obtain ⟨k,l,rfl,hx⟩ := hx
  refine ⟨a*k,a*l,by ring,?_⟩
  rw [mul_left_comm B a l, mul_assoc a c]
  exact Nat.mul_le_mul_left _ hx

private theorem pack_order_spec (B d : Nat) (f : Nat → List Nat → Nat)
    (prev xs : List Nat) (hb : 0 < B) :
    Packed B d (packOrder f B prev xs) (hallGain f d prev xs) (packOrder f 1 prev xs) := by
  induction xs generalizing prev with
  | nil => exact packed_zero B d
  | cons q qs ih =>
    rw [hallGain]
    exact packed_add (packed_single B d q (f q prev) hb) (ih (q::prev))

private theorem pack_mix_spec (B d : Nat) (f : Nat → List Nat → Nat)
    (w : HallMix) (hb : 0 < B) :
    Packed B d (packMix f B w) (hallWeighted f [] d w) (packMix f 1 w) := by
  induction w with
  | nil => exact packed_zero B d
  | cons row ws ih =>
    rw [hallWeighted]
    exact packed_add (packed_scale row.1 (pack_order_spec B d f [] row.2 hb)) ih

private theorem digit_le {B d x y c : Nat} (h : Packed B d x y c) (hc : c < B) :
    (x / B^d)%B ≤ y := by
  obtain ⟨k,l,rfl,lo⟩ := h
  have pow : 0 < B^d := pow_pos (by omega) _
  have lt : l < B^d :=
    Nat.lt_of_mul_lt_mul_left (lt_of_le_of_lt lo (Nat.mul_lt_mul_of_pos_right hc pow))
  rw [Nat.add_mul_div_right _ _ pow, Nat.div_eq_of_lt lt, zero_add, Nat.add_mul_mod_self_right]
  exact Nat.mod_le _ _

theorem hall_packed_implies_global (f : Nat → List Nat → Nat) (t : HallTable) (w : HallMix)
    (checked : hallPacked f t w = true) : hallGlobal f t w = true := by
  obtain ⟨pos,ok⟩ := Bool.and_eq_true_iff.mp checked
  refine Bool.and_eq_true_iff.mpr ⟨pos,List.all_eq_true.mpr ?_⟩
  intro r hr
  have h := List.all_eq_true.mp ok r hr
  have upper := pack_mix_spec (packMix f 1 w + 1) r.1 f w (by omega)
  exact Nat.blt_eq.mpr (lt_of_lt_of_le (Nat.blt_eq.mp h) (digit_le upper (by omega)))

theorem hall_packed_sound {M : Nat} {f : Nat → List Nat → Nat} {t : HallTable} {w : HallMix}
    (lb : PrivateLower M f) (tab : CoversTable M t) (checked : hallPacked f t w = true) :
    BaseHallAt M :=
  hall_global_sound lb tab (hall_packed_implies_global _ _ _ checked)

#print axioms hall_packed_sound
end Erdos708.IntegralBound
