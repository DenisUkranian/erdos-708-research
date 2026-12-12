import CapShiftCoin

/-! Full increments and increments after deleting the two leading bases'
mutual interaction. The pointwise estimates below involve no shift hypothesis. -/
namespace Erdos708.IntegralBound.CapShift

def inc (D w t : Int) : ℚ := incr D w t
def cost (D t : Int) : ℚ := hinge D t
def weight (D : Int) (z : Nat → Nat) (x p : Nat) :=
  block D (z p) (x.factorization p)

def sample (D : Int) (z : Nat → Nat) (x : Nat) : List Nat → ℚ
  | [] => 0
  | p :: ps => avg D z x ps (inc D (weight D z x p)) + sample D z x ps

/-- Delete the largest base present before taking the average. -/
def drop (D : Int) (z : Nat → Nat) (x : Nat) : List Nat → (Int → ℚ) → ℚ
  | [], f => f 0
  | p :: ps, f => if p ∣ x then avg D z x ps f else drop D z x ps f

/-- Drop only the interaction between the first two present bases. -/
def cut (D : Int) (z : Nat → Nat) (x : Nat) : List Nat → ℚ
  | [] => 0
  | p :: ps => drop D z x ps (inc D (weight D z x p)) +
    if p ∣ x then sample D z x ps else cut D z x ps

variable {D : Int} {z : Nat → Nat} {x p : Nat}

theorem weight_bounds (hd : 0 ≤ D) (z : Nat → Nat) (x p : Nat) :
    0 ≤ weight D z x p ∧ weight D z x p ≤ D :=
  ⟨block_nonneg hd _ _, min_le_left _ _⟩

theorem no_weight (hd : 0 ≤ D) (z : Nat → Nat) (hx : ¬p ∣ x) :
    weight D z x p = 0 := by
  simp [weight, block, Nat.factorization_eq_zero_of_not_dvd hx, hd]

theorem cap_step (D : Int) (z : Nat → Nat) (x p : Nat) (ps : List Nat) :
    siteCap D (p::ps) z x = weight D z x p + siteCap D ps z x := rfl

theorem cap_nonneg (hd : 0 ≤ D) (z : Nat → Nat) (x : Nat) (ps : List Nat) :
    0 ≤ siteCap D ps z x := by
  induction ps with
  | nil => exact le_refl 0
  | cons p ps ih => rw [cap_step]; exact add_nonneg (weight_bounds hd z x p).1 ih

theorem drop_zero (D : Int) (z : Nat → Nat) (x : Nat) (ps : List Nat) :
    drop D z x ps (inc D 0) = 0 := by
  have eq : inc D 0 = fun _ => 0 := by funext s; simp [inc,incr]
  rw [eq]
  induction ps with
  | nil => rfl
  | cons p ps ih => simp only [drop, avg_const, ih, ite_self]

theorem sample_upper (hd : 0 ≤ D) (z : Nat → Nat) (x : Nat) (ps : List Nat) :
    2 * sample D z x ps ≤ 2 * cost D (siteCap D ps z x) - (siteWeight D ps z x : ℚ) := by
  induction ps with
  | nil => simp [cost, siteCap, siteWeight, sample, capped, hinge, hd]
  | cons p ps ih =>
    let t := siteCap D ps z x
    let v := weight D z x p
    have hv := weight_bounds hd z x p
    have pair : 2 * avg D z x ps (inc D v) ≤
        2 * (cost D (v+t) - cost D t) - ((capped D (v+t) : ℚ) - capped D t) := by
      rw [two_mul]
      apply avg_pair hd
      intro s hs hst
      have step := complement_gap D t s v hs hst hv.1 hv.2
      change (incr D v s : ℚ) + (incr D v (t-s) : ℚ) ≤ _
      have hh : incr D v s + incr D v (t-s) ≤
          2 * (hinge D (v+t)-hinge D t) - (capped D (v+t) - capped D t) := by
        rw [add_comm v t]
        unfold incr at step ⊢
        omega
      unfold cost
      exact_mod_cast hh
    unfold siteWeight at ih ⊢
    rw [sample, cap_step]
    dsimp only [t,v] at pair
    linarith

theorem sample_chord (hd : 0 ≤ D) (z : Nat → Nat) (x : Nat) (ps : List Nat) :
    2 * avg D z x ps (cost D) ≤ sample D z x ps := by
  induction ps with
  | nil => simp [avg, cost, hinge, hd, sample]
  | cons p ps ih =>
    let v := weight D z x p
    let g := coin D (z p) (x.factorization p) (cost D)
    have chord (t : Int) : g t + g t ≤ inc D v t + (cost D t + cost D t) := by
      apply coin_pair hd
      intro s hs hs'
      change s ≤ v at hs'
      change cost D (t+s) + cost D (t+(v-s)) ≤ _
      have hi : hinge D (t+s) + hinge D (t+(v-s)) ≤
          incr D v t + (hinge D t + hinge D t) := by unfold incr hinge; omega
      unfold cost inc
      exact_mod_cast hi
    have top := avg_mono D z x ps chord
    simp only [avg_add] at top
    rw [sample, avg]
    dsimp only [g, v] at top
    linarith

private theorem avg_lower (hd : 0 ≤ D) (z : Nat → Nat) (x : Nat) (ps : List Nat)
    (f g : Int → ℚ) (C : ℚ)
    (h : ∀ s, 0 ≤ s → s ≤ siteCap D ps z x → C ≤ f s + g (siteCap D ps z x-s)) :
    C ≤ avg D z x ps f + avg D z x ps g := by
  have a := avg_pair hd z x ps (fun s => 0-f s) (fun s => 0-g s) (-C)
    (fun s hs ht => by linarith [h s hs ht])
  rw [avg_sub, avg_sub, avg_const] at a
  linarith

theorem cut_two (hd : 0 ≤ D) (z : Nat → Nat) (x : Nat) (ps : List Nat)
    (v : Int) (hv : v ≤ D) :
    (↑(max (v + siteCap D ps z x - 2*D) 0) : ℚ) ≤
      drop D z x ps (inc D v) + sample D z x ps := by
  induction ps with
  | nil =>
    have hh : siteCap D [] z x = 0 := rfl
    rw [hh, show max (v+0-2*D) 0 = 0 by omega]
    have hz : incr D v 0 = 0 := by unfold incr hinge; omega
    simp [drop, inc, hz, sample]
  | cons p ps ih =>
    rw [drop, sample, cap_step]
    split
    · let w := weight D z x p
      have step := sample_chord hd z x ps
      have q : (↑(max (v + (w + siteCap D ps z x) - 2*D) 0) : ℚ) ≤
          avg D z x ps (fun t => inc D v t + cost D t) +
          avg D z x ps (fun t => inc D w t + cost D t) := by
        apply avg_lower hd
        intro s _ _
        let t := siteCap D ps z x - s
        have hh : max (v + (w + siteCap D ps z x) - 2*D) 0 ≤
            (incr D v s + hinge D s) + (incr D w t + hinge D t) := by
          unfold incr hinge
          dsimp [t]
          omega
        unfold inc cost
        exact_mod_cast hh
      rw [avg_add,avg_add] at q
      dsimp only [w] at q
      linarith
    · next hp =>
      have eq : inc D 0 = fun _ => 0 := by funext s; simp [inc,incr]
      rw [no_weight hd z hp, zero_add, eq, avg_const, zero_add]
      exact ih

theorem cut_lower (hd : 0 ≤ D) (z : Nat → Nat) (x : Nat) (ps : List Nat) :
    (↑(max (siteCap D ps z x - 2*D) 0) : ℚ) ≤ cut D z x ps := by
  induction ps with
  | nil => simp [siteCap, cut, show 0 ≤ 2*D by omega]
  | cons p ps ih =>
    rw [cut, cap_step]
    split
    · exact cut_two hd z x ps _ (weight_bounds hd z x p).2
    · next hp => rw [no_weight hd z hp, drop_zero, zero_add, zero_add]; exact ih

end Erdos708.IntegralBound.CapShift
