import CappedGap

/-! A rational expectation over independent layer coins. We average by recursion,
so the denominators do not have to divide the scale of the LP vertex. -/
namespace Erdos708.IntegralBound.CapShift

def block (D : Int) (w n : Nat) := min D ((n : Int) * w)

theorem block_nonneg {D : Int} (hd : 0 ≤ D) (w n : Nat) : 0 ≤ block D w n :=
  le_min hd (mul_nonneg (by simp) (by simp))

theorem block_mono (D : Int) (w : Nat) : Monotone (block D w) :=
  fun _ _ h => min_le_min le_rfl (mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr h) (by simp))

def coin (D : Int) (w : Nat) : Nat → (Int → ℚ) → Int → ℚ
  | 0, f => f
  | n+1, f => fun t =>
    (coin D w n f t + coin D w n f (t + (block D w (n+1) - block D w n))) / 2

def avg (D : Int) (z : Nat → Nat) (x : Nat) : List Nat → (Int → ℚ) → ℚ
  | [], f => f 0
  | p :: ps, f => avg D z x ps (coin D (z p) (x.factorization p) f)

variable {D : Int} {w : Nat} {z : Nat → Nat} {x : Nat}

theorem coin_add (D : Int) (w n : Nat) (f g : Int → ℚ) :
    coin D w n (fun s => f s + g s) = fun s => coin D w n f s + coin D w n g s := by
  induction n with
  | zero => rfl
  | succ n ih => funext t; simp only [coin, ih]; ring

theorem coin_const (D : Int) (w n : Nat) (c : ℚ) :
    coin D w n (fun _ => c) = fun _ => c := by
  induction n with
  | zero => rfl
  | succ n ih => funext t; simp only [coin, ih]; ring

theorem coin_mono (D : Int) (w n : Nat) {f g : Int → ℚ} (h : ∀ t, f t ≤ g t) :
    ∀ t, coin D w n f t ≤ coin D w n g t := by
  induction n with
  | zero => exact h
  | succ n ih =>
    intro t
    simp only [coin]
    exact div_le_div_of_nonneg_right (add_le_add (ih _) (ih _)) (by norm_num)

theorem coin_rising (D : Int) (w : Nat) {f : Int → ℚ} (h : Monotone f) (n : Nat) :
    Monotone (coin D w n f) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    intro a b hab
    simp only [coin]
    exact div_le_div_of_nonneg_right (add_le_add (ih hab) (ih (by omega))) (by norm_num)

theorem coin_inc (D : Int) (w : Nat) {f : Int → ℚ} (h : Monotone f) (n : Nat) (s : Int) :
    coin D w n f s ≤ coin D w (n+1) f s := by
  have le : block D w n ≤ block D w (n+1) := block_mono D w (Nat.le_succ n)
  have ht := coin_rising D w h n
    (show s ≤ s + (block D w (n+1) - block D w n) by omega)
  rw [coin]
  linarith

theorem avg_add (D : Int) (z : Nat → Nat) (x : Nat) (ps : List Nat) (f g : Int → ℚ) :
    avg D z x ps (fun s => f s + g s) = avg D z x ps f + avg D z x ps g := by
  induction ps generalizing f g with
  | nil => rfl
  | cons p ps ih => simp only [avg, coin_add, ih]

theorem avg_const (D : Int) (z : Nat → Nat) (x : Nat) (ps : List Nat) (c : ℚ) :
    avg D z x ps (fun _ => c) = c := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp only [avg, coin_const, ih]

theorem avg_sub (D : Int) (z : Nat → Nat) (x : Nat) (ps : List Nat) (f g : Int → ℚ) :
    avg D z x ps (fun s => f s - g s) = avg D z x ps f - avg D z x ps g := by
  apply eq_sub_iff_add_eq.mpr
  rw [← avg_add]
  simp only [sub_add_cancel]

theorem avg_mono (D : Int) (z : Nat → Nat) (x : Nat) (ps : List Nat)
    {f g : Int → ℚ} (h : ∀ s, f s ≤ g s) : avg D z x ps f ≤ avg D z x ps g := by
  induction ps generalizing f g with
  | nil => exact h 0
  | cons p ps ih => exact ih (coin_mono D _ _ h)

theorem avg_nonneg (D : Int) (z : Nat → Nat) (x : Nat) (ps : List Nat)
    {f : Int → ℚ} (h : ∀ s, 0 ≤ f s) : 0 ≤ avg D z x ps f := by
  simpa only [avg_const] using avg_mono D z x ps (f := fun _ => 0) h

/-- A linear inequality for a pair of complementary block samples. -/
theorem coin_pair (hd : 0 ≤ D) (w n : Nat) (f g : Int → ℚ) (C : ℚ) (t u : Int)
    (h : ∀ s, 0 ≤ s → s ≤ block D w n → f (t+s) + g (u+(block D w n-s)) ≤ C) :
    coin D w n f t + coin D w n g u ≤ C := by
  induction n generalizing t u with
  | zero =>
    have bz : block D w 0 = 0 := by simp [block, hd]
    simpa only [coin, bz, sub_zero, add_zero] using h 0 le_rfl bz.ge
  | succ n ih =>
    let v := block D w (n+1) - block D w n
    have le : block D w n ≤ block D w (n+1) := block_mono D w (Nat.le_succ n)
    have a := ih t (u+v) (by
      intro s h0 hv
      rw [show u+v+(block D w n-s) = u+(block D w (n+1)-s) by dsimp [v]; omega]
      exact h s h0 (by omega))
    have b := ih (t+v) u (by
      intro s h0 hv
      have q := h (v+s) (by dsimp [v]; omega) (by dsimp [v]; omega)
      rw [show block D w (n+1)-(v+s) = block D w n-s by dsimp [v]; omega,
        ← add_assoc] at q
      exact q)
    simp only [coin]
    dsimp only [v] at a b
    linarith

theorem cap_cons (D : Int) (z : Nat → Nat) (x p : Nat) (ps : List Nat) :
    siteCap D (p::ps) z x = block D (z p) (x.factorization p) + siteCap D ps z x := rfl

theorem avg_pair (hd : 0 ≤ D) (z : Nat → Nat) (x : Nat) (ps : List Nat)
    (f g : Int → ℚ) (C : ℚ)
    (h : ∀ s, 0 ≤ s → s ≤ siteCap D ps z x → f s + g (siteCap D ps z x-s) ≤ C) :
    avg D z x ps f + avg D z x ps g ≤ C := by
  induction ps generalizing f g with
  | nil => simpa [siteCap, avg] using h 0 le_rfl (by simp [siteCap])
  | cons p ps ih =>
    rw [cap_cons] at h
    apply ih (coin D (z p) (x.factorization p) f) (coin D (z p) (x.factorization p) g)
    intro t h0 ht
    apply coin_pair hd
    intro s hs hle
    rw [show siteCap D ps z x-t+(block D (z p) (x.factorization p)-s) =
        block D (z p) (x.factorization p)+siteCap D ps z x-(t+s) by omega]
    exact h _ (by omega) (by omega)

end Erdos708.IntegralBound.CapShift
