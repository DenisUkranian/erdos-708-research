import Std
import Lean

namespace Erdos708.ConvexGluing

def pos (s : Rat) : Rat := max s 0
def mix (l x y : Rat) : Rat := (1-l)*x + l*y

theorem mix_nonneg {l x y : Rat} (hl : 0 ≤ l) (hl' : l ≤ 1)
    (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ mix l x y := by
  have A := Rat.mul_nonneg (show 0 ≤ 1-l by grind) hx
  have B := Rat.mul_nonneg hl hy
  unfold mix
  grind

theorem mix_mono {l x y X Y : Rat} (hl : 0 ≤ l) (hl' : l ≤ 1)
    (hx : x ≤ X) (hy : y ≤ Y) : mix l x y ≤ mix l X Y := by
  have A := Rat.mul_le_mul_of_nonneg_left hx (show 0 ≤ 1-l by grind)
  have B := Rat.mul_le_mul_of_nonneg_left hy hl
  unfold mix
  grind

theorem mix_shift (l x y s : Rat) : mix l x y-s = mix l (x-s) (y-s) := by
  unfold mix
  grind

theorem hinge_convex {l x y : Rat} (hl : 0 ≤ l) (hl' : l ≤ 1) (s : Rat) :
    pos (mix l x y-s) ≤ mix l (pos (x-s)) (pos (y-s)) := by
  rw [mix_shift]
  unfold pos
  have A := mix_mono hl hl' (show x-s ≤ max (x-s) 0 by grind) (show y-s ≤ max (y-s) 0 by grind)
  have B := mix_nonneg hl hl' (show 0 ≤ max (x-s) 0 by grind) (show 0 ≤ max (y-s) 0 by grind)
  grind

theorem hinge_chamber {l x y s : Rat} (hl : 0 ≤ l) (hl' : l ≤ 1)
    (same : (x ≤ s ∧ y ≤ s) ∨ (s ≤ x ∧ s ≤ y)) :
    pos (mix l x y-s) = mix l (pos (x-s)) (pos (y-s)) := by
  rcases same with h | h
  · have A := mix_mono hl hl' h.1 h.2
    unfold pos mix at *
    grind
  · have A := mix_mono hl hl' h.1 h.2
    unfold pos mix at *
    grind

/-- The price bounds are in units one. The case b=1/2 is homogeneous. -/
theorem price_representation {a b w : Rat}
    (hhalf : 1 < 2*b) (hb : b ≤ 1) (hspread : 2*b+1 ≤ 4*a)
    (hw : a ≤ w) (hw' : w ≤ b) :
    0 ≤ 2*b-1 ∧ 2*b-1 ≤ 1 ∧
    ∃ v : Rat, 3 ≤ 4*v ∧ v ≤ 1 ∧ w = mix (2*b-1) (1/2) v := by
  let l := 2*b-1
  have hpos : 0 < l := by unfold l; grind
  let v := (w-(1-l)/2)/l
  have hidentity : v*l = w-(1-l)/2 := Rat.div_mul_cancel (Rat.ne_of_gt hpos)
  refine ⟨by grind, by grind, v, ?_, ?_, ?_⟩
  · apply Classical.byContradiction
    intro bad
    have hlt : 4*v < 3 := by grind
    have hmul := Rat.mul_lt_mul_of_pos_right hlt hpos
    unfold l at *
    grind
  · apply Classical.byContradiction
    intro bad
    have hlt : 1 < v := by grind
    have hmul := Rat.mul_lt_mul_of_pos_right hlt hpos
    unfold l at *
    grind
  · unfold mix l at *
    grind

/-- The price bounds are in units one. The case b=1/2 is homogeneous. -/
theorem price_representation64 {a b w : Rat}
    (hhalf : 1 < 2*b) (hb : b ≤ 1) (hspread : 7*b+9 ≤ 25*a)
    (hw : a ≤ w) (hw' : w ≤ b) :
    0 ≤ 2*b-1 ∧ 2*b-1 ≤ 1 ∧
    ∃ v : Rat, 16 ≤ 25*v ∧ v ≤ 1 ∧ w = mix (2*b-1) (1/2) v := by
  let l := 2*b-1
  have hpos : 0 < l := by unfold l; grind
  let v := (w-(1-l)/2)/l
  have hidentity : v*l = w-(1-l)/2 := Rat.div_mul_cancel (Rat.ne_of_gt hpos)
  refine ⟨by grind, by grind, v, ?_, ?_, ?_⟩
  · apply Classical.byContradiction
    intro bad
    have hlt : 25*v < 16 := by grind
    have hmul := Rat.mul_lt_mul_of_pos_right hlt hpos
    unfold l at *
    grind
  · apply Classical.byContradiction
    intro bad
    have hlt : 1 < v := by grind
    have hmul := Rat.mul_lt_mul_of_pos_right hlt hpos
    unfold l at *
    grind
  · unfold mix l at *
    grind

/-- Any mask containing at least two supported labels has both branch loads
    at least one. At zero and one label both are at most one. -/
theorem mask_chamber {n : Nat} {v : Rat}
    (hlo : (n : Rat)/2 ≤ v) (hhi : v ≤ (n : Rat)) :
    ((n : Rat)/2 ≤ 1 ∧ v ≤ 1) ∨ (1 ≤ (n : Rat)/2 ∧ 1 ≤ v) := by
  cases n with
  | zero => left; grind
  | succ n =>
    cases n with
    | zero => left; grind
    | succ n => right; grind

/-- If an interior convex combination has total price one and zero
    expected target hinge, each of the two branch totals equals one. -/
theorem tight_mask {l x y : Rat} (hl : 0 < l) (hr : l < 1)
    (heq : mix l x y = 1) (emptyCost : mix l (pos (x-1)) (pos (y-1)) = 0) :
    x = 1 ∧ y = 1 := by
  have h1 : 0 < 1-l := by grind
  have p0x : 0 ≤ pos (x-1) := by unfold pos; grind
  have p0y : 0 ≤ pos (y-1) := by unfold pos; grind
  have m0x := Rat.mul_nonneg (Rat.le_of_lt h1) p0x
  have m0y := Rat.mul_nonneg (Rat.le_of_lt hl) p0y
  have z1 : pos (x-1) = 0 := by
    apply Classical.byContradiction
    intro bad
    have hp := Rat.mul_pos h1 (Rat.lt_of_le_of_ne p0x (Ne.symm bad))
    unfold mix at emptyCost
    grind
  have z2 : pos (y-1) = 0 := by
    apply Classical.byContradiction
    intro bad
    have hp := Rat.mul_pos hl (Rat.lt_of_le_of_ne p0y (Ne.symm bad))
    unfold mix at emptyCost
    grind
  have hx : x ≤ 1 := by unfold pos at z1; grind
  have hy : y ≤ 1 := by unfold pos at z2; grind
  have mx := Rat.mul_le_mul_of_nonneg_left hx (Rat.le_of_lt h1)
  have my := Rat.mul_le_mul_of_nonneg_left hy (Rat.le_of_lt hl)
  constructor
  · apply Classical.byContradiction
    intro bad
    have hp := Rat.mul_lt_mul_of_pos_left (Rat.lt_of_le_of_ne hx bad) h1
    unfold mix at heq
    grind
  · apply Classical.byContradiction
    intro bad
    have hp := Rat.mul_lt_mul_of_pos_left (Rat.lt_of_le_of_ne hy bad) hl
    unfold mix at heq
    grind

/-- Four light labels and one heavy label are fixed by their five
    tight masks, so there is no nontrivial lossless chamber gluing. -/
theorem quarter_vertex {a b c d h : Rat} (s : a+b+c+d = 1)
    (p₁ : h+a=1) (p₂ : h+b=1) (p₃ : h+c=1) (p₄ : h+d=1) :
    4*a=1 ∧ 4*b=1 ∧ 4*c=1 ∧ 4*d=1 ∧ 4*h=3 := by grind

#print axioms tight_mask
#print axioms quarter_vertex
#print axioms hinge_convex
#print axioms hinge_chamber
#print axioms price_representation
#print axioms mask_chamber
#print axioms price_representation64
end Erdos708.ConvexGluing
