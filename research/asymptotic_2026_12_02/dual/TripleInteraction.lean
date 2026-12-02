import Std
import Lean

namespace Erdos708.TripleInteraction

def positive (x : Rat) : Rat := max 0 x

def interaction (c h l : Rat) : Rat :=
  positive (h+l-c)-positive (h-c)-positive (l-c)

theorem positive_nonneg (x : Rat) : 0 ≤ positive x := by unfold positive; grind

theorem interaction_le_hinge (c h l : Rat) :
    interaction c h l ≤ positive (h+l-c) := by
  have a := positive_nonneg (h-c)
  have b := positive_nonneg (l-c)
  unfold interaction
  grind

theorem interaction_le_right (c h l : Rat) (hl : 0 ≤ l) :
    interaction c h l ≤ l := by
  have p := positive_nonneg (l-c)
  unfold interaction positive at *
  grind

theorem interaction_symm (c h l : Rat) :
    interaction c h l = interaction c l h := by unfold interaction; grind

def charge (d h l : Rat) : Rat :=
  (1-d)*h*l+l*positive (h-1)+h*positive (l-1)

theorem charge_nonneg {d h l : Rat}
    (hd : d ≤ 1) (hh : 0 ≤ h) (hl : 0 ≤ l) :
    0 ≤ charge d h l := by
  have d' : 0 ≤ 1-d := by grind
  have a := Rat.mul_nonneg (Rat.mul_nonneg d' hh) hl
  have b := Rat.mul_nonneg hl (positive_nonneg (h-1))
  have c := Rat.mul_nonneg hh (positive_nonneg (l-1))
  unfold charge
  grind

theorem charge_symm (d h l : Rat) : charge d h l = charge d l h := by
  unfold charge
  grind

theorem interaction_small_small {d h l : Rat} (hd : 0 ≤ d) (hd' : d ≤ 1)
    (hh : 0 ≤ h) (hl : 0 ≤ l) (hs : h ≤ 1) (ls : l ≤ 1) :
    interaction (1+d) h l ≤ charge d h l := by
  have const := charge_nonneg hd' hh hl
  have upper := interaction_le_hinge (1+d) h l
  have prod : h*l ≤ 1 := by
    have p := Rat.mul_le_mul_of_nonneg_right hs hl
    grind
  have p := Rat.mul_nonneg (show 0 ≤ 1-h by grind) (show 0 ≤ 1-l by grind)
  have q := Rat.mul_nonneg hd (show 0 ≤ 1-h*l by grind)
  have rw₁ : positive (h-1) = 0 := by unfold positive; grind
  have rw₂ : positive (l-1) = 0 := by unfold positive; grind
  have lower : h+l-(1+d) ≤ charge d h l := by
    unfold charge
    rw [rw₁, rw₂]
    grind
  have lower' : positive (h+l-(1+d)) ≤ charge d h l := by unfold positive; grind
  exact Rat.le_trans upper lower'

theorem interaction_large_small {d h l : Rat} (hd : 0 ≤ d) (hd' : d ≤ 1)
    (hh : 1 ≤ h) (hl : 0 ≤ l) (ls : l ≤ 1) :
    interaction (1+d) h l ≤ charge d h l := by
  have nn : 0 ≤ h := by grind
  have const := charge_nonneg hd' nn hl
  have rw₁ : positive (h-1) = h-1 := by unfold positive; grind
  have rw₂ : positive (l-1) = 0 := by unfold positive; grind
  by_cases top : 1+d ≤ h
  · have a := Rat.mul_nonneg hd (show 0 ≤ 1-d by grind)
    have b := Rat.mul_nonneg (show 0 ≤ 2-d by grind) (show 0 ≤ h-(1+d) by grind)
    have c : 0 ≤ (2-d)*h-2 := by grind
    have p := Rat.mul_nonneg c hl
    have lower : l ≤ charge d h l := by unfold charge; rw [rw₁, rw₂]; grind
    exact Rat.le_trans (interaction_le_right (1+d) h l hl) lower
  · have p := Rat.mul_nonneg (show 0 ≤ 1-l by grind) (show 0 ≤ 1+d-h by grind)
    have q := Rat.mul_nonneg (show 0 ≤ 1-d by grind) (show 0 ≤ h-1 by grind)
    have r := Rat.mul_nonneg hl q
    have lower : h+l-(1+d) ≤ charge d h l := by unfold charge; rw [rw₁, rw₂]; grind
    have lower' : positive (h+l-(1+d)) ≤ charge d h l := by unfold positive; grind
    exact Rat.le_trans (interaction_le_hinge (1+d) h l) lower'

theorem interaction_large_large {d h l : Rat} (hd' : d ≤ 1)
    (hh : 1 ≤ h) (hl : 1 ≤ l) :
    interaction (1+d) h l ≤ charge d h l := by
  have const := charge_nonneg hd' (show 0 ≤ h by grind) (show 0 ≤ l by grind)
  have p := Rat.mul_nonneg (show 0 ≤ 1-d by grind) (show 0 ≤ h+l-2 by grind)
  have q := Rat.mul_nonneg (show 0 ≤ h-1 by grind) (show 0 ≤ l-1 by grind)
  have r := Rat.mul_nonneg (show 0 ≤ 3-d by grind) q
  have rw₁ : positive (h-1) = h-1 := by unfold positive; grind
  have rw₂ : positive (l-1) = l-1 := by unfold positive; grind
  have lower : h+l-(1+d) ≤ charge d h l := by unfold charge; rw [rw₁, rw₂]; grind
  have lower' : positive (h+l-(1+d)) ≤ charge d h l := by unfold positive; grind
  exact Rat.le_trans (interaction_le_hinge (1+d) h l) lower'

theorem interaction_bound {d h l : Rat} (hd : 0 ≤ d) (hd' : d ≤ 1)
    (hh : 0 ≤ h) (hl : 0 ≤ l) : interaction (1+d) h l ≤ charge d h l := by
  by_cases hsmall : h ≤ 1
  · by_cases lsmall : l ≤ 1
    · exact interaction_small_small hd hd' hh hl hsmall lsmall
    · rw [interaction_symm, charge_symm]
      exact interaction_large_small hd hd' (by grind) hh hsmall
  · by_cases lsmall : l ≤ 1
    · exact interaction_large_small hd hd' (by grind) hl lsmall
    · exact interaction_large_large hd' (by grind) (by grind)

def pairs : List Rat → Rat
  | [] => 0
  | x :: xs => x * xs.sum + pairs xs

theorem list_sum_nonneg {v : List Rat} (h : ∀ x ∈ v, 0 ≤ x) : 0 ≤ v.sum := by
  induction v with
  | nil => simp
  | cons x xs ih =>
    have hx := h x (by simp)
    have hs := ih (fun y hy => h y (by simp [hy]))
    simp only [List.sum_cons]
    grind

theorem list_pairs_nonneg {v : List Rat} (h : ∀ x ∈ v, 0 ≤ x) : 0 ≤ pairs v := by
  induction v with
  | nil => simp [pairs]
  | cons x xs ih =>
    have hx := h x (by simp)
    have hs : ∀ y ∈ xs, 0 ≤ y := fun y hy => h y (by simp [hy])
    have hp := Rat.mul_nonneg hx (list_sum_nonneg hs)
    have hn := ih hs
    simp only [pairs]
    grind

theorem bonferroni {v : List Rat} (h : ∀ x ∈ v, 0 ≤ x ∧ x ≤ 1) :
    v.sum-pairs v ≤ 1 := by
  induction v with
  | nil => simp [pairs]; grind
  | cons x xs ih =>
    have hx := h x (by simp)
    have hs : ∀ y ∈ xs, 0 ≤ y ∧ y ≤ 1 := fun y hy => h y (by simp [hy])
    have hpre := ih hs
    have hp := list_pairs_nonneg (fun y hy => (hs y hy).1)
    simp only [List.sum_cons, pairs]
    by_cases small : xs.sum ≤ 1
    · have prod := Rat.mul_nonneg (show 0 ≤ 1-x by grind) (show 0 ≤ 1-xs.sum by grind)
      grind
    · have prod := Rat.mul_nonneg hx.1 (show 0 ≤ xs.sum-1 by grind)
      grind

theorem pair_majorant {v : List Rat} (h : ∀ x ∈ v, 0 ≤ x ∧ x ≤ 1) :
    positive (v.sum-1) ≤ pairs v := by
  have hn := list_pairs_nonneg (fun x hx => (h x hx).1)
  have hB := bonferroni h
  unfold positive
  grind

/-- A weighted quadratic mixed interaction at the source threshold is
    covered by pairs with coefficient 1-d and by two kinds of triples. -/
theorem mixed_pair_triangle {d : Rat}
    (h l : List Rat) (hd : 0 ≤ d) (hd' : d ≤ 1)
    (hh : ∀ x ∈ h, 0 ≤ x ∧ x ≤ 1) (hl : ∀ x ∈ l, 0 ≤ x ∧ x ≤ 1) :
    interaction (1+d) h.sum l.sum ≤
      (1-d)*h.sum*l.sum + l.sum*pairs h + h.sum*pairs l := by
  have a := list_sum_nonneg (fun x hx => (hh x hx).1)
  have b := list_sum_nonneg (fun x hx => (hl x hx).1)
  have point := interaction_bound hd hd' a b
  have majH := Rat.mul_le_mul_of_nonneg_left (pair_majorant hh) b
  have majL := Rat.mul_le_mul_of_nonneg_left (pair_majorant hl) a
  unfold charge at point
  grind

def triples : List Rat → Rat
  | [] => 0
  | x :: xs => x * pairs xs + triples xs

theorem list_triples_nonneg {v : List Rat} (h : ∀ x ∈ v, 0 ≤ x) :
    0 ≤ triples v := by
  induction v with
  | nil => simp [triples]
  | cons x xs ih =>
    have hx := h x (by simp)
    have hs : ∀ y ∈ xs, 0 ≤ y := fun y hy => h y (by simp [hy])
    have hp := Rat.mul_nonneg hx (list_pairs_nonneg hs)
    have hn := ih hs
    simp only [triples]
    grind

theorem half_pairs {v : List Rat} (h : ∀ x ∈ v, 0 ≤ x ∧ 2*x ≤ 1) :
    v.sum-1/2 ≤ 2*pairs v := by
  induction v with
  | nil => simp [pairs]; grind
  | cons x xs ih =>
    have hx := h x (by simp)
    have hs : ∀ y ∈ xs, 0 ≤ y ∧ 2*y ≤ 1 := fun y hy => h y (by simp [hy])
    have hpre := ih hs
    have hp := list_pairs_nonneg (fun y hy => (hs y hy).1)
    simp only [List.sum_cons, pairs]
    by_cases small : xs.sum ≤ 1/2
    · have prod := Rat.mul_nonneg (show 0 ≤ 1-2*x by grind) (show 0 ≤ 1/2-xs.sum by grind)
      grind
    · have prod := Rat.mul_nonneg hx.1 (show 0 ≤ 2*xs.sum-1 by grind)
      grind

theorem half_triples {v : List Rat} (h : ∀ x ∈ v, 0 ≤ x ∧ 2*x ≤ 1) :
    positive (v.sum-1) ≤ 4*triples v := by
  induction v with
  | nil => simp [triples, positive]; grind
  | cons x xs ih =>
    have hx := h x (by simp)
    have hs : ∀ y ∈ xs, 0 ≤ y ∧ 2*y ≤ 1 := fun y hy => h y (by simp [hy])
    have hpair := half_pairs hs
    have htri := list_triples_nonneg (fun y hy => (hs y hy).1)
    have hpre := ih hs
    have hsumPairs := list_pairs_nonneg (fun y hy => (hs y hy).1)
    have pro := Rat.mul_nonneg hx.1 hsumPairs
    simp only [List.sum_cons, triples]
    by_cases small : xs.sum ≤ 1/2
    · unfold positive
      grind
    · by_cases large : 1 ≤ xs.sum
      · have mix : 1 ≤ 4*pairs xs := by grind
        have prod := Rat.mul_le_mul_of_nonneg_left mix hx.1
        unfold positive at *
        grind
      · have prod := Rat.mul_le_mul_of_nonneg_left hpair hx.1
        have square := Rat.mul_nonneg (show 0 ≤ 1-2*x by grind) (show 0 ≤ 1-xs.sum by grind)
        unfold positive at *
        grind

/-- A source row with one heavy price needs at least three light prices
    before it can contribute mixed excess at threshold two. -/
theorem mixed_pair_quartic {d : Rat}
    (h l : List Rat) (hd : 0 ≤ d) (hd' : d ≤ 1)
    (hh : ∀ x ∈ h, 0 ≤ x ∧ x ≤ 1) (hl : ∀ x ∈ l, 0 ≤ x ∧ 2*x ≤ 1) :
    interaction (1+d) h.sum l.sum ≤
      (1-d)*h.sum*l.sum + l.sum*pairs h + 4*h.sum*triples l := by
  have a := list_sum_nonneg (fun x hx => (hh x hx).1)
  have b := list_sum_nonneg (fun x hx => (hl x hx).1)
  have point := interaction_bound hd hd' a b
  have majH := Rat.mul_le_mul_of_nonneg_left (pair_majorant hh) b
  have majL := Rat.mul_le_mul_of_nonneg_left (half_triples hl) a
  unfold charge at point
  grind

theorem split_band_reserve_constants :
    ((2*(121/200 : Rat)-1)/(121/200)^2)*(1/2-(107/100)*(31/100)/3) > 1/2000 ∧
      (121/200 : Rat)/4000 = 121/800000 := by cbv <;> simp

def tinyRate : Rat := 1/1000

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem rooted_local_counterexample_constants :
    (1-(1-693*tinyRate)*(1-tinyRate)^574)+(1-(1-tinyRate)^575) <
      1267*tinyRate ∧
    0 < 3-1267*tinyRate ∧ 3 < (3-1267*tinyRate)^2 := by decide +kernel

#print axioms rooted_local_counterexample_constants
#print axioms mixed_pair_triangle
#print axioms mixed_pair_quartic
#print axioms split_band_reserve_constants

end Erdos708.TripleInteraction
