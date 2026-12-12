import IntegralBoundStart

/-!
Section 3, second inequality in (5), with integer weights scaled by D.
A block may have several layers. A sample reports the sum of its retained
weights in each block. The sample space is a finite list with multiplicities.
-/
namespace Erdos708.IntegralBound

variable {α : Type}

/-- Accumulate full block increments evaluated at sampled prefix weights. -/
def sampleIncr (D : Int) (w s : α → Int) (u : Int) : List α → Int
  | [] => 0
  | a :: as => incr D (w a) u + sampleIncr D w s (u + s a) as

def complement (w s : α → Int) : α → Int := fun a => w a - s a

/-- Telescoping with initial total t and initial sampled part u. -/
theorem prefix_gap (D : Int) (w s : α → Int) (xs : List α)
    (hw : ∀ a ∈ xs, w a ≤ D) (hs : ∀ a ∈ xs, 0 ≤ s a ∧ s a ≤ w a)
    (t u : Int) (hu : 0 ≤ u) (hut : u ≤ t) :
    capped D (t + (xs.map w).sum) - capped D t ≤
      2 * (hinge D (t + (xs.map w).sum) - hinge D t) -
      sampleIncr D w s u xs - sampleIncr D w (complement w s) (t-u) xs := by
  induction xs generalizing t u with
  | nil => simp [sampleIncr]
  | cons a as ih =>
    have ha := hs a (by simp)
    have step := complement_gap D t u (w a) hu hut (by omega) (hw a (by simp))
    have tail := ih (fun b hb => hw b (by simp [hb]))
      (fun b hb => hs b (by simp [hb])) (t + w a) (u + s a) (by omega) (by omega)
    simp only [List.map_cons, List.sum_cons, sampleIncr, ← Int.add_assoc]
    rw [show t-u + complement w s a = t+w a-(u+s a) by unfold complement; omega]
    unfold incr at step ⊢
    omega

/-- Each complementary pair pays a full capped remainder. -/
theorem paired_gap (D : Int) (hD : 0 ≤ D) (w s : α → Int) (xs : List α)
    (hw : ∀ a ∈ xs, w a ≤ D) (hs : ∀ a ∈ xs, 0 ≤ s a ∧ s a ≤ w a) :
    sampleIncr D w s 0 xs + sampleIncr D w (complement w s) 0 xs ≤
      2 * hinge D (xs.map w).sum - capped D (xs.map w).sum := by
  have h := prefix_gap D w s xs hw hs 0 0 (by omega) (by omega)
  have hz : hinge D 0 = 0 := by unfold hinge; omega
  have cz : capped D 0 = 0 := by unfold capped; rw [hz]; omega
  simp only [Int.zero_add, Int.sub_zero, hz, cz] at h
  omega

private theorem perm_sum_int {xs ys : List Int} (hp : xs.Perm ys) :
    xs.sum = ys.sum := by
  induction hp with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap => simp only [List.sum_cons]; omega
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Pointwise sampling remainder after clearing the denominator of the
uniform average. Closure under complementation is equality of multisets,
so no independence of the sampled block totals is needed. -/
theorem sampling_gap (D : Int) (hD : 0 ≤ D) (w : α → Int) (xs : List α)
    (hw : ∀ a ∈ xs, w a ≤ D) (samples : List (α → Int))
    (hs : ∀ s ∈ samples, ∀ a ∈ xs, 0 ≤ s a ∧ s a ≤ w a)
    (symm : (samples.map (complement w)).Perm samples) :
    2 * (samples.map (fun s => sampleIncr D w s 0 xs)).sum ≤
      (samples.length : Int) * (2 * hinge D (xs.map w).sum - capped D (xs.map w).sum) := by
  let C := fun s => sampleIncr D w s 0 xs
  let B := 2 * hinge D (xs.map w).sum - capped D (xs.map w).sum
  have pairs : (samples.map C).sum + ((samples.map (complement w)).map C).sum ≤
      (samples.length : Int) * B := by
    clear symm
    induction samples with
    | nil => simp
    | cons s rest ih =>
      have step : C s + C (complement w s) ≤ B :=
        paired_gap D hD w s xs hw (hs s (by simp))
      have tail := ih (fun r hr => hs r (by simp [hr]))
      simp only [List.map_cons, List.sum_cons, List.length_cons, Int.natCast_succ,
        Int.add_mul, Int.one_mul]
      omega
  rw [perm_sum_int (symm.map C)] at pairs
  change 2 * (samples.map C).sum ≤ (samples.length : Int) * B
  omega

#print axioms prefix_gap
#print axioms paired_gap
#print axioms sampling_gap
end Erdos708.IntegralBound
