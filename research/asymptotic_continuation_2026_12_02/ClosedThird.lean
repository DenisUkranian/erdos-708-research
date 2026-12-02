import Std
import Lean

/-!
Endpoint-preserving rounding of a positive price floor of one third.
A fixed tie at price one third paired with price two thirds is retained.
The theorem is for rows with arbitrary finite multiplicity.
-/
namespace Erdos708.ClosedThird

def admissible (w : Rat) : Prop := 1/3 ≤ w ∧ w ≤ 1

def round (w : Rat) : Rat :=
  if w = 1/3 ∨ w = 2/3 then w else if w < 2/3 then 1/2 else 1

def loss (w z : Rat) : Rat := max 0 (w-1) - z*(w-1)

def activity (w z : Rat) : Prop :=
    0 ≤ z ∧ z ≤ 1 ∧ (w < 1 → z = 0) ∧ (1 < w → z = 1)

def aligned (w v : Rat) : Prop :=
    (w < 1 ∧ v ≤ 1) ∨ (1 < w ∧ 1 ≤ v) ∨ (w = 1 ∧ v = 1)

theorem round_floor (w : Rat) (_h : admissible w) :
    1/3 ≤ round w := by
  unfold round
  split <;> (try split) <;> grind

theorem round_alphabet (w : Rat) :
    round w = 1/3 ∨ round w = 1/2 ∨ round w = 2/3 ∨ round w = 1 := by
  unfold round
  split <;> (try split) <;> grind

theorem single (w : Rat) (h : admissible w) :
    aligned w (round w) := by
  unfold admissible at h
  unfold aligned round
  split <;> (try split) <;> grind

theorem pair (w v : Rat) (h : admissible w) (k : admissible v) :
    aligned (w+v) (round w+round v) := by
  unfold admissible at h k
  unfold aligned round
  by_cases hw : w = 1/3 ∨ w = 2/3
  · rw [if_pos hw]
    by_cases hv : v = 1/3 ∨ v = 2/3
    · rw [if_pos hv]
      grind
    · rw [if_neg hv]
      split <;> grind
  · rw [if_neg hw]
    by_cases hv : v = 1/3 ∨ v = 2/3
    · rw [if_pos hv]
      split <;> grind
    · rw [if_neg hv]
      split <;> split <;> grind

theorem triple (a b c : Rat) (ha : admissible a) (hb : admissible b) (hc : admissible c) :
    aligned (a+b+c) (round a+round b+round c) := by
  have ha' := round_floor a ha
  have hb' := round_floor b hb
  have hc' := round_floor c hc
  unfold admissible at ha hb hc
  unfold aligned
  by_cases h : a+b+c = 1
  · have a1 : a = 1/3 := by grind
    have b1 : b = 1/3 := by grind
    have c1 : c = 1/3 := by grind
    simp [a1,b1,c1,round]
    grind
  · grind

theorem sum_nonnegative (l : List Rat) (hl : ∀ w ∈ l, 0 ≤ w) :
    0 ≤ l.sum := by
  induction l with
  | nil => decide
  | cons a t ih =>
    have head : 0 ≤ a := hl _ (by simp)
    have tail : ∀ w ∈ t, 0 ≤ w := by
      intro w hw
      exact hl _ (List.mem_cons_of_mem _ hw)
    simp only [List.sum_cons]
    have := ih tail
    grind

theorem row (l : List Rat) (hl : ∀ w ∈ l, admissible w) :
    aligned l.sum ((l.map round).sum) := by
  match l with
  | [] =>
    simp only [List.sum_nil,List.map_nil,aligned]
    grind
  | [a] =>
    simpa [Rat.add_zero] using single a (hl a (by simp))
  | [a,b] =>
    simpa [Rat.add_zero] using pair a b (hl a (by simp)) (hl b (by simp))
  | [a,b,c] =>
    have h := triple a b c (hl a (by simp)) (hl b (by simp)) (hl c (by simp))
    simpa [Rat.add_assoc, Rat.add_zero] using h
  | a::b::c::d::tail =>
    have ha := hl a (by simp)
    have hb := hl b (by simp)
    have hc := hl c (by simp)
    have hd := hl d (by simp)
    have ha' := round_floor a ha
    have hb' := round_floor b hb
    have hc' := round_floor c hc
    have hd' := round_floor d hd
    have h0 : 0 ≤ tail.sum := by
      apply sum_nonnegative
      intro w hw
      have hw' := hl w (by simp [hw])
      unfold admissible at hw'
      grind
    have h1 : 0 ≤ (tail.map round).sum := by
      apply sum_nonnegative
      intro w hw
      rcases List.mem_map.mp hw with ⟨v, hv, rfl⟩
      have hv' := hl v (by simp [hv])
      have := round_floor v hv'
      grind
    simp only [List.sum_cons, List.map_cons]
    unfold aligned admissible at *
    grind

theorem alignment_loss (w v z : Rat) (h : aligned w v) (hz : activity w z) :
    loss v z = 0 := by
  unfold aligned at h
  unfold activity at hz
  unfold loss
  grind

theorem rounded_row_loss (l : List Rat) (z : Rat)
    (hl : ∀ w ∈ l, admissible w) (hz : activity l.sum z) :
    loss ((l.map round).sum) z = 0 :=
  alignment_loss _ _ _ (row l hl) hz

theorem exact_endpoints_at_tie (z : Rat) :
    loss (1/2+1/3) z = z/6 ∧ loss (1+1/3) z = (1-z)/3 := by
  unfold loss
  grind

theorem endpoint_min (total selected : Rat) :
    min (selected/6) ((total-selected)/3) ≤ total/9 := by
  grind

#print axioms exact_endpoints_at_tie
#print axioms endpoint_min
#print axioms row
#print axioms rounded_row_loss

end Erdos708.ClosedThird
