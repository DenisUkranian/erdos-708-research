import Std
import Lean

namespace GeometryPair

-- A label stores its price, followed by its nonnegative cost.
abbrev Label := Rat × Rat

def total (f : Label → Rat) : List Label → Rat
  | [] => 0
  | v :: vs => f v + total f vs

def pair : List Label → Rat
  | [] => 0
  | v :: vs => v.1 * total Prod.fst vs + pair vs

def squares (vs : List Label) := total (fun v => v.1 * v.1) vs

def incidence (load : Rat) (vs : List Label) :=
  total (fun v => v.2 * (v.1 * (load - v.1))) vs

theorem total_nonneg (vs : List Label) (f : Label → Rat)
    (hn : ∀ v ∈ vs, 0 ≤ f v) : 0 ≤ total f vs := by
  induction vs with
  | nil => simp [total]
  | cons u vs ih =>
    have hu := hn u (by simp)
    have ht := ih (fun v hv => hn v (by simp [hv]))
    simp only [total]
    grind

theorem price_le_sum (xs : List Label) (z : Label)
    (hn : ∀ v ∈ xs, 0 ≤ v.1) (hz : z ∈ xs) : z.1 ≤ total Prod.fst xs := by
  induction xs with
  | nil => simp at hz
  | cons v xs ih =>
    have ht : ∀ u ∈ xs, 0 ≤ u.1 := fun u hu => hn u (by simp [hu])
    have hv := hn v (by simp)
    rcases List.mem_cons.mp hz with e | e
    · have hs := total_nonneg xs Prod.fst ht
      subst z
      simp only [total]
      grind
    · have he := ih ht e
      simp only [total]
      grind

theorem square_expansion (xs : List Label) :
    total Prod.fst xs * total Prod.fst xs = squares xs + 2 * pair xs := by
  induction xs with
  | nil => cbv
  | cons v xs ih =>
    simp only [squares] at ih ⊢
    simp only [total, pair]
    grind

theorem priced_sum_cap (xs : List Label) (f : Label → Rat) (cap : Rat)
    (hf : ∀ v ∈ xs, f v ≤ cap) (hp : ∀ v ∈ xs, 0 ≤ v.2) :
    total (fun v => v.2 * f v) xs ≤ total Prod.snd xs * cap := by
  induction xs with
  | nil => simp [total]
  | cons u xs ih =>
    have h := hf u (by simp)
    have hp' := hp u (by simp)
    have ht := ih (fun v hv => hf v (by simp [hv])) (fun v hv => hp v (by simp [hv]))
    have he := Rat.mul_nonneg hp' (show 0 ≤ cap - f u by grind)
    simp only [total]
    grind

theorem square_price_cap (h : Rat) (xs : List Label)
    (hb : ∀ v ∈ xs, 0 ≤ v.1 ∧ v.1 ≤ h) :
    squares xs ≤ h * total Prod.fst xs := by
  induction xs with
  | nil => simp [squares, total]
  | cons u xs ih =>
    have hu := hb u (by simp)
    have ht := ih (fun v hv => hb v (by simp [hv]))
    have he := Rat.mul_nonneg hu.1 (show 0 ≤ h-u.1 by grind)
    simp only [squares] at ht ⊢
    simp only [total]
    grind

-- The head is a price maximum. Grouping unordered pairs by each incident
-- vertex identifies the incidence term with Σᵢ<ⱼ (costᵢ+costⱼ) priceᵢ priceⱼ.
theorem feasible_pair_bound (u : Label) (xs : List Label)
    (hu : 0 ≤ u.1) (hb : ∀ v ∈ xs, 0 ≤ v.1 ∧ v.1 ≤ u.1)
    (hc : ∀ v ∈ u :: xs, 0 ≤ v.2) (budget : total Prod.snd (u :: xs) ≤ 1) :
    total Prod.fst xs * total Prod.fst xs ≤
      2 * pair (u :: xs) - incidence (total Prod.fst (u :: xs)) (u :: xs) := by
  let r := total Prod.fst xs
  have hn : ∀ v ∈ xs, 0 ≤ v.1 := fun v hv => (hb v hv).1
  have hr : 0 ≤ r := total_nonneg xs Prod.fst hn
  have hh : 0 ≤ u.1 * r := Rat.mul_nonneg hu hr
  have hi : ∀ v ∈ u :: xs, v.1 * ((u.1 + r) - v.1) ≤ u.1 * r := by
    intro v hv
    rcases List.mem_cons.mp hv with he | he
    · subst v
      grind
    · have hb' := (hb v he).2
      have hz : v.1 ≤ r := price_le_sum xs v hn he
      have hm := Rat.mul_nonneg (show 0 ≤ u.1-v.1 by grind) (show 0 ≤ r-v.1 by grind)
      grind
  have hi' := priced_sum_cap (u :: xs) (fun v => v.1 * ((u.1+r)-v.1)) (u.1*r) hi hc
  have hp := Rat.mul_nonneg (show 0 ≤ 1 - total Prod.snd (u :: xs) by grind) hh
  have hb' := square_price_cap u.1 xs hb
  have he := square_expansion xs
  change r*r ≤ 2*(u.1*r + pair xs) -
    total (fun v => v.2*(v.1*((u.1+r)-v.1))) (u :: xs)
  change squares xs ≤ u.1*r at hb'
  change r*r = squares xs + 2*pair xs at he
  grind

-- The pairwise penalty, stored directly as a sum over unordered pairs.
def pairCost : List Label → Rat
  | [] => 0
  | u :: xs => total (fun v => (u.2+v.2)*u.1*v.1) xs + pairCost xs

theorem incidence_shift (xs : List Label) (load c : Rat) :
    incidence (load+c) xs = incidence load xs + c*total (fun v => v.2*v.1) xs := by
  induction xs with
  | nil => simp [incidence, total] <;> grind
  | cons v xs ih =>
    simp only [incidence] at ih ⊢
    simp only [total]
    grind

theorem incident_edge_sum (u : Label) (xs : List Label) :
    total (fun v => (u.2+v.2)*u.1*v.1) xs =
      u.2*u.1*total Prod.fst xs + u.1*total (fun v => v.2*v.1) xs := by
  induction xs with
  | nil => simp [total] <;> grind
  | cons v xs ih => simp only [total]; grind

theorem marked_double_count (xs : List Label) :
    pairCost xs = incidence (total Prod.fst xs) xs := by
  induction xs with
  | nil => cbv
  | cons v xs ih =>
    let r := total Prod.fst xs
    have h₁ := incidence_shift xs r v.1
    have h₂ := incident_edge_sum v xs
    change pairCost xs = incidence r xs at ih
    change total (fun w => (v.2+w.2)*v.1*w.1) xs =
      v.2*v.1*r + v.1*total (fun w => w.2*w.1) xs at h₂
    change total (fun w => (v.2+w.2)*v.1*w.1) xs + pairCost xs =
      v.2*(v.1*((v.1+r)-v.1)) + incidence (v.1+r) xs
    rw [show v.1+r = r+v.1 by grind]
    grind

theorem weighted_pair_square (u : Label) (xs : List Label)
    (hu : 0 ≤ u.1) (hb : ∀ v ∈ xs, 0 ≤ v.1 ∧ v.1 ≤ u.1)
    (hc : ∀ v ∈ u :: xs, 0 ≤ v.2) (budget : total Prod.snd (u :: xs) ≤ 1) :
    total Prod.fst xs * total Prod.fst xs ≤
      2 * pair (u :: xs) - pairCost (u :: xs) := by
  rw [marked_double_count]
  exact feasible_pair_bound u xs hu hb hc budget

#print axioms weighted_pair_square
-- Exact deficit degree. For a maximum price root h its edge degree is
-- precisely twice the pair sum minus the squared sum of the other prices.
def low (a b : Rat) := if a ≤ b then a else b

theorem low_left {a b : Rat} (h : a ≤ b) : low a b = a := by simp [low,h]
theorem low_right {a b : Rat} (h : b ≤ a) : low a b = b := by
  by_cases hab : a ≤ b <;> simp [low,hab] <;> grind
theorem low_comm (a b : Rat) : low a b = low b a := by
  by_cases h : a ≤ b
  · rw [low_left h, low_right h]
  · have h' : b ≤ a := by grind
    rw [low_right h', low_left h']

def edge (a b : Rat) := 2*a*b - low a b * low a b

theorem edge_comm (a b : Rat) : edge a b = edge b a := by
  simp only [edge, low_comm b a]
  grind

theorem edge_self (a : Rat) : edge a a = a*a := by
  simp [edge,low]
  grind

theorem edge_mono (x y b : Rat) (h : x ≤ y) (hb : 0 ≤ b) :
    edge x b ≤ edge y b := by
  by_cases hx : b ≤ x
  · have hy : b ≤ y := by grind
    simp only [edge, low_right hx, low_right hy]
    have h' := Rat.mul_nonneg hb (show 0 ≤ y-x by grind)
    grind
  · have hxb : x ≤ b := by grind
    by_cases hy : b ≤ y
    · simp only [edge, low_left hxb, low_right hy]
      have h₁ := Rat.mul_nonneg hb (show 0 ≤ y-b by grind)
      have h₂ := Rat.mul_nonneg (show 0 ≤ b-x by grind) (show 0 ≤ b-x by grind)
      grind
    · have hyb : y ≤ b := by grind
      simp only [edge, low_left hxb, low_left hyb]
      have h' := Rat.mul_nonneg (show 0 ≤ y-x by grind) (show 0 ≤ 2*b-x-y by grind)
      grind

theorem total_append (f : Label → Rat) (xs ys : List Label) :
    total f (xs ++ ys) = total f xs + total f ys := by
  induction xs with
  | nil => simp [total] <;> grind
  | cons v xs ih => simp only [List.cons_append, total, ih]; grind

theorem total_le_total (xs : List Label) (f g : Label → Rat)
    (hb : ∀ v ∈ xs, f v ≤ g v) : total f xs ≤ total g xs := by
  induction xs with
  | nil => simp [total]
  | cons v xs ih =>
    have hv := hb v (by simp)
    have ht := ih (fun u hu => hb u (by simp [hu]))
    simp only [total]
    grind

def degree (v : Label) (xs : List Label) :=
  total (fun u => edge v.1 u.1) xs - edge v.1 v.1

theorem max_degree (u v : Label) (xs : List Label)
    (hb : ∀ w ∈ xs, 0 ≤ w.1 ∧ w.1 ≤ u.1) (hv : v ∈ u :: xs) :
    degree v (u :: xs) ≤ total (fun w => edge u.1 w.1) xs := by
  rcases List.mem_cons.mp hv with hv | hv
  · subst v
    simp [degree, total] <;> grind
  · have hle := (hb v hv).2
    obtain ⟨s,t,he⟩ := List.append_of_mem hv
    subst xs
    have hs := total_le_total s (fun w => edge v.1 w.1) (fun w => edge u.1 w.1)
      (fun w hw => edge_mono _ _ _ hle (hb w (by simp [hw])).1)
    have ht := total_le_total t (fun w => edge v.1 w.1) (fun w => edge u.1 w.1)
      (fun w hw => edge_mono _ _ _ hle (hb w (by simp [hw])).1)
    simp only [degree, total, total_append]
    have hc := edge_comm v.1 u.1
    grind

theorem max_degree_value (u : Label) (xs : List Label)
    (hb : ∀ v ∈ xs, v.1 ≤ u.1) :
    total (fun v => edge u.1 v.1) xs = 2*u.1*total Prod.fst xs - squares xs := by
  induction xs with
  | nil => simp [total, squares] <;> grind
  | cons v xs ih =>
    have hv := hb v (by simp)
    have ht := ih (fun w hw => hb w (by simp [hw]))
    simp only [squares] at ht ⊢
    simp only [total, edge, low_right hv] at *
    grind

theorem costed_maximum_degree_square (u : Label) (xs : List Label)
    (hu : 0 ≤ u.1) (hb : ∀ v ∈ xs, 0 ≤ v.1 ∧ v.1 ≤ u.1)
    (hc : ∀ v ∈ u :: xs, 0 ≤ v.2) (budget : total Prod.snd (u :: xs) ≤ 1) :
    total Prod.fst xs * total Prod.fst xs ≤ 2*pair (u :: xs) -
      total (fun v => v.2 * degree v (u :: xs)) (u :: xs) := by
  let cap := total (fun w => edge u.1 w.1) xs
  have hstar : ∀ v ∈ u :: xs, degree v (u :: xs) ≤ cap :=
    fun v hv => max_degree u v xs hb hv
  have paid := priced_sum_cap (u :: xs) (fun v => degree v (u :: xs)) cap hstar hc
  have heq : cap = 2*u.1*total Prod.fst xs - squares xs :=
    max_degree_value u xs (fun v hv => (hb v hv).2)
  have hprice := square_price_cap u.1 xs hb
  have hnon := Rat.mul_nonneg hu (total_nonneg xs Prod.fst (fun v hv => (hb v hv).1))
  have hcap : 0 ≤ cap := by grind
  have hprod := Rat.mul_nonneg (show 0 ≤ 1-total Prod.snd (u :: xs) by grind) hcap
  have hs := square_expansion xs
  simp only [pair]
  grind

#print axioms costed_maximum_degree_square
end GeometryPair
