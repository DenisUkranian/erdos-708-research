import Lean

namespace Erdos708.IntegralBound

/-- Number of entries at least t. -/
def layerCount (xs : List Int) (t : Int) : Int :=
  (xs.filter (fun x => decide (t ≤ x))).length

private def cut (xs : List Int) (u : Int) : Int :=
  (xs.map (fun x => min u x)).sum

private theorem cut_step (xs : List Int) (u : Int) :
    cut xs (u+1) = cut xs u + layerCount xs (u+1) := by
  induction xs with
  | nil => simp [cut, layerCount]
  | cons x xs ih =>
    unfold cut layerCount at *
    simp only [List.map_cons, List.sum_cons, List.filter_cons, decide_eq_true_eq]
    split <;> try simp only [List.length_cons]
    all_goals omega

private theorem cut_zero (xs : List Int) (h : ∀ x ∈ xs, 0 ≤ x) :
    cut xs 0 = 0 := by
  induction xs with
  | nil => simp [cut]
  | cons x xs ih =>
    simp only [List.forall_mem_cons] at h
    have := ih h.2
    unfold cut at *
    simp only [List.map_cons, List.sum_cons]
    omega

private theorem cut_large (xs : List Int) (h : ∀ x ∈ xs, 0 ≤ x) :
    0 ≤ xs.sum ∧ ∀ u : Int, xs.sum ≤ u → cut xs u = xs.sum := by
  induction xs with
  | nil => simp [cut]
  | cons x xs ih =>
    simp only [List.forall_mem_cons] at h
    obtain ⟨hn, he⟩ := ih h.2
    simp only [List.sum_cons]
    refine ⟨by omega, ?_⟩
    intro u hu
    have := he u (by omega)
    unfold cut at *
    simp only [List.map_cons, List.sum_cons]
    omega

/-- Summing the level-count inequality with one possible exceptional fee. -/
theorem layer_cake (fees sites : List Int) (w2 w3 : Int)
    (hf : ∀ x ∈ fees, 0 ≤ x) (hs : ∀ x ∈ sites, 0 ≤ x)
    (h2 : 0 ≤ w2) (h3 : 0 ≤ w3)
    (hc : ∀ t : Int, 0 < t →
      2 * layerCount fees t ≤ layerCount sites t +
        (if t ≤ min w2 w3 then 1 else 0)) :
    2 * fees.sum ≤ sites.sum + min w2 w3 := by
  have ht : ∀ n : Nat, 2 * cut fees n ≤ cut sites n + min (n : Int) (min w2 w3) := by
    intro n
    induction n with
    | zero =>
      rw [Int.natCast_zero, cut_zero fees hf, cut_zero sites hs]
      omega
    | succ n ih =>
      rw [Int.natCast_succ, cut_step, cut_step]
      have hx := hc ((n : Int) + 1) (by omega)
      split at hx <;> omega
  obtain ⟨fn, fe⟩ := cut_large fees hf
  obtain ⟨sn, se⟩ := cut_large sites hs
  have := ht (fees.sum + sites.sum).toNat
  rw [fe _ (by omega), se _ (by omega)] at this
  omega

private theorem interval_size (n : Nat) (xs : List Nat)
    (hd : xs.Nodup) (h : ∀ x ∈ xs, 1 ≤ x ∧ x ≤ n) : xs.length ≤ n := by
  induction n generalizing xs with
  | zero =>
    cases xs with
    | nil => simp
    | cons x xs => have := h x (by simp); omega
  | succ n ih =>
    by_cases hc : n+1 ∈ xs
    · have hs := ih (xs.erase (n+1)) (hd.erase _) (by
        intro x hx
        have hne : x ≠ n+1 := by
          intro he
          subst x
          exact hd.not_mem_erase hx
        have := h x (List.mem_of_mem_erase hx)
        omega)
      rw [List.length_erase_of_mem hc] at hs
      omega
    · have hs := ih xs hd (by
        intro x hx
        have hne : x ≠ n+1 := fun he => hc (he ▸ hx)
        have := h x hx
        omega)
      omega

private theorem divide_count (ps : List Nat) (n b : Nat) (hd : ps.Nodup)
    (h : ∀ p ∈ ps, 2 ≤ p ∧ (p = 2 ∨ p % 2 = 1) ∧ p ≤ n)
    (sep : 2 ∈ ps → 3 ∈ ps → False)
    (hb : ∀ p ∈ ps, 2 * (p / 2) ≤ b) :
    2 * ps.length ≤ b := by
  have hs := interval_size (b/2) (ps.map (fun p => p/2)) (by
    unfold List.Nodup at *
    apply List.pairwise_map.mpr
    refine List.Pairwise.imp_of_mem ?_ hd
    intro x y hx hy hne
    have h1 := h x hx
    have h2 := h y hy
    have h23 : ¬(x = 2 ∧ y = 3) := fun hh => sep (hh.1 ▸ hx) (hh.2 ▸ hy)
    have h32 : ¬(y = 2 ∧ x = 3) := fun hh => sep (hh.1 ▸ hy) (hh.2 ▸ hx)
    change x / 2 ≠ y / 2
    omega) (by
      intro x hx
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
      have := hb p hp
      have := (h p hp).1
      omega)
  rw [List.length_map] at hs
  omega

/-- At a fixed positive threshold, ps consists of the distinct fee labels
reaching it. A witness supplies at least p sites for every such p. -/
theorem prime_layer_count (ps : List Nat) (n : Nat) (t w2 w3 : Int)
    (hd : ps.Nodup)
    (h : ∀ p ∈ ps, 2 ≤ p ∧ (p = 2 ∨ p % 2 = 1) ∧ p ≤ n)
    (h2 : 2 ∈ ps → t ≤ w2) (h3 : 3 ∈ ps → t ≤ w3) :
    2 * (ps.length : Int) ≤ (n : Int) + (if t ≤ min w2 w3 then 1 else 0) := by
  by_cases hc : 2 ∈ ps ∧ 3 ∈ ps
  · have hs := divide_count (ps.erase 2) n (n-1) (hd.erase _)
      (fun p hp => h p (List.mem_of_mem_erase hp))
      (fun hp _ => hd.not_mem_erase hp) (by
        intro p hp
        have hne : p ≠ 2 := by
          intro he
          subst p
          exact hd.not_mem_erase hp
        have := h p (List.mem_of_mem_erase hp)
        omega)
    have := h 2 hc.1
    have := h2 hc.1
    have := h3 hc.2
    rw [List.length_erase_of_mem hc.1] at hs
    split <;> omega
  · have hs := divide_count ps n n hd h (fun ha hb => hc ⟨ha,hb⟩)
      (by intro p hp; have := h p hp; omega)
    split <;> omega

/-- Combined bound given a distinct label and a site-count witness for
every fee that reaches each positive threshold. -/
theorem layer_cake_of_witnesses (fees sites : List Int) (w2 w3 : Int)
    (hf : ∀ x ∈ fees, 0 ≤ x) (hs : ∀ x ∈ sites, 0 ≤ x)
    (h2 : 0 ≤ w2) (h3 : 0 ≤ w3)
    (hw : ∀ t : Int, 0 < t → ∃ ps : List Nat,
      (ps.length : Int) = layerCount fees t ∧ ps.Nodup ∧
      (∀ p ∈ ps, 2 ≤ p ∧ (p = 2 ∨ p % 2 = 1) ∧ p ≤ (layerCount sites t).toNat) ∧
      (2 ∈ ps → t ≤ w2) ∧ (3 ∈ ps → t ≤ w3)) :
    2 * fees.sum ≤ sites.sum + min w2 w3 := by
  apply layer_cake fees sites w2 w3 hf hs h2 h3
  intro t ht
  obtain ⟨ps, he, hd, h, hp, hq⟩ := hw t ht
  have := prime_layer_count ps (layerCount sites t).toNat t w2 w3 hd h hp hq
  have hs0 : 0 ≤ layerCount sites t := by unfold layerCount; omega
  omega

#print axioms layer_cake_of_witnesses
#print axioms layer_cake
#print axioms prime_layer_count

/-- Integrate a three-to-one layer bound with two exceptional labels. -/
theorem layer_thirds (fees sites : List Int) (D : Int) (pos : 0 ≤ D)
    (hf : ∀ x ∈ fees, 0 ≤ x ∧ x ≤ D) (hs : ∀ x ∈ sites, 0 ≤ x)
    (hc : ∀ t : Int, 0 < t → 3 * layerCount fees t ≤ layerCount sites t + 6) :
    3 * fees.sum ≤ sites.sum + 6*D := by
  have ht : ∀ n : Nat, 3 * cut fees n ≤ cut sites n + 6*(n : Int) := by
    intro n
    induction n with
    | zero =>
      rw [Int.natCast_zero, cut_zero fees (fun x h => (hf x h).1), cut_zero sites hs]
      omega
    | succ n ih =>
      rw [Int.natCast_succ, cut_step, cut_step]
      have := hc ((n : Int) + 1) (by omega)
      omega
  have h := ht D.toNat
  rw [Int.toNat_of_nonneg pos] at h
  have f : cut fees D = fees.sum := by
    clear ht h hc
    induction fees with
    | nil => rfl
    | cons a l ih =>
      simp only [List.forall_mem_cons] at hf
      unfold cut at *
      simp only [List.map_cons,List.sum_cons,ih hf.2]
      omega
  have s : cut sites D ≤ sites.sum := by
    clear ht h hc
    induction sites with
    | nil => exact Int.le_refl _
    | cons a l ih =>
      simp only [List.forall_mem_cons] at hs
      have := ih hs.2
      unfold cut at *
      simp only [List.map_cons,List.sum_cons]
      omega
  omega

theorem third_slots (n : Nat) (xs : List Nat)
    (hd : xs.Nodup) (h : ∀ x ∈ xs, 1 ≤ x ∧ x ≤ n/3+2) : 3*xs.length ≤ n+6 := by
  have := interval_size _ _ hd h
  omega
end Erdos708.IntegralBound
