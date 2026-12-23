import Formulas17
import Mathlib.Tactic

/-! # Finite layer sums for the rounding remainder

On a finite set of scores, integrating a threshold count amounts to
summing the widths of the consecutive subintervals. The right endpoints
give the convention "at least t", even when several scores are equal.
The argument includes the endpoints 1/4, 1/2, and 5/8 needed by the
record count. All breakpoints and weights are real numbers.
-/

open Finset
namespace Finite17
noncomputable section

private theorem check_thirds :
    (List.range 120).all (fun j => (3*primeCount j).ble (j+5)) = true := by
  decide +kernel

theorem χ_lower (j : ℕ) : (j:ℝ)/6 - 7/6 ≤ χ j := by
  have p : 3 * Nat.primeCounting j ≤ j + 5 := by
    by_cases h : j < 120
    · have hh := List.all_eq_true.mp check_thirds j (List.mem_range.mpr h)
      rwa [Nat.ble_eq,primeCount_eq] at hh
    have := prime_quarter j (by omega)
    omega
  have h : 3 * (Nat.primeCounting j : ℝ) ≤ j + 5 := by exact_mod_cast p
  unfold χ
  linarith

namespace Layers

def prev (S : Finset ℝ) (v : ℝ) : ℝ :=
  (insert 0 (S.filter (· < v))).max' (by simp)

def width (S : Finset ℝ) (v : ℝ) : ℝ := v - prev S v

private theorem prev_mem {S : Finset ℝ} (hs : 0 ∈ S) (v : ℝ) :
    prev S v ∈ S ∧ 0 ≤ prev S v ∧ (0 < v → prev S v < v) := by
  let X := insert (0:ℝ) (S.filter (· < v))
  have h0 : (0:ℝ) ∈ X := by simp [X]
  have him : prev S v ∈ X := max'_mem X _
  have hnon : 0 ≤ prev S v := le_max' X _ h0
  rcases mem_insert.mp him with h|h
  · exact ⟨h.symm ▸ hs,hnon,fun h0 => h.symm ▸ h0⟩
  exact ⟨(mem_filter.mp h).1,hnon,fun _ => (mem_filter.mp h).2⟩

private theorem width_zero (S : Finset ℝ) : width S 0 = 0 := by
  have he : prev S 0 = 0 := by
    unfold prev
    apply le_antisymm
    · apply max'_le
      intro x hx
      rcases mem_insert.mp hx with rfl|h
      · exact le_rfl
      exact (mem_filter.mp h).2.le
    exact le_max' _ _ (by simp)
  unfold width
  rw [he, sub_self]

private theorem width_nonneg {S : Finset ℝ} (hs : 0 ∈ S) {v : ℝ} (hv : 0 ≤ v) :
    0 ≤ width S v := by
  rcases hv.eq_or_lt with h|h
  · rw [← h, width_zero]
  exact sub_nonneg.mpr ((prev_mem hs v).2.2 h).le

private theorem prefix_sum {S : Finset ℝ} (hs : 0 ∈ S)
    (hh : ∀ v ∈ S, 0 ≤ v) {u : ℝ} (hu : u ∈ S) :
    ∑ v ∈ S.filter (· ≤ u), width S v = u := by
  suffices ∀ k : ℕ, ∀ v ∈ S, (S.filter (· ≤ v)).card < k →
      ∑ t ∈ S.filter (· ≤ v), width S t = v from this _ u hu (Nat.lt_succ_self _)
  intro k
  induction k with
  | zero => intro v hv hk; omega
  | succ k ih =>
    intro v hv hk
    rcases (hh v hv).eq_or_lt with h|h
    · rw [← h]
      apply sum_eq_zero
      intro t ht
      rw [le_antisymm (mem_filter.mp ht).2 (hh _ (mem_filter.mp ht).1), width_zero]
    have hp := prev_mem hs v
    have ht := hp.2.2 h
    have heq : S.filter (· ≤ v) = insert v (S.filter (· ≤ prev S v)) := by
      ext t
      rw [mem_filter,mem_insert,mem_filter]
      constructor
      · rintro ⟨hs',hl⟩
        rcases hl.eq_or_lt with he|he
        · exact .inl he
        exact .inr ⟨hs',le_max' _ _ (mem_insert_of_mem (mem_filter.mpr ⟨hs',he⟩))⟩
      · rintro (rfl|⟨hs',hl⟩)
        · exact ⟨hv,le_rfl⟩
        exact ⟨hs',hl.trans ht.le⟩
    have he : v ∉ S.filter (· ≤ prev S v) := fun hv' => ht.not_ge (mem_filter.mp hv').2
    rw [heq,card_insert_of_notMem he] at hk
    rw [heq,sum_insert he,ih _ hp.1 (by omega)]
    exact sub_add_cancel _ _

def count (I : Finset ℕ) (g : ℕ → ℝ) (t : ℝ) :=
  (I.filter (fun i => t ≤ g i)).card

def integral (S : Finset ℝ) (f : ℝ → ℝ) :=
  ∑ t ∈ S, width S t * f t

private theorem prefix_eq {S : Finset ℝ} (hs : 0 ∈ S)
    (hh : ∀ v ∈ S, 0 ≤ v) {u : ℝ} (hu : u ∈ S) (c : ℝ) :
    integral S (fun t => if t ≤ u then c else 0) = u*c := by
  unfold integral
  simp only [mul_ite,mul_zero,← sum_filter,← sum_mul]
  rw [prefix_sum hs hh hu]

theorem sum_counts {S : Finset ℝ} (hs : 0 ∈ S)
    (hh : ∀ v ∈ S, 0 ≤ v) {I : Finset ℕ} {g : ℕ → ℝ} (hg : ∀ i ∈ I, g i ∈ S) :
    integral S (fun t => (count I g t:ℝ)) = ∑ i ∈ I, g i := by
  unfold integral count
  simp only [← sum_boole, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  simpa only [integral,mul_one] using prefix_eq hs hh (hg i hi) 1


private theorem integral_mono {S : Finset ℝ} (hs : 0 ∈ S) (hh : ∀ v ∈ S, 0 ≤ v)
    {f g : ℝ → ℝ} (h : ∀ t ∈ S, 0 < t → f t ≤ g t) :
    integral S f ≤ integral S g := by
  apply sum_le_sum
  intro t ht
  rcases (hh t ht).eq_or_lt with h0|h0
  · rw [← h0,width_zero, zero_mul, zero_mul]
  exact mul_le_mul_of_nonneg_left (h t ht h0) (width_nonneg hs h0.le)

private theorem sum_width {S : Finset ℝ} (hs : 0 ∈ S) (hh : ∀ v ∈ S, 0 ≤ v)
    (h1 : 1 ∈ S) (hh' : ∀ v ∈ S, v ≤ 1) : ∑ t ∈ S, width S t = 1 := by
  have he := prefix_sum hs hh h1
  rwa [filter_true_of_mem hh'] at he

private theorem least_χ (I : Finset ℕ) (g : ℕ → ℝ) (u : ℝ) :
    ∃ j, count I g u ≤ j ∧ ∀ t ≤ u, χ j ≤ χ (count I g t) := by
  have hn : count I g u ≤ I.card := card_filter_le _ _
  obtain ⟨j,hj,hmin⟩ := exists_min_image (Icc (count I g u) I.card) χ
    (nonempty_Icc.mpr hn)
  refine ⟨j,(mem_Icc.mp hj).1,fun t ht => hmin _ (mem_Icc.mpr ⟨?_,card_filter_le _ _⟩)⟩
  apply card_le_card
  intro a ha
  have hm := mem_filter.mp ha
  exact mem_filter.mpr ⟨hm.1, ht.trans hm.2⟩

theorem witnesses {S : Finset ℝ} (hs : 0 ∈ S)
    (hh : ∀ v ∈ S, 0 ≤ v) (h4 : 1/4 ∈ S) (h2 : 1/2 ∈ S) (h8 : 5/8 ∈ S)
    (I : Finset ℕ) (g : ℕ → ℝ) :
    ∃ x y z, count I g (1/4) ≤ x ∧ count I g (1/2) ≤ y ∧ count I g (5/8) ≤ z ∧
      χ x / 4 + χ y / 4 + χ z / 8 ≤ integral S (fun t => χ (count I g t)) := by
  obtain ⟨x,hx,hx'⟩ := least_χ I g (1/4)
  obtain ⟨y,hy,hy'⟩ := least_χ I g (1/2)
  obtain ⟨z,hz,hz'⟩ := least_χ I g (5/8)
  let L := fun t : ℝ =>
    (if t ≤ 1/4 then χ x - χ y else 0) +
    (if t ≤ 1/2 then χ y - χ z else 0) +
    (if t ≤ 5/8 then χ z else 0)
  have he : integral S L = χ x / 4 + χ y / 4 + χ z / 8 := by
    have h₁ := prefix_eq hs hh h4 (χ x - χ y)
    have h₂ := prefix_eq hs hh h2 (χ y - χ z)
    have h₃ := prefix_eq hs hh h8 (χ z)
    unfold integral at *
    unfold L
    simp only [mul_add, sum_add_distrib]
    rw [h₁,h₂,h₃]
    ring
  refine ⟨x,y,z,hx,hy,hz,he.symm.le.trans (integral_mono hs hh ?_)⟩
  intro t _ _
  unfold L
  by_cases h : t ≤ 1/4
  · rw [if_pos h,if_pos (show t ≤ 1/2 by linarith),if_pos (show t ≤ 5/8 by linarith)]
    linarith [hx' t h]
  rw [if_neg h]
  by_cases h' : t ≤ 1/2
  · rw [if_pos h',if_pos (show t ≤ 5/8 by linarith)]
    linarith [hy' t h']
  rw [if_neg h']
  split
  · next h8' => linarith [hz' t h8']
  · linarith [χ_nonneg (count I g t)]

theorem χ_mass {S : Finset ℝ} (hs : 0 ∈ S)
    (hh : ∀ v ∈ S, 0 ≤ v) (h1 : 1 ∈ S) (hh' : ∀ v ∈ S, v ≤ 1)
    {I : Finset ℕ} {g : ℕ → ℝ} (hg : ∀ i ∈ I, g i ∈ S) :
    (∑ i ∈ I, g i)/6 - 7/6 ≤ integral S (fun t => χ (count I g t)) := by
  have h : integral S (fun t => (count I g t:ℝ)/6 - 7/6) ≤
      integral S (fun t => χ (count I g t)) :=
    integral_mono hs hh (fun _ _ _ => χ_lower _)
  rw [← sum_counts hs hh hg]
  unfold integral at *
  simp only [mul_sub, ← mul_div_assoc, sum_sub_distrib, ← sum_div, ← sum_mul, sum_width hs hh h1 hh'] at h
  linarith

theorem payment {S : Finset ℝ} (hs : 0 ∈ S)
    (hh : ∀ v ∈ S, 0 ≤ v) (h1 : 1 ∈ S) (hh' : ∀ v ∈ S, v ≤ 1)
    {I P : Finset ℕ} {g w : ℕ → ℝ} (hg : ∀ i ∈ I, g i ∈ S)
    (hw : ∀ p ∈ P, w p ∈ S) (pr : ∀ p ∈ P, Nat.Prime p)
    (hN : ∀ p ∈ P, ∀ t : ℝ, 0 < t → t ≤ w p → p ≤ count I g t) :
    (∑ p ∈ P, w p) + integral S (fun t => χ (count I g t)) ≤
      (∑ i ∈ I, g i)/2 + 1/2 := by
  have h : integral S (fun t => (count P w t:ℝ) + χ (count I g t)) ≤
      integral S (fun t => ((count I g t:ℝ)+1)/2) := by
    apply integral_mono hs hh
    intro t _ ht
    have he : count P w t ≤ Nat.primeCounting (count I g t) := by
      rw [← Nat.primesLE_card_eq_primeCounting]
      apply card_le_card
      intro p hp
      obtain ⟨hp',hpw⟩ := mem_filter.mp hp
      exact Nat.mem_primesLE.mpr ⟨hN p hp' t ht hpw,pr p hp'⟩
    have he' : (count P w t:ℝ) ≤ Nat.primeCounting (count I g t) := by exact_mod_cast he
    unfold χ
    linarith
  rw [← sum_counts hs hh hg, ← sum_counts hs hh hw]
  unfold integral at *
  simp only [mul_add, ← mul_div_assoc, mul_one, sum_add_distrib, ← sum_div, sum_width hs hh h1 hh'] at h
  linarith

/-- The same integral bounds every one-threshold lower sum, even when the
threshold itself did not have to be included amongst the breakpoints. -/
theorem threshold_bound {S : Finset ℝ} (hs : 0 ∈ S)
    (hh : ∀ v ∈ S, 0 ≤ v) (h1 : 1 ∈ S)
    {I : Finset ℕ} {g : ℕ → ℝ} (hg : ∀ i ∈ I, g i ∈ S)
    (u c : ℝ) (hu : u ≤ 1) (hc : 0 ≤ c)
    (h : ∀ j ≥ count I g u, c ≤ χ j) :
    u*c ≤ integral S (fun t => χ (count I g t)) := by
  obtain ⟨v,hv,hvmin⟩ := exists_min_image (S.filter (u ≤ ·)) id
    ⟨1,mem_filter.mpr ⟨h1,hu⟩⟩
  obtain ⟨hvS,huv⟩ := mem_filter.mp hv
  refine le_trans (mul_le_mul_of_nonneg_right huv hc) ?_
  rw [← prefix_eq hs hh hvS c]
  apply integral_mono hs hh
  intro t _ _
  split
  · next htv =>
    apply h
    apply card_le_card
    intro a ha
    obtain ⟨ha',hgu⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨ha',htv.trans (hvmin _ (mem_filter.mpr ⟨hg a ha',hgu⟩))⟩
  exact χ_nonneg _

/-- Finite forms of the charge estimate and the layer lower bounds in
Sections 2, 3, 4, 6 of the supplement. Here R combines the nonnegative
remainders J, X and Y, and e includes the extra half unit. -/
theorem rounding {I P : Finset ℕ} {g w : ℕ → ℝ} {F R e : ℝ}
    (hg : ∀ i ∈ I, 0 ≤ g i ∧ g i ≤ 1)
    (hw : ∀ p ∈ P, 0 ≤ w p ∧ w p ≤ 1)
    (pr : ∀ p ∈ P, Nat.Prime p)
    (hN : ∀ p ∈ P, ∀ t : ℝ, 0 < t → t ≤ w p → p ≤ count I g t)
    (hF : (∑ i ∈ I, g i)/2 ≤ F)
    (hr : 0 ≤ R) (he : F + R ≤ e - 1/2 + ∑ p ∈ P, w p) :
    ∃ (T : ℝ) (jx jy jz : ℕ),
      count I g (1/4) ≤ jx ∧ count I g (1/2) ≤ jy ∧ count I g (5/8) ≤ jz ∧
      χ jx / 4 + χ jy / 4 + χ jz / 8 ≤ T ∧ 0 ≤ T ∧
      F - (∑ i ∈ I, g i)/2 + R + T ≤ e ∧ R + T ≤ e ∧
      (∑ i ∈ I, g i) ≤ 6*e + 7 ∧ F ≤ 3*e + 7/2 ∧
      ∀ u c : ℝ, u ≤ 1 → 0 ≤ c → (∀ j ≥ count I g u, c ≤ χ j) → u*c ≤ T := by
  let S := ({0,1,1/4,1/2,5/8} : Finset ℝ) ∪ I.image g ∪ P.image w
  have hs : 0 ∈ S := by simp [S]
  have h1 : 1 ∈ S := by simp [S]
  have h4 : 1/4 ∈ S := by simp [S]
  have h2 : 1/2 ∈ S := by simp [S]
  have h8 : 5/8 ∈ S := by simp [S]
  have hgs : ∀ i ∈ I, g i ∈ S := fun i hi =>
    mem_union.mpr (.inl (mem_union.mpr (.inr (mem_image_of_mem g hi))))
  have hws : ∀ p ∈ P, w p ∈ S := fun p hp =>
    mem_union.mpr (.inr (mem_image_of_mem w hp))
  have hb : ∀ v ∈ S, 0 ≤ v ∧ v ≤ 1 := by
    intro v hv
    simp only [S,mem_union,mem_insert,mem_singleton,mem_image] at hv
    rcases hv with ((h|⟨i,hi,rfl⟩)|⟨p,hp,rfl⟩)
    · rcases h with rfl|rfl|rfl|rfl|rfl <;> norm_num
    · exact hg i hi
    · exact hw p hp
  have hh := fun v hv => (hb v hv).1
  have hh' := fun v hv => (hb v hv).2
  obtain ⟨jx,jy,jz,hx,hy,hz,hl⟩ := witnesses hs hh h4 h2 h8 I g
  have hf := payment hs hh h1 hh' hgs hws pr hN
  have hm := χ_mass hs hh h1 hh' hgs
  refine ⟨_,jx,jy,jz,hx,hy,hz,hl,?_,?_,?_,?_,?_,threshold_bound hs hh h1 hgs⟩
  · linarith [χ_nonneg jx,χ_nonneg jy,χ_nonneg jz]
  all_goals linarith

end Layers
end
end Finite17
