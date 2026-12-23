import Prime17
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Real form of the finite contradiction

The interval counts are integers. The score, budget, and integral lower
bound are real numbers. This module transfers the finite search across
that distinction, with no floating point estimates.
-/

namespace Finite17
noncomputable section

def χ (j : ℕ) : ℝ := (j+1 : ℝ)/2 - Nat.primeCounting j
def budget (r : Row) : ℝ := (r.E : ℝ)/400
def cost (r : Row) (x y z : ℕ) : ℝ := (cost400 r x y z : ℝ)/400

theorem envelope_le_χ {i j : ℕ} (hi : i ≤ 120) (hij : i ≤ j) :
    (envelope i : ℝ)/2 ≤ χ j := by
  have h : (envelope i : ℝ) + 2 * Nat.primeCounting j ≤ j + 1 := by
    exact_mod_cast envelope_le hi hij
  unfold χ
  linarith

theorem χ_nonneg (j : ℕ) : 0 ≤ χ j := by
  have h := envelope_le_χ (i := 0) (j := j) (by decide) (Nat.zero_le _)
  exact le_trans (by positivity) h

theorem χ_quarter {j : ℕ} (h : 120 ≤ j) :
    (j : ℝ)/4 + 1/2 ≤ χ j := by
  have h' : 4 * (Nat.primeCounting j : ℝ) ≤ j := by exact_mod_cast prime_quarter j h
  unfold χ
  linarith

theorem budget_lt {r : Row} (hr : r ∈ rows) : budget r < 15/2 := by
  have h : r.E < 3000 := (table_facts hr).2.2.2.2.2.1
  have h' : (r.E : ℝ) < 3000 := by exact_mod_cast h
  unfold budget
  linarith

theorem quarter_cutoff {r : Row} (hr : r ∈ rows) {x j : ℕ} (hj : x ≤ j)
    (hc : χ j / 4 ≤ budget r) : x < 120 := by
  by_contra! hx
  have hj' : 120 ≤ j := hx.trans hj
  have hj'' : (120 : ℝ) ≤ j := by exact_mod_cast hj'
  linarith [χ_quarter hj', budget_lt hr]

theorem cost_le_of_witnesses {δ x y z jx jy jz : ℕ}
    (h1 : 1 ≤ δ) (h5 : δ ≤ 5) (b : Bool)
    (hx : x < 120) (hy : y ≤ x) (hz : z ≤ y)
    (hxj : x ≤ jx) (hyj : y ≤ jy) (hzj : z ≤ jz) :
    cost (row δ b) x y z ≤
      χ jx / 4 + χ jy / 4 + (if δ = 1 then χ jz / 8 else 0) := by
  have hxe := envelope_le_χ (by omega : x ≤ 120) hxj
  have hye := envelope_le_χ (by omega : y ≤ 120) hyj
  have hze := envelope_le_χ (by omega : z ≤ 120) hzj
  unfold cost cost400
  rw [row_delta h1 h5 b]
  split_ifs <;> push_cast <;> linarith

theorem real_cases_of_size {δ n x y z a : ℕ} {T : ℝ}
    (h1 : 1 ≤ δ) (h5 : δ ≤ 5) (b : Bool) (hn : 289*δ*δ < n)
    (hx : x < 120) (hy : y ≤ x) (hz : z ≤ y)
    (hT : cost (row δ b) x y z ≤ T) (hc : T ≤ budget (row δ b))
    (ha : (a:ℝ) ≤ 18 + (marks12 (row δ b) x y z : ℝ)/12 +
      ((row δ b).K : ℝ) * (budget (row δ b) - T))
    (hl : n - Nat.primeCounting (2*n) + (row δ b).excluded ≤ a) :
    False := by
  let r := row δ b
  have bound : (cost400 r x y z : ℝ) ≤ r.E := by
    have h : cost r x y z ≤ budget r := hT.trans hc
    unfold cost budget at h
    linarith
  have cleared : lastInequality r x y z a := by
    have hmul := mul_le_mul_of_nonneg_left hT (Nat.cast_nonneg (α := ℝ) (row δ b).K)
    unfold cost at hmul
    unfold budget at ha
    have hreal :
        1200*(a : ℝ) + 3*((row δ b).K : ℝ) * cost400 (row δ b) x y z ≤
          21600 + 100*(marks12 (row δ b) x y z : ℝ) + 3*((row δ b).K : ℝ)*(row δ b).E := by
      linarith
    unfold lastInequality
    exact_mod_cast hreal
  exact finite_cases_of_size h1 h5 b hn hx hy hz (by exact_mod_cast bound) cleared hl

/-- At each threshold, take any witness lying at or above its level count.
The three witnesses need not agree. The range cutoff is derived here. -/
theorem real_cases_of_witnesses {δ n x y z a jx jy jz : ℕ} {T : ℝ}
    (h1 : 1 ≤ δ) (h5 : δ ≤ 5) (b : Bool) (hn : 289*δ*δ < n)
    (hy : y ≤ x) (hz : z ≤ y)
    (hxj : x ≤ jx) (hyj : y ≤ jy) (hzj : z ≤ jz)
    (hT : χ jx / 4 + χ jy / 4 + (if δ = 1 then χ jz / 8 else 0) ≤ T)
    (hc : T ≤ budget (row δ b))
    (ha : (a:ℝ) ≤ 18 + (marks12 (row δ b) x y z : ℝ)/12 +
      ((row δ b).K : ℝ) * (budget (row δ b) - T))
    (hl : n - Nat.primeCounting (2*n) + (row δ b).excluded ≤ a) :
    False := by
  have hχ : χ jx / 4 ≤ T := by
    split_ifs at hT <;> linarith [χ_nonneg jy, χ_nonneg jz]
  have hx := quarter_cutoff (row_mem b) hxj (hχ.trans hc)
  have hcost := cost_le_of_witnesses h1 h5 b hx hy hz hxj hyj hzj
  exact real_cases_of_size h1 h5 b hn hx hy hz (hcost.trans hT) hc ha hl


/-- The cutoff used in the prime partner estimate, taking the smallest
admissible radius rather than the radius of a particular input. -/
def eta (r : Row) : ℝ := r.E / (200 * (envelope r.radius : ℝ))

theorem eta_pos {r : Row} (hr : r ∈ rows) : 0 < eta r ∧ eta r < 1/3 := by
  obtain ⟨_,hE,_,_,_,_,h,_,_,_⟩ := table_facts hr
  have hE' : 0 < r.E := by omega
  have hs : 0 < envelope r.radius := by omega
  have h' : 3*(r.E : ℝ) < 200*envelope r.radius := by exact_mod_cast h
  unfold eta
  refine ⟨by positivity, ?_⟩
  rw [div_lt_iff₀ (by positivity)]
  linarith

theorem eta_works {r : Row} (hr : r ∈ rows) {j : ℕ} (hj : r.radius ≤ j) :
    budget r ≤ eta r * χ j := by
  have h := envelope_le_χ (table_facts hr).2.2.2.2.1 hj
  have he := (eta_pos hr).1
  have hs : 0 < envelope r.radius := by
    have hp := (table_facts hr).2.2.2.2.2.2.1
    omega
  apply le_trans _ (mul_le_mul_of_nonneg_left h he.le)
  unfold budget eta
  have hh : 0 < 200 * (envelope r.radius : ℝ) := by positivity
  rw [div_mul_eq_mul_div, le_div_iff₀ hh]
  linarith

theorem coefficient_bound {r : Row} (hr : r ∈ rows) {F : ℝ}
    (hF : F ≤ 3*budget r + 7/2) :
    4 + (8/5)*(2*F/(7/8-2*eta r) + (4/5)*budget r) ≤ (r.K : ℝ) := by
  obtain ⟨_,_,_,_,_,_,_,hg,hk,hl⟩ := table_facts hr
  have hs : 0 < envelope r.radius := by omega
  have hk4 : 4 ≤ r.K := by omega
  have hg0 := Nat.le_of_lt hg
  have hl' : 80 * (3*(r.E : ℝ) + 1400) * (200*envelope r.radius) +
      32 * (r.E : ℝ) * (175*envelope r.radius - 2*r.E : ℝ) ≤
      ((r.K : ℝ)-4)*25*400*(175*envelope r.radius - 2*r.E : ℝ) := by
    exact_mod_cast hl
  have hg' : 2 * (r.E : ℝ) < 175 * (envelope r.radius : ℝ) := by exact_mod_cast hg
  have den : 0 < (175 * (envelope r.radius : ℝ) - 2*r.E) := by linarith
  have hd : 0 < 200 * (envelope r.radius : ℝ) := by positivity
  have eq : 7/8-2*eta r =
      (175 * (envelope r.radius : ℝ) - 2*r.E) / (200 * (envelope r.radius : ℝ)) := by
    unfold eta
    rw [← mul_div_assoc, sub_div, sub_left_inj, eq_div_iff hd.ne']
    ring
  rw [eq, div_div_eq_mul_div]
  unfold budget at hF ⊢
  have hh : 2*F*(200*(envelope r.radius : ℝ)) / (175 * (envelope r.radius : ℝ) - 2*r.E)
      ≤ ((r.K : ℝ) - 4)*5/8 - (4/5)*(r.E/400 : ℝ) := by
    rw [div_le_iff₀ den]
    linarith [mul_le_mul_of_nonneg_right hF hd.le]
  linarith

theorem accumulate_costs {r : Row} (hr : r ∈ rows)
    {a m : ℕ} {T F X J Y : ℝ} (hF : F ≤ 3*budget r + 7/2)
    (hx : 0 ≤ X) (hy : 0 ≤ Y) (hj : 0 ≤ J) (hc : X+Y+J+T ≤ budget r)
    (ha : (a : ℝ) ≤ (m:ℝ)/12 + 18 + 80*Y + 40*X +
      (4 + (8/5)*(2*F/(7/8-2*eta r) + (4/5)*budget r))*J) :
    (a:ℝ) ≤ 18 + (m:ℝ)/12 + (r.K : ℝ)*(budget r - T) := by
  have hk : 80 ≤ (r.K : ℝ) := by
    exact_mod_cast (table_facts hr).2.2.2.2.2.2.2.2.1
  linarith [mul_le_mul_of_nonneg_right (coefficient_bound hr hF) hj,
    mul_le_mul_of_nonneg_right hk hx, mul_le_mul_of_nonneg_right hk hy,
    mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg (α := ℝ) r.K)]

theorem budget_eq {δ : ℕ} (h1 : 1 ≤ δ) (h5 : δ ≤ 5) (b : Bool) :
    budget (row δ b) =
      if δ = 1 ∧ b = false then 3/2 else 28/25*(δ:ℝ) + 1/2 := by
  have h : δ = 1 ∨ δ = 2 ∨ δ = 3 ∨ δ = 4 ∨ δ = 5 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl <;> cases b <;>
    norm_num [budget,row,case1_clear,case1_singleton,case2,case3,case4,case5]

theorem radius_le {δ n M R : ℕ} (h1 : 1 ≤ δ) (h5 : δ ≤ 5) (b : Bool)
    (hn : 289*δ*δ < n) (hM : 2*n - δ ≤ M) (hwide : δ = 1 → 2400 < M)
    (hR : M < (R+1)*(R+1)) : (row δ b).radius ≤ R := by
  have hh := (table_facts (row_mem (δ := δ) b)).2.2.1
  unfold Row.n₀ at hh
  rw [row_delta h1 h5 b] at hh
  have hm : (row δ b).radius * (row δ b).radius ≤ M := by
    split_ifs at hh <;> omega
  by_contra! hr
  have hh' := Nat.mul_le_mul hr hr
  exact (Nat.not_le_of_gt hR) (hh'.trans hm)

/-- Final finite comparison starting from the master inequality with the
number of covering records `m` and the numerical remainder budget. -/
theorem real_cases_of_master {δ n x y z a m jx jy jz : ℕ} {T F X Y J : ℝ}
    (h1 : 1 ≤ δ) (h5 : δ ≤ 5) (b : Bool) (hn : 289*δ*δ < n)
    (hy : y ≤ x) (hz : z ≤ y)
    (hxj : x ≤ jx) (hyj : y ≤ jy) (hzj : z ≤ jz)
    (hT : χ jx / 4 + χ jy / 4 + (if δ = 1 then χ jz / 8 else 0) ≤ T)
    (hX : 0 ≤ X) (hY : 0 ≤ Y) (hJ : 0 ≤ J)
    (hc : X+Y+J+T ≤ budget (row δ b)) (hF : F ≤ 3*budget (row δ b) + 7/2)
    (hm : 12*m ≤ marks12 (row δ b) x y z)
    (ha : (a : ℝ) ≤ (m:ℝ) + 18 + 80*Y + 40*X +
      (4 + (8/5)*(2*F/(7/8-2*eta (row δ b)) + (4/5)*budget (row δ b)))*J)
    (hl : n - Nat.primeCounting (2*n) + (row δ b).excluded ≤ a) :
    False := by
  apply real_cases_of_witnesses h1 h5 b hn hy hz hxj hyj hzj hT (by linarith) _ hl
  apply accumulate_costs (row_mem b) hF hX hY hJ hc
  have hm' : 12*(m:ℝ) ≤ (marks12 (row δ b) x y z : ℝ) := by exact_mod_cast hm
  linarith

end
end Finite17
