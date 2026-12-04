import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace Erdos708.IndependentRounding
open Finset

/-- A box vector can be replaced by one with the same moments and at most one
fractional coordinate per moment. A maximum of the sum of squares on the
compact moment fiber cannot have a two-sided kernel direction. -/
theorem sparsify {α ι : Type*} [Fintype α] [Fintype ι] (w : ι → α → ℝ) (y : α → ℝ)
    (box : ∀ i, 0 ≤ y i ∧ y i ≤ 1) :
    ∃ z : α → ℝ, (∀ i, 0 ≤ z i ∧ z i ≤ 1) ∧
      (∀ p, (∑ i, z i * w p i) = ∑ i, y i * w p i) ∧
      ({i ∈ (univ : Finset α) | 0 < z i ∧ z i < 1}.card ≤ Fintype.card ι) := by
  classical
  let L (z : α → ℝ) : ι → ℝ := fun p => ∑ i, z i * w p i
  let K : Set (α → ℝ) := Set.Icc 0 1 ∩ L ⁻¹' {L y}
  have hL : Continuous L := by
    apply continuous_pi
    intro p
    unfold L
    fun_prop
  have hc : IsCompact K := isCompact_Icc.inter_right (isClosed_singleton.preimage hL)
  have hy : y ∈ K := ⟨⟨fun i => (box i).1,fun i => (box i).2⟩,rfl⟩
  let Q (z : α → ℝ) : ℝ := ∑ i, (z i)^2
  have hQ : Continuous Q := by unfold Q; fun_prop
  obtain ⟨z,zK,hmax⟩ := hc.exists_isMaxOn ⟨y,hy⟩ hQ.continuousOn
  have zbox (i : α) : 0 ≤ z i ∧ z i ≤ 1 := ⟨zK.1.1 i,zK.1.2 i⟩
  have zL : L z = L y := zK.2
  refine ⟨z,zbox,fun p => congrFun zL p,?_⟩
  let F := (univ : Finset α).filter (fun i => 0 < z i ∧ z i < 1)
  change F.card ≤ Fintype.card ι
  by_contra! many
  let C : F → ι → ℝ := fun i p => w p i
  have not_independent : ¬ LinearIndependent ℝ C := by
    intro h
    have hd := h.fintype_card_le_finrank
    simp only [Fintype.card_coe,Module.finrank_fintype_fun_eq_card] at hd
    exact (not_le.mpr many) hd
  obtain ⟨f,hkernel,i₀,hnz⟩ := Fintype.not_linearIndependent_iff.mp not_independent
  let g : α → ℝ := fun i => if hi : i ∈ F then f ⟨i,hi⟩ else 0
  have gi : g i₀ ≠ 0 := by simpa [g,i₀.property] using hnz
  have ker (p : ι) : L g p = 0 := by
    change ∑ i : α, g i * w p i = 0
    simp only [g,dite_mul,zero_mul]
    rw [← sum_attach_eq_sum_dite F (fun i => f i * w p i), ←univ_eq_attach]
    simpa [C,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using congrFun hkernel p
  let room (i : α) : ℝ := min (z i) (1-z i)/(1+|g i|)
  have room_pos (i : α) (hi : i ∈ F) : 0 < room i := by
    have h := (mem_filter.mp hi).2
    exact div_pos (lt_min h.1 (sub_pos.mpr h.2)) (by positivity)
  obtain ⟨a,ha,least⟩ := F.exists_min_image room ⟨i₀,i₀.property⟩
  let t := room a
  have tpos : 0 < t := room_pos a ha
  have window (i : α) (hi : i ∈ F) : t * |g i| ≤ min (z i) (1-z i) := by
    have h := least i hi
    have hp : 0 < 1+|g i| := by positivity
    change t ≤ min (z i) (1-z i) / (1+|g i|) at h
    have hh := (le_div_iff₀ hp).mp h
    nlinarith only [hh,tpos.le]
  have minus_plus (e : ℝ) (he : |e| ≤ t) : (fun i => z i + e*g i) ∈ K := by
    refine ⟨⟨?_,?_⟩,?_⟩
    · intro i
      by_cases hi : i ∈ F
      · have h := (mul_le_mul_of_nonneg_right he (abs_nonneg (g i))).trans ((window i hi).trans (min_le_left _ _))
        rw [← abs_mul] at h
        have hm := (abs_le.mp h).1
        change 0 ≤ z i + e * g i
        linarith
      · have hg : g i = 0 := by simp [g,hi]
        simpa [hg] using (zbox i).1
    · intro i
      by_cases hi : i ∈ F
      · have h := (mul_le_mul_of_nonneg_right he (abs_nonneg (g i))).trans ((window i hi).trans (min_le_right _ _))
        rw [← abs_mul] at h
        have hm := (abs_le.mp h).2
        change z i + e * g i ≤ 1
        linarith
      · have hg : g i = 0 := by simp [g,hi]
        simpa [hg] using (zbox i).2
    · change L (fun i => z i+e*g i) = L y
      rw [←zL]
      funext p
      change (∑ i : α,(z i+e*g i)*w p i) = ∑ i : α,z i*w p i
      simp only [add_mul,mul_assoc,sum_add_distrib,← mul_sum]
      rw [show (∑ i : α,g i*w p i) = 0 from ker p,mul_zero,add_zero]
  have up := hmax (minus_plus t (by simp [abs_of_pos tpos]))
  have down := hmax (minus_plus (-t) (by simp [abs_of_pos tpos]))
  change Q (fun i => z i+t*g i) ≤ Q z at up
  change Q (fun i => z i+(-t)*g i) ≤ Q z at down
  have gain : 0 < ∑ i : α, (g i)^2 :=
    sum_pos' (fun i _ => sq_nonneg (g i)) ⟨i₀,mem_univ _,sq_pos_of_ne_zero gi⟩
  have eq : Q (fun i => z i+t*g i) + Q (fun i => z i+(-t)*g i) =
      2 * Q z + 2*t^2*(∑ i : α, (g i)^2) := by
    unfold Q
    rw [←sum_add_distrib,mul_sum,mul_sum,←sum_add_distrib]
    apply sum_congr rfl
    intro i _
    ring
  have extra : 0 < 2*t^2*(∑ i : α,(g i)^2) := by positivity
  linarith only [up,down,eq,extra]

/-- Include total cost as one of the moments, then fill all positive sites. -/
theorem cover {α ι : Type*} [Fintype α] [Fintype ι] (weights : ι → α → ℝ) (y : α → ℝ)
    (box : ∀ i, 0 ≤ y i ∧ y i ≤ 1) (nn : ∀ p i, 0 ≤ weights p i) :
    ∃ S : Finset α, (S.card:ℝ) ≤ (∑ i, y i) + Fintype.card ι + 1 ∧
      ∀ p, (∑ i, y i * weights p i) ≤ ∑ i ∈ S, weights p i := by
  classical
  let W : Option ι → α → ℝ := fun p i => p.elim 1 (fun p => weights p i)
  obtain ⟨z,zb,mom,hf⟩ := sparsify W y box
  let S := (univ : Finset α).filter (fun i => 0 < z i)
  let F := (univ : Finset α).filter (fun i => 0 < z i ∧ z i < 1)
  have cm : (∑ i, z i) = ∑ i, y i := by simpa [W] using mom none
  have Fbound : (F.card:ℝ) ≤ Fintype.card ι + 1 := by exact_mod_cast (by simpa using hf : F.card ≤ Fintype.card ι + 1)
  have posCount : (S.card : ℝ) = ∑ i : α, if 0 < z i then (1:ℝ) else 0 :=
    (sum_boole (R := ℝ) _ univ).symm
  have fracCount : (F.card : ℝ) = ∑ i : α, if 0 < z i ∧ z i < 1 then (1:ℝ) else 0 :=
    (sum_boole (R := ℝ) _ univ).symm
  have point (i : α) : (if 0 < z i then (1:ℝ) else 0) ≤
      z i + (if 0 < z i ∧ z i < 1 then (1:ℝ) else 0) := by
    by_cases hp : 0 < z i
    · by_cases ht : z i < 1
      · simp [hp,ht,(zb i).1]
      · simp [hp,ht,le_of_not_gt ht]
    · simp [hp,(zb i).1]
  have hc := sum_le_sum (fun i (_ : i ∈ (univ : Finset α)) => point i)
  rw [sum_add_distrib, ←posCount, ←fracCount, cm] at hc
  refine ⟨S,by linarith,?_⟩
  intro p
  have eq : (∑ i, z i * weights p i) = ∑ i, y i * weights p i := by simpa [W] using mom (some p)
  rw [←eq, sum_filter]
  apply sum_le_sum
  intro i _
  by_cases hi : 0 < z i
  · rw [if_pos hi]
    exact (mul_le_mul_of_nonneg_right (zb i).2 (nn p i)).trans_eq (one_mul _)
  · rw [if_neg hi, le_antisymm (le_of_not_gt hi) (zb i).1,zero_mul]

#print axioms sparsify
#print axioms cover
end Erdos708.IndependentRounding
