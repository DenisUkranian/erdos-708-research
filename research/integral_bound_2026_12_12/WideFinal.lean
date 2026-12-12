import WideTwin
import WideOrdinary
import WidePlace
import WideRangeBridge

/-! A uniform square-root saving for wide intervals. -/

namespace Erdos708.IntegralBound
open Finset

/-- Either the ordinary rows pay the entire saving by pairing small blocks,
or the two-prime rows are numerous enough to pay it on their own. -/
private theorem saving_split (n u v : ℕ) (hn : n = u + v)
    (large : 2 ≤ (n.sqrt+3)/4) :
    ∃ h : ℕ, (h = 0 ∨ (3*h-2)^2 < v) ∧ (n.sqrt+3)/4 ≤ h + u/2 := by
  let g := (n.sqrt+3)/4
  by_cases enough : 2*g ≤ u
  · exact ⟨0,Or.inl rfl,by unfold g at *; omega⟩
  have gs : 2 ≤ g := large
  have hg : 4*g-3 ≤ n.sqrt := by unfold g; omega
  have lower := (Nat.pow_le_pow_left hg 2).trans (Nat.sqrt_le' n)
  refine ⟨g,Or.inr ?_,by unfold g; omega⟩
  have arithmetic : (3*g-2)^2 + 2*g ≤ (4*g-3)^2 := by
    obtain ⟨w,hw⟩ := Nat.exists_eq_add_of_le gs
    rw [hw,show 3*(2+w)-2 = 3*w+4 by omega,show 4*(2+w)-3 = 4*w+5 by omega]
    nlinarith
  omega

/-- For all positive lengths of source sets, the saving is at least one
quarter of the integer square root, rounded upward. -/
theorem sqrt_wide (M s : ℕ) (A : Finset ℕ) (hn : 0 < A.card)
    (bound : ∀ a ∈ A, 2 ≤ a ∧ a ≤ M) (wide : (2*A.card)^5 ≤ M) :
    ∃ C ⊆ Ioc s (s+M), C.card + (A.card.sqrt+3)/4 ≤ 2*A.card ∧
      (∏ a∈A,a) ∣ ∏ i∈C,i := by
  classical
  by_cases large : 2 ≤ (A.card.sqrt+3)/4
  swap
  · have stretch : 2*A.card^3 ≤ M := by
      calc
        _ ≤ (2*A.card)^3 := by nlinarith [Nat.zero_le (A.card^3)]
        _ ≤ (2*A.card)^5 := Nat.pow_le_pow_right (by omega) (by decide)
        _ ≤ M := wide
    have sub : A ⊆ Ioc 0 M := fun a ha =>
      mem_Ioc.mpr ⟨lt_of_lt_of_le (by decide) (bound a ha).1,(bound a ha).2⟩
    obtain ⟨C,hc,size,div⟩ := Erdos708.WideIntervalUpper.cover_wide_interval_strict
      (s := s) sub hn stretch
    exact ⟨C,hc,by omega,div⟩
  let t := 2*A.card
  let T := A.filter (IsTwin M t)
  let U := A \ T
  have sub : T ⊆ A := filter_subset _ _
  have count : A.card = U.card+T.card := (card_sdiff_add_card_eq_card sub).symm
  obtain ⟨h,many,save⟩ := saving_split _ _ _ count large
  obtain ⟨F,hf,B,hb,div,cost⟩ := twin_budget M s t h T (by
    intro a ha
    obtain ⟨ha',hy⟩ := mem_filter.mp ha
    obtain ⟨lo,up⟩ := bound a ha'
    exact ⟨by omega,up,hy⟩) many
  obtain ⟨P,D,hp,hd,eq,len⟩ := budget_ordinary M t U (by unfold t; omega) wide (by
    intro a ha
    obtain ⟨ha',hy⟩ := mem_sdiff.mp ha
    obtain ⟨lo,up⟩ := bound a ha'
    exact ⟨by omega,up,fun e => hy (mem_filter.mpr ⟨ha',e⟩)⟩)
  let W := (∏ a ∈ T, a) * P.prod
  have product_eq : (∏ a ∈ A, a) = W * D.prod := by
    rw [← prod_sdiff (f := fun a => a) sub]
    change (∏ a ∈ U, a) * (∏ a ∈ T, a) = (∏ a ∈ T, a) * P.prod * D.prod
    rw [eq, mul_comm (P.prod * D.prod), mul_assoc]
  have fit : W ∣ (∏ i∈F,i)*(B ++ P).prod := by
    rw [List.prod_append, ← mul_assoc]
    exact mul_dvd_mul_right div _
  have final_cost : F.card+(B ++ P).length+D.length+(A.card.sqrt+3)/4 ≤ t := by
    rw [List.length_append]
    unfold t
    omega
  obtain ⟨C,hc,sz,dvd⟩ := budget_place M s t _ W F (B ++ P) D hf
    (fun d he => (List.mem_append.mp he).elim (hb d) (hp d)) hd
    (by omega) product_eq fit (full_supply_finset A M s bound)
  exact ⟨C,hc,by unfold t at final_cost; omega,dvd⟩

#print axioms sqrt_wide
end Erdos708.IntegralBound
