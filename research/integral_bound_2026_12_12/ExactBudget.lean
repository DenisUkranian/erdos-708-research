import StrictResult
import CoverBudget

/-! Agreement of the extremal definition and the uniform positive interval budget. -/
namespace Erdos708.IntegralBound
open Finset Erdos708.CoverBudget

private theorem shifted_interval (s M : ℕ) :
    Ioc s (s+M) = Ico (s+1) (s+1+M) := by
  ext x
  simp only [mem_Ioc, mem_Ico]
  omega

theorem g_exact_budget {n k : ℕ} (hn : 0 < n) :
    g n ≤ k ↔ PositiveSuffices n k := by
  constructor
  · intro hk A hc lo s hs
    let M := A.sup id
    have ne : A.Nonempty := card_pos.mp (by omega)
    have hmax : M ∈ A := by
      obtain ⟨a,ha,eq⟩ := Finset.exists_mem_eq_sup A ne id
      exact (show M = a from eq).symm ▸ ha
    have hb : ∀ a ∈ A, 2 ≤ a ∧ a ≤ M := fun a ha =>
      ⟨lo a ha, Finset.le_sup (f := id) ha⟩
    have hu : tau A M (s-1) ≤ g n :=
      (g_isGreatest n hn).2 ⟨A,M,s-1,hc,hmax,hb,rfl⟩
    obtain ⟨B,sub,card,prod⟩ := tau_attained A M (s-1) hb
    rw [shifted_interval, Nat.sub_add_cancel hs] at sub
    exact ⟨B,sub,card.trans_le (hu.trans hk),prod⟩
  · intro hk
    obtain ⟨A,M,s,hc,hM,hb,eq⟩ := (g_isGreatest n hn).1
    obtain ⟨B,sub,card,dvd⟩ := hk A hc (fun a ha => (hb a ha).1) (s+1) (by omega)
    have maxeq : A.sup id = M :=
      le_antisymm (Finset.sup_le (fun a ha => (hb a ha).2)) (Finset.le_sup (f := id) hM)
    rw [maxeq, ← shifted_interval] at sub
    rw [← eq]
    exact (Nat.sInf_le (s := coverSizes A M s) (m := B.card) ⟨B,sub,rfl,dvd⟩).trans card

theorem g_eq_min_budget (n : ℕ) (hn : 0 < n) :
    g n = sInf {k : ℕ | PositiveSuffices n k} := by
  have h : PositiveSuffices n (g n) := (g_exact_budget hn).mp le_rfl
  exact le_antisymm ((g_exact_budget hn).mpr (Nat.sInf_mem
    (s := {k : ℕ | PositiveSuffices n k}) ⟨_,h⟩)) (Nat.sInf_le h)

#print axioms g_exact_budget
end Erdos708.IntegralBound
