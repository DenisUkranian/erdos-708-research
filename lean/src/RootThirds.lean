import RootTransfer

namespace Erdos708.IntegralBound.Root

private theorem thirds (ps : List ℕ) (n : ℕ) (nd : ps.Nodup)
    (h : ∀ p ∈ ps, p.Prime ∧ p ≤ n) : 3 * ps.length ≤ n + 6 := by
  let slot := fun p : ℕ => if p ≤ 3 then n/3+(p-1) else p/3
  have facts (p) (hp : p ∈ ps) : 2 ≤ p ∧ p ≤ n ∧ (p = 2 ∨ p%2 = 1) ∧
      (p = 3 ∨ p%3 ≠ 0) := by
    obtain ⟨pr,u⟩ := h p hp
    refine ⟨pr.two_le,u,pr.eq_two_or_odd,or_iff_not_imp_left.mpr fun ne dv => ?_⟩
    exact ne ((Nat.dvd_prime pr).mp (Nat.dvd_of_mod_eq_zero dv) |>.resolve_left (by decide)).symm
  have nd' : (ps.map slot).Nodup := by
    unfold List.Nodup at *
    apply List.pairwise_map.mpr
    refine List.Pairwise.imp_of_mem ?_ nd
    intro x y hx hy ne
    have a := facts x hx
    have b := facts y hy
    change slot x ≠ slot y
    unfold slot
    split <;> split <;> omega
  have cnt := third_slots n _ nd' (by
    intro x hx
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
    have := facts p hp
    unfold slot
    split <;> omega)
  rwa [List.length_map] at cnt

theorem witness_thirds (M s : ℕ) (D : ℤ) (ps : List ℕ) (u : ℕ → ℕ)
    (hd : 0 < D) (nd : ps.Nodup) (pr : ∀ p ∈ ps, p.Prime) (hi : ∀ p ∈ ps, (u p : ℤ) ≤ D) :
    3 * ((entries M D ps u).map (witness D)).sum ≤
      ((intervalList M s).map (siteWeight D ps u)).sum + 6*D := by
  let es := entries M D ps u
  let ws := (intervalList M s).map (siteWeight D ps u)
  have bound (e) (he : e ∈ es) : 0 ≤ witness D e ∧ witness D e ≤ D := by
    have g : good D e := actual_good hi e he
    unfold good at g
    unfold witness fee
    omega
  have w := actual_witnesses (M := M) (D := D) (z := u) s D D nd pr
    (fun e he _ => (bound e he).2) (fun e he _ => (bound e he).2)
  apply layer_thirds _ _ _ hd.le
  · intro v hv
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hv
    exact bound e he
  · intro v hv
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hv
    unfold siteWeight capped hinge
    omega
  · intro t ht
    let active := es.filter (fun e => decide (t ≤ witness D e))
    let n := (ws.filter (fun v => decide (t ≤ v))).length
    have ad : (active.map Entry.p).Nodup := (List.filter_sublist.map Entry.p).nodup w.distinct
    have cnt := thirds _ n ad (by
      intro p hp
      obtain ⟨e,he,rfl⟩ := List.mem_map.mp hp
      obtain ⟨m,l⟩ := List.mem_filter.mp he
      have many : (e.p:ℤ) ≤ n := w.many e m t ht (of_decide_eq_true l)
      exact ⟨pr _ (by rw [← entry_labels M D ps u]; exact List.mem_map_of_mem m),by omega⟩)
    rw [List.length_map] at cnt
    change 3 * layerCount (es.map (witness D)) t ≤ layerCount ws t + 6
    unfold layerCount
    rw [List.filter_map,List.length_map]
    exact_mod_cast cnt

end Erdos708.IntegralBound.Root
