import PrimeLedger

namespace Erdos708.IntegralBound

/-- The two consecutive pure powers occupy different summands of the stock. -/
private theorem pair_in_base (M : Nat) (D : Int) (z : Nat → Nat) (p k : Nat)
    (pos : 0 < D) (hp : 2 ≤ p) (hk : 3 ≤ k) (fit : p ^ k ≤ M) :
    capped D ((k : Int) * z p) + capped D (((k - 1 : Nat) : Int) * z p) ≤
      stockBase M D z p p := by
  let f := stockTerm M D z p p
  let js := List.range' 2 (M - 1)
  have prev : p ^ (k - 1) ≤ M :=
    le_trans (Nat.pow_le_pow_right (by omega) (Nat.sub_le k 1)) fit
  have h : k ∈ js := mem_stock_range hp (by omega) fit
  have h' : k - 1 ∈ js.erase k :=
    (List.mem_erase_of_ne (by omega : k - 1 ≠ k)).mpr (mem_stock_range hp (by omega) prev)
  have b : f (k-1) ≤ ((js.erase k).map f).sum := by
    apply List.single_le_sum _ _ (List.mem_map_of_mem h')
    intro x hx
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hx
    unfold f stockTerm capped hinge
    rw [if_pos rfl]
    split <;> omega
  have e : stockBase M D z p p = f k + ((js.erase k).map f).sum := by
    change (js.map f).sum = _
    rw [((List.perm_cons_erase h).map f).sum_eq, List.map_cons, List.sum_cons]
  rw [e]
  simpa only [f, stockTerm, if_pos rfl, if_pos fit, if_pos prev]
    using Int.add_le_add_left b (f k)

/-- The two highest pure powers pay the indicated amount. For k = 2 the
second charge vanishes, since a single prime has price at most D. -/
theorem stock_adjacent (M : Nat) (D : Int) (ps : List Nat) (z : Nat → Nat) (p k : Nat)
    (pos : 0 < D) (nd : ps.Nodup) (pr : ∀ q ∈ ps, Nat.Prime q)
    (zp : ∀ q ∈ ps, (z q : Int) ≤ D) (hp : p ∈ ps) (hk : 2 ≤ k) (fit : p ^ k ≤ M) :
    let K := min ((k : Int) * z p) (2*D)
    K - D + max (K - D - z p) 0 ≤ stockSum M D ps z p := by
  dsimp only
  have zle := zp p hp
  by_cases he : k = 2
  · subst k
    have b := stock_power M D ps z p 2 nd (fun q h => (pr q h).two_le) zp hp hk fit
    unfold capped hinge at b
    simp only [Nat.cast_ofNat] at b ⊢
    omega
  · have pair := pair_in_base M D z p k pos (pr p hp).two_le (by omega) fit
    have hs := le_trans pair ((stock_parts_le M D ps z p zle).2 p hp)
    rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one, Int.sub_mul, Int.one_mul] at hs
    unfold capped hinge at hs
    omega

/-- Savings left after first charges. For every other prime its first charge
is at most its stock. The selected prime pays at most its fee. -/
theorem stock_saving (M : Nat) (D : Int) (ps : List Nat) (z : Nat → Nat) (p : Nat)
    (pos : 0 < D) (nd : ps.Nodup) (pr : ∀ q ∈ ps, Nat.Prime q)
    (zp : ∀ q ∈ ps, (z q : Int) ≤ D) (hp : p ∈ ps) (hk : 2 ≤ Nat.log p M) :
    let K := min ((Nat.log p M : Int) * z p) (2*D)
    ((entries M D ps z).map (first D)).sum + (K-D + max (K-D-z p) 0 - (D-z p)) ≤
      (ps.map (stockSum M D ps z)).sum := by
  have hM : M ≠ 0 := by
    intro h
    rw [h, Nat.log_zero_right] at hk
    omega
  have b := stock_adjacent M D ps z p (Nat.log p M) pos nd pr zp hp hk
    (Nat.pow_log_le_self p hM)
  let f := first D ∘ ledgerEntry M D ps z
  let g := stockSum M D ps z
  have rest : ((ps.erase p).map f).sum ≤ ((ps.erase p).map g).sum :=
    List.sum_le_sum (fun q _ => min_le_right (D - (z q : Int)) (g q))
  have top : f p ≤ D - (z p : Int) := min_le_left _ (g p)
  dsimp only at b ⊢
  rw [entries, List.map_map]
  change (ps.map f).sum + _ ≤ (ps.map g).sum
  rw [((List.perm_cons_erase hp).map f).sum_eq, ((List.perm_cons_erase hp).map g).sum_eq,
    List.map_cons, List.sum_cons, List.map_cons, List.sum_cons]
  change _ ≤ g p at b
  omega

end Erdos708.IntegralBound
