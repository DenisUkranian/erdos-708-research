import RootRecords
import PrimeTopUp

namespace Erdos708.IntegralBound.Root
open Finset Erdos708.ForcedMultiples

/-- A private prime in an allocated factor of any failing divisor is small. -/
theorem Record.private_bound {C n M s : ℕ} {A : Finset ℕ}
    (r : Record C n A M s) (hc : 1 ≤ C)
    (a q d T : ℕ) (ha : a ∈ A) (pr : q.Prime) (da : q*d ∣ a)
    (rest : T ∣ ∏ x ∈ A.erase a, x) (priv : ¬ q ∣ T)
    (fails : ∀ X ⊆ Ioc s (s+M), X.card < g n → ¬ q*d*T ∣ ∏ x ∈ X, x) :
    q ≤ 2*n := by
  by_contra! large
  have hn : 1 < n := lt_of_le_of_lt (by simpa using Nat.pow_le_pow_left hc 2) r.big
  let U := A.erase a
  have sub : U ⊆ A := erase_subset _ _
  have size : U.card + 1 = n := (card_erase_add_one ha).trans r.size
  have ne : U.Nonempty := card_pos.mp (by omega)
  let m := U.max' ne
  have top : m ∈ U := U.max'_mem ne
  have small := (r.bound m (sub top)).2
  have src : ∀ x ∈ U, 2 ≤ x ∧ x ≤ m := fun x h =>
    ⟨(r.bound x (sub h)).1, U.le_max' x h⟩
  obtain ⟨B,bi,bs,bd⟩ := tau_attained U m s src
  have wide : B ⊆ Ioc s (s+M) := bi.trans (Ioc_subset_Ioc_right (Nat.add_le_add_left small _))
  have l : tau U m s ≤ g (n-1) := (g_isGreatest _ (by omega : 0 < n-1)).2
    ⟨U,m,s,by omega,top,src,rfl⟩
  have b : B.card + 1 < g n := by have := r.step hc hn; omega
  have t := rest.trans bd
  obtain ⟨lo,hi⟩ := r.bound a ha
  have fit := (Nat.le_of_dvd (by omega : 0 < a) da).trans hi
  have pos : 0 < q*d := Nat.pos_of_dvd_of_pos da (by omega)
  have forced (x) (h : x ∈ Ioc s (s+M)) (v : q*d ∣ x) : x ∈ B := by
    by_contra miss
    apply fails (insert x B) (insert_subset h wide) (by rwa [card_insert_of_notMem miss])
    rw [prod_insert miss]
    exact Nat.mul_dvd_mul v t
  have ex : ∃ x ∈ Ioc s (s+M), q*d ∣ x := by
    by_contra! no
    have := forced_divisor_count s M _ pos ∅ (fun x hx dx => (no x hx dx).elim)
    simp only [card_empty] at this
    exact (Nat.div_pos fit pos).not_ge this
  obtain ⟨x,hx,dx⟩ := ex
  have dv : q ∣ ∏ y ∈ B, y := (dvd_mul_right q d).trans
    (dx.trans (dvd_prod_of_mem (fun y => y) (forced x hx dx)))
  have both := (pr.coprime_iff_not_dvd.mpr priv).mul_dvd_of_dvd_of_dvd dv t
  have dp : 0 < d := Nat.pos_of_mul_pos_left pos
  have cnt := forced_divisor_count s M d dp B (by
    intro y hy dy
    by_contra miss
    apply fails (insert y B) (insert_subset hy wide) (by rwa [card_insert_of_notMem miss])
    rw [prod_insert miss,show q*d*T = d*(q*T) by ring]
    exact Nat.mul_dvd_mul dy both)
  have := (Nat.le_div_iff_mul_le dp).mpr fit
  have := g_lt_two_mul_unconditional n r.pos
  omega
end Erdos708.IntegralBound.Root
