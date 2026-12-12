import SquareRootLimit
import WideFinal

namespace Erdos708.IntegralBound.Root
open Finset
open scoped Classical

/-- A first failure of the quadratic bound, with an attaining interval. -/
structure Record (C n : ℕ) (A : Finset ℕ) (M s : ℕ) : Prop where
  pos : 0 < n
  size : A.card = n
  top : M ∈ A
  bound : ∀ a ∈ A, 2 ≤ a ∧ a ≤ M
  attains : tau A M s = g n
  fails : (C * deficit n)^2 < n
  prior : ∀ m < n, 0 < m → m ≤ (C * deficit m)^2

theorem records (h : ¬ SquareRootLaw) (C : ℕ) :
    ∃ n A M s, Record C n A M s := by
  have bad : ∃ n, 0 < n ∧ (C * deficit n)^2 < n := by
    by_contra! ok
    exact h (squareRootLaw_iff.mpr ⟨C^2, fun n hn => by simpa [mul_pow] using ok n hn⟩)
  obtain ⟨pos,f⟩ := Nat.find_spec bad
  obtain ⟨A,M,s,sz,t,b,e⟩ := (g_isGreatest _ pos).1
  exact ⟨_,A,M,s,pos,sz,t,b,e,f,fun m lt mp =>
    le_of_not_gt fun fail => Nat.find_min bad lt ⟨mp,fail⟩⟩

variable {C n M s : ℕ} {A : Finset ℕ}

theorem Record.big (r : Record C n A M s) : C^2 < n :=
  lt_of_le_of_lt (Nat.pow_le_pow_left (Nat.le_mul_of_pos_right C (deficit_pos n r.pos)) 2) r.fails

theorem Record.narrow (r : Record C n A M s) (hc : 5 ≤ C) : M < (2*n)^5 := by
  by_contra! w
  rw [← r.size] at w
  obtain ⟨B,i,b,d⟩ := sqrt_wide M s A (r.size.symm ▸ r.pos) r.bound w
  rw [r.size] at b
  have l := Nat.sInf_le (s := coverSizes A M s) (m := B.card) ⟨B,i,rfl,d⟩
  change tau A M s ≤ B.card at l
  rw [r.attains] at l
  have e : n.sqrt ≤ 4 * deficit n := by unfold deficit; omega
  have a := Nat.mul_le_mul_right (deficit n) hc
  have p := deficit_pos n r.pos
  have f := r.fails
  have h := Nat.lt_succ_sqrt n
  have t : n.sqrt + 1 ≤ C * deficit n := by omega
  nlinarith

theorem Record.step (r : Record C n A M s) (hc : 0 < C) (hn : 1 < n) :
    g (n-1) + 1 < g n := by
  have e : deficit n ≤ deficit (n-1) := by
    by_contra! lt
    have a := Nat.pow_lt_pow_left (Nat.mul_lt_mul_of_pos_left lt hc) (show 2 ≠ 0 by decide)
    have b := r.prior (n-1) (by omega) (by omega)
    have := r.fails
    omega
  unfold deficit at e
  have := g_lt_two_mul_unconditional n r.pos
  omega
end Erdos708.IntegralBound.Root
