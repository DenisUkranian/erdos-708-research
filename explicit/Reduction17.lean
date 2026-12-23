import Article708
import Interval708
import RootCore
import Batteries.Tactic.OpenPrivate

/-!
Exact statement, initial ranges and least counterexample for the 1/17 note.
The conclusion of this module is a reduction. The unrestricted coefficient
is defined as a proposition, not introduced as an axiom.
-/
namespace Erdos708.IntegralBound.Explicit
open Root Article Finset Real
open scoped Classical
noncomputable section

def save (n : ℕ) := ⌈√(n:ℝ) / 17⌉₊

def Uniform : Prop := ∀ n : ℕ, 0 < n → signedG n + save n ≤ 2*n

theorem save_iff (n t : ℕ) : save n ≤ t ↔ n ≤ (17*t)^2 := by
  rw [save,Nat.ceil_le,div_le_iff₀ (by norm_num),mul_comm,
    Real.sqrt_le_left (by positivity)]
  norm_cast

theorem integer_iff (n : ℕ) (hn : 0 < n) :
    signedG n + save n ≤ 2*n ↔ n ≤ (17*deficit n)^2 := by
  rw [signedG_eq n hn,← save_iff,deficit,Nat.le_sub_iff_add_le
    (g_lt_two_mul_unconditional n hn).le,add_comm]

theorem uniform_iff :
    Uniform ↔ ∀ n : ℕ, 0 < n → √(n:ℝ)/17 ≤ 2*(n:ℝ) - (signedG n:ℝ) := by
  have eq (n : ℕ) (hn : 0 < n) :
      signedG n + save n ≤ 2*n ↔ √(n:ℝ)/17 ≤ 2*(n:ℝ) - (signedG n:ℝ) := by
    rw [integer_iff n hn,signedG_eq n hn,← cast_deficit n hn,← save_iff,save,Nat.ceil_le]
  exact ⟨fun h n hn => (eq n hn).mp (h n hn),fun h n hn => (eq n hn).mpr (h n hn)⟩

theorem initial (n : ℕ) (hn : 0 < n) (hs : n ≤ 289) :
    signedG n + save n ≤ 2*n := by
  rw [signedG_eq n hn]
  have h : save n ≤ 1 := (save_iff _ _).mpr hs
  have := g_lt_two_mul_unconditional n hn
  omega

theorem save_le (n : ℕ) (hn : 0 < n) : save n ≤ sqrtSaving n := by
  have h := (sqrtSaving_spec n hn _).mp le_rfl
  apply (save_iff _ _).mpr
  rw [mul_pow]
  exact h.trans (Nat.mul_le_mul_right _ (by decide))

/-- Four unconditional ranges and the extension by total prime multiplicity. -/
theorem covered {A : Finset ℕ} {M s : ℕ} (ha : 0 < A.card)
    (hb : ∀ a ∈ A, 2 ≤ a ∧ a ≤ M)
    (ok : A.card ≤ 289 ∨ KnownRange A M ∨
      (4096 ≤ A.card ∧ totalOmega A ≤ 2*A.card + 2*A.card.sqrt)) :
    tau A M s + save A.card ≤ 2*A.card := by
  rcases ok with small | ordinary | ⟨big,mult⟩
  · obtain ⟨B,bi,bs,d⟩ := strict_cover A M s ha hb
    have h : tau A M s ≤ B.card := Nat.sInf_le (s := coverSizes A M s) ⟨B,bi,rfl,d⟩
    have t : save A.card ≤ 1 := (save_iff _ _).mpr small
    omega
  · have := tau_known A M s ha hb ordinary
    have := save_le A.card ha
    omega
  · have := sqrt_omega_extended A M s big hb mult
    have := save_le A.card ha
    omega

/-- A first failure with the least possible maximum and a reduced shift. -/
structure Obstruction (n : ℕ) (A : Finset ℕ) (M s : ℕ) : Prop extends Record 17 n A M s where
  size_lb : 290 ≤ n
  lower : 2*n - deficit n ≤ M
  upper : M < (2*n)^5
  previous : g (n-1) + 1 < g n
  composite : ∀ a ∈ A, ¬ a.Prime
  primitive : ¬ ∃ p : ℕ, p.Prime ∧ ∀ a ∈ A, p ∣ a
  reduced : s < ∏ a ∈ A, a
  outside : ¬ KnownRange A M
  many : 4096 ≤ n → 2*n+2*n.sqrt < totalOmega A

theorem first (fail : ¬ Uniform) : ∃ n A M s, Obstruction n A M s := by
  have bad : ∃ n, 0 < n ∧ (17*deficit n)^2 < n := by
    by_contra! all
    exact fail (fun n hn => (integer_iff n hn).mpr (all n hn))
  let n := Nat.find bad
  have hn : 0 < n := (Nat.find_spec bad).1
  have hfail : (17*deficit n)^2 < n := (Nat.find_spec bad).2
  have prev (j : ℕ) (lt : j < n) (pos : 0 < j) : j ≤ (17*deficit j)^2 :=
    le_of_not_gt fun b => Nat.find_min bad lt ⟨pos,b⟩
  have existsM : ∃ M, ∃ (A : Finset ℕ) (s : ℕ), Record 17 n A M s := by
    obtain ⟨A,M,s,sz,t,b,e⟩ := (g_isGreatest n hn).1
    exact ⟨M,A,s,hn,sz,t,b,e,hfail,prev⟩
  let M := Nat.find existsM
  obtain ⟨A,t,rt⟩ := Nat.find_spec existsM
  let s := t % (∏ a ∈ A, a)
  have r : Record 17 n A M s :=
    {rt with attains := (tau_residue A M t rt.bound).symm.trans rt.attains}
  have sz := r.size
  have big : 290 ≤ n := r.big
  have step := r.step (by decide) (by omega)
  have up : g n ≤ M := by
    obtain ⟨B,sub,hB,_⟩ := tau_attained A M s r.bound
    have h := card_le_card sub
    rw [Nat.card_Ioc] at h
    rw [r.attains] at hB
    omega
  have comp : ∀ a ∈ A, ¬ a.Prime := by
    intro a ha pr
    obtain ⟨B,L,c,top,b,_,lt⟩ := drop_prime_row A M s a (by omega) ha pr r.bound
    have h : tau B L s ≤ g (n-1) :=
      (g_isGreatest _ (by omega : 0 < n-1)).2 ⟨B,L,s,by omega,top,b,rfl⟩
    rw [r.attains] at lt
    omega
  have high : n < g n := by
    have h := Nat.le_self_pow (by decide : 2 ≠ 0) (17*deficit n)
    unfold deficit at h hfail
    omega
  have prim : ¬ ∃ p : ℕ, p.Prime ∧ ∀ a ∈ A, p ∣ a := by
    rintro ⟨p,hp,d⟩
    obtain ⟨B,L,u,c,top,b,lt,h⟩ :=
      common_prime_reduction A M s p r.top r.bound hp d comp
    have h' : tau B L u ≤ g n := (g_isGreatest _ hn).2 ⟨B,L,u,c.trans sz,top,b,rfl⟩
    rw [r.attains] at h
    have eq : tau B L u = g n := by omega
    exact Nat.find_min existsM lt ⟨B,u,hn,c.trans sz,top,b,eq,hfail,prev⟩
  have nope : ¬(A.card ≤ 289 ∨ KnownRange A M ∨
      (4096 ≤ A.card ∧ totalOmega A ≤ 2*A.card + 2*A.card.sqrt)) := by
    intro ok
    have hc := covered (s := s) (by omega : 0 < A.card) r.bound ok
    rw [r.attains,sz,← signedG_eq n hn] at hc
    exact (not_le_of_gt hfail) ((integer_iff n hn).mp hc)
  have prodpos := prod_pos (s := A) (f := fun a => a) (fun i h =>
    (show 0 < 2 by decide).trans_le (r.bound i h).1)
  refine ⟨n,A,M,s,r,big,?_,r.narrow (by decide),step,comp,prim,Nat.mod_lt _ prodpos,
    fun h => nope (Or.inr (Or.inl h)),?_⟩
  · unfold deficit
    omega
  · intro l
    by_contra! low
    exact nope (Or.inr (Or.inr (by rw [sz]; exact ⟨l,low⟩)))

end
end Erdos708.IntegralBound.Explicit
