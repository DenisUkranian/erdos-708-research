import SPTransfer
import PrimeDrop
import CommonPrime
import ShiftTau

/-!
The remaining upper estimate can be restricted to bounded data at each n.
No assertion is made that these estimates hold for all n.
-/
namespace Erdos708.IntegralBound
open Finset Filter

/-- All source rows are composite, with no prime dividing every row.
The interval and shift are bounded in terms of n and the source product. -/
def CoreInstance (A : Finset ℕ) (M s : ℕ) : Prop :=
  M ∈ A ∧ (∀ a ∈ A, 2 ≤ a ∧ a ≤ M) ∧
  (∀ a ∈ A, ¬ a.Prime) ∧ (¬ ∃ p : ℕ, p.Prime ∧ ∀ a ∈ A, p ∣ a) ∧
  2*A.card < M + sqrtSaving A.card ∧ M < (2*A.card)^5 ∧
  2*A.card + 2*A.card.sqrt < totalOmega A ∧ s < ∏ a ∈ A, a

def CoreBound (K : ℕ) : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ (A : Finset ℕ) (M s : ℕ), A.card = n →
    CoreInstance A M s → tau A M s + n.sqrt/K ≤ 2*n

private def target (K N n : ℕ) := min (n-N) (n.sqrt/K)

private theorem target_step (K N n : ℕ) (hk : 8 ≤ K) :
    target K N (n+1) ≤ target K N n + 1 := by
  have kp : 0 < K := by omega
  have h : (n+1).sqrt ≤ n.sqrt+1 := by
    have a := Nat.lt_succ_sqrt n
    simp only [Nat.succ_eq_add_one] at a
    by_contra! b
    have := Nat.mul_self_lt_mul_self b
    have := Nat.sqrt_le (n+1)
    omega
  have step : (n+1).sqrt / K ≤ n.sqrt / K + 1 := by
    apply Nat.le_of_lt_succ
    apply (Nat.div_lt_iff_lt_mul kp).mpr
    have h1 := (Nat.div_lt_iff_lt_mul kp).mp (Nat.lt_succ_self (n.sqrt/K))
    simp only [Nat.succ_eq_add_one] at h1
    rw [Nat.succ_mul]
    omega
  unfold target
  omega

private theorem target_bound (K N n : ℕ) (hk : 8 ≤ K) (hn : 0 < n) :
    target K N n ≤ sqrtSaving n := by
  have h : n ≤ 64 * (sqrtSaving n)^2 :=
    (sqrtSaving_spec n hn _).mp le_rfl
  have hl : n.sqrt ≤ 8 * sqrtSaving n := by
    by_contra! bad
    nlinarith [Nat.mul_self_lt_mul_self bad, Nat.sqrt_le n]
  have hdiv : n.sqrt / K ≤ n.sqrt / 8 := Nat.div_le_div_left hk (by decide)
  unfold target
  omega

theorem core_lift (K N : ℕ) (hk : 8 ≤ K) (hN : 4096 ≤ N)
    (core : ∀ n ≥ N, ∀ (A : Finset ℕ) (M s : ℕ), A.card = n →
      CoreInstance A M s → tau A M s + n.sqrt/K ≤ 2*n)
    (A : Finset ℕ) (M s : ℕ) (hM : M ∈ A) (bound : ∀ a ∈ A, 2 ≤ a ∧ a ≤ M) :
    tau A M s + min (A.card-N) (A.card.sqrt/K) ≤ 2*A.card := by
  have hn := card_pos.mpr (show A.Nonempty from ⟨M,hM⟩)
  change tau A M s + target K N A.card ≤ 2*A.card
  by_cases low : A.card ≤ N
  · have up : tau A M s ≤ g A.card := (g_isGreatest _ hn).2 ⟨A,M,s,rfl,hM,bound,rfl⟩
    have := g_lt_two_mul_unconditional A.card hn
    unfold target
    omega
  by_cases ready : KnownRange A M
  · have := tau_known A M s hn bound ready
    have := target_bound K N A.card hk hn
    omega
  by_cases few : totalOmega A ≤ 2*A.card + 2*A.card.sqrt
  · have := sqrt_omega_extended A M s (by omega) bound few
    have := target_bound K N A.card hk hn
    omega
  by_cases comp : ∀ a ∈ A, ¬ a.Prime
  case neg =>
    push Not at comp
    obtain ⟨p,hp,pp⟩ := comp
    obtain ⟨A',M',c,hm,b,le,up⟩ := drop_prime_row A M s p (by omega) hp pp bound
    have prev := core_lift K N hk hN core A' M' s hm b
    change tau A' M' s + target K N A'.card ≤ 2*A'.card at prev
    have step := target_step K N A'.card hk
    rw [c] at step
    omega
  by_cases common : ∃ p : ℕ, p.Prime ∧ ∀ a ∈ A, p ∣ a
  · obtain ⟨p,pp,d⟩ := common
    obtain ⟨A',M',s',c,hm,b,lt,up⟩ := common_prime_reduction A M s p hM bound pp d comp
    have prev := core_lift K N hk hN core A' M' s' hm b
    rw [c] at prev
    unfold target
    omega
  have pos := prod_pos (s := A) (f := fun i => i) (fun a ha => show 0 < a by
    have := bound a ha
    omega)
  rw [tau_residue A M s bound]
  have inst : CoreInstance A M (s % ∏ a ∈ A, a) := by
    unfold KnownRange at ready
    push Not at ready
    exact ⟨hM,bound,comp,common,by omega,by omega,by omega,Nat.mod_lt _ pos⟩
  have := core A.card (by omega) A M _ rfl inst
  unfold target
  omega
termination_by A.card + M
decreasing_by all_goals omega

theorem core_iff_eventual (K : ℕ) (hk : 8 ≤ K) :
    CoreBound K ↔ ∀ᶠ n : ℕ in atTop, g n + n.sqrt/K ≤ 2*n := by
  constructor
  · intro h
    obtain ⟨N,hN⟩ := eventually_atTop.mp h
    filter_upwards [eventually_ge_atTop (2*(max N 4096))] with n hn
    have hp : 0 < n := by omega
    obtain ⟨A,M,s,c,m,b,e⟩ := (g_isGreatest n hp).1
    have cl := core_lift K (max N 4096) hk (le_max_right _ _)
      (fun i hi => hN i ((le_max_left _ _).trans hi)) A M s m b
    rw [c,e] at cl
    have sml : n.sqrt ≤ n := by nlinarith [Nat.sqrt_le n]
    have : n.sqrt/K ≤ n.sqrt/8 := Nat.div_le_div_left hk (by decide)
    omega
  · intro h
    filter_upwards [h,eventually_ge_atTop 1] with n hn hp
    intro A M s c ins
    have up : tau A M s ≤ g n := (g_isGreatest n hp).2 ⟨A,M,s,c,ins.1,ins.2.1,rfl⟩
    exact (Nat.add_le_add_right up _).trans hn

theorem requested_iff_core : RequestedBound ↔ CoreBound 20000000 := by
  rw [core_iff_eventual _ (by decide)]
  constructor
  · intro h
    filter_upwards [h] with n hn
    unfold requestedSaving at hn
    omega
  · intro h
    filter_upwards [h,eventually_ge_atTop (40000000*40000000)] with n hn lo
    have t : 40000000 ≤ n.sqrt := Nat.le_sqrt.mpr lo
    unfold requestedSaving
    omega

theorem squareRootLaw_iff_core : SquareRootLaw ↔ ∃ K : ℕ, 8 ≤ K ∧ CoreBound K := by
  rw [squareRootLaw_iff]
  constructor
  · rintro ⟨C,hC⟩
    refine ⟨C+8,by omega,(core_iff_eventual _ (by omega)).mpr ?_⟩
    filter_upwards [eventually_ge_atTop 1] with n hn
    have h : n.sqrt ≤ (C+8)*deficit n := by
      by_contra! bad
      have a := Nat.mul_self_lt_mul_self bad
      have b : C*(deficit n)^2 ≤ ((C+8)*deficit n)^2 := by
        rw [mul_pow]
        exact Nat.mul_le_mul_right _ (by nlinarith)
      nlinarith [Nat.sqrt_le n,hC n hn]
    have d : n.sqrt / (C+8) ≤ deficit n := by
      have : n.sqrt / (C+8) ≤ (C+8)*deficit n/(C+8) := Nat.div_le_div_right h
      rwa [Nat.mul_div_cancel_left _ (by omega)] at this
    have := g_lt_two_mul_unconditional n hn
    unfold deficit at d
    omega
  · rintro ⟨K,hk,core⟩
    obtain ⟨N,hN⟩ := eventually_atTop.mp ((core_iff_eventual _ hk).mp core)
    refine ⟨max N ((2*K)^2), fun n hn => ?_⟩
    have dp := deficit_pos n hn
    by_cases big : N ≤ n
    · have ub : n.sqrt/K ≤ deficit n := by
        have := hN n big
        unfold deficit
        omega
      have s : n.sqrt < (deficit n+1)*K :=
        (Nat.div_lt_iff_lt_mul (by omega : 0 < K)).mp (by omega)
      have up : n.sqrt+1 ≤ (2*K)*deficit n := by
        have t := Nat.mul_le_mul_right K (show deficit n+1 ≤ 2*deficit n by omega)
        nlinarith
      calc
        n ≤ (n.sqrt+1)^2 := by rw [pow_two]; exact (Nat.lt_succ_sqrt n).le
        _ ≤ ((2*K)*deficit n)^2 := Nat.pow_le_pow_left up 2
        _ ≤ _ := by rw [mul_pow]; exact Nat.mul_le_mul_right _ (le_max_right _ _)
    · exact le_trans ((le_of_not_ge big).trans (le_max_left _ _))
        (Nat.le_mul_of_pos_right _ (pow_pos dp _))

#print axioms requested_iff_core
#print axioms squareRootLaw_iff_core
end Erdos708.IntegralBound
