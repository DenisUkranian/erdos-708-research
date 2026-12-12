import RootRange

/-! A scoped extremum always uses M = max A and arbitrary positive shifts.
The hypotheses of the general theorem identify exactly where the two
sides of the asymptotic come from. -/
namespace Erdos708.IntegralBound
open Finset Asymptotics Filter Real

def valuesOn (P : Finset ℕ → ℕ → Prop) (n : ℕ) : Set ℕ :=
  {k | ∃ (A : Finset ℕ) (M s : ℕ), A.card = n ∧ M ∈ A ∧
    (∀ a ∈ A, 2 ≤ a ∧ a ≤ M) ∧ P A M ∧ tau A M s = k}

noncomputable def gOn (P : Finset ℕ → ℕ → Prop) (n : ℕ) := sSup (valuesOn P n)

def WideClass (A : Finset ℕ) (M : ℕ) := (2*A.card)^5 ≤ M
def OmegaClass (A : Finset ℕ) (_ : ℕ) := totalOmega A ≤ 2*A.card + sqrtSaving A.card
def PairClass (A : Finset ℕ) (_ : ℕ) := SemiprimeSource A

def ContainsExamples (P : Finset ℕ → ℕ → Prop) :=
  ∀ A M, WideClass A M → PairClass A M → P A M

theorem bounds_on (P : Finset ℕ → ℕ → Prop)
    (inRange : ∀ A M, P A M → KnownRange A M) (ex : ContainsExamples P)
    (n : ℕ) (hn : 0 < n) :
    2*(n:ℝ) - √(6*(n:ℝ)) + 1/2 < (gOn P n:ℝ) ∧
      gOn P n + sqrtSaving n ≤ 2*n := by
  have ht : sqrtSaving n ≤ 2*n := by
    rw [sqrtSaving_spec n hn]
    nlinarith
  have hu : 2*n - sqrtSaving n ∈ upperBounds (valuesOn P n) := by
    rintro k ⟨A,M,s,c,_,b,h,rfl⟩
    have := tau_known A M s (by omega) b (inRange A M h)
    change tau A M s ≤ 2*n - sqrtSaving n
    rw [c] at this
    omega
  have hsize : gOn P n ≤ 2*n - sqrtSaving n := csSup_le' hu
  let d := 2*n - gOn P n
  have small : d*(d+1) < 6*n := by
    by_contra! bad
    obtain ⟨A,M,s,c,m,b,w,p,h⟩ := large_band_witness n d ((2*n)^5) hn bad
    have valid : P A M := ex A M (by unfold WideClass; rwa [c]) p
    have lower : tau A M s ≤ gOn P n :=
      le_csSup (s := valuesOn P n) ⟨_,hu⟩ ⟨A,M,s,c,m,b,valid,rfl⟩
    unfold d at h
    omega
  have sc : (d:ℝ)*((d:ℝ)+1) + 1 ≤ 6*(n:ℝ) := by
    exact_mod_cast (show d*(d+1)+1 ≤ 6*n from small)
  have sr : (d:ℝ)+1/2 < √(6*(n:ℝ)) := (Real.lt_sqrt (by positivity)).mpr (by nlinarith)
  have dd : (d:ℝ) = 2*(n:ℝ) - (gOn P n:ℝ) := by
    rw [show d = 2*n - gOn P n from rfl, Nat.cast_sub (by omega)]
    push_cast
    rfl
  exact ⟨by linarith, by omega⟩

def SquareRootLawOn (P : Finset ℕ → ℕ → Prop) : Prop :=
  (fun n : ℕ => 2*(n:ℝ) - (gOn P n:ℝ)) =Θ[atTop] (fun n => √(n:ℝ))

theorem squareRootLaw_on (P : Finset ℕ → ℕ → Prop)
    (inRange : ∀ A M, P A M → KnownRange A M) (ex : ContainsExamples P) :
    SquareRootLawOn P := by
  have two (n : ℕ) (hn : 0 < n) :
      √(n:ℝ) ≤ 8 * ‖2*(n:ℝ) - (gOn P n:ℝ)‖ ∧
      ‖2*(n:ℝ) - (gOn P n:ℝ)‖ ≤ √6 * √(n:ℝ) := by
    obtain ⟨lo,hi⟩ := bounds_on P inRange ex n hn
    have cost : (gOn P n:ℝ) + sqrtSaving n ≤ 2*(n:ℝ) := by exact_mod_cast hi
    have h : (n:ℝ) ≤ 64*(sqrtSaving n:ℝ)^2 :=
      by exact_mod_cast (sqrtSaving_spec _ hn _).mp (le_refl (sqrtSaving n))
    have root : √(n:ℝ) ≤ 8*(sqrtSaving n:ℝ) :=
      Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
    rw [Real.norm_of_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) (sqrtSaving n)] :
      0 ≤ 2*(n:ℝ) - (gOn P n:ℝ)), ← Real.sqrt_mul (by norm_num)]
    constructor <;> linarith
  constructor
  · apply IsBigO.of_bound √6
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [Real.norm_of_nonneg (sqrt_nonneg _)]
    exact (two n hn).2
  · apply IsBigO.of_bound 8
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [Real.norm_of_nonneg (sqrt_nonneg _)]
    exact (two n hn).1

theorem pair_in_omega (A : Finset ℕ) (M : ℕ) (h : PairClass A M) : OmegaClass A M := by
  unfold OmegaClass
  rw [totalOmega_semiprime A h]
  omega

theorem squareRootLaw_semiprimes : SquareRootLawOn PairClass :=
  squareRootLaw_on _ (fun A M h => Or.inr (Or.inl (pair_in_omega A M h))) (fun _ _ _ h => h)

theorem squareRootLaw_omega : SquareRootLawOn OmegaClass :=
  squareRootLaw_on _ (fun _ _ h => Or.inr (Or.inl h)) (fun A M _ h => pair_in_omega A M h)

theorem squareRootLaw_wide : SquareRootLawOn WideClass :=
  squareRootLaw_on _ (fun _ _ h => Or.inl h) (fun _ _ h _ => h)

theorem squareRootLaw_known : SquareRootLawOn KnownRange :=
  squareRootLaw_on _ (fun _ _ h => h) (fun _ _ h _ => Or.inl h)

theorem known_bounds (n : ℕ) (hn : 0 < n) :
    2*(n:ℝ) - √(6*(n:ℝ)) + 1/2 < (gOn KnownRange n:ℝ) ∧
      gOn KnownRange n + sqrtSaving n ≤ 2*n :=
  bounds_on _ (fun _ _ h => h) (fun _ _ h _ => Or.inl h) n hn

#print axioms known_bounds
#print axioms squareRootLaw_known
#print axioms squareRootLaw_wide
#print axioms squareRootLaw_omega
#print axioms squareRootLaw_semiprimes
end Erdos708.IntegralBound
