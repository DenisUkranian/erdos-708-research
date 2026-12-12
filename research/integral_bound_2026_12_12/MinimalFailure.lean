import FinalReduction

/-!
A fully unconditional well-founded reduction to a divisor-minimal failure.
The positivity of the source product is supplied by the original problem
when needed.  This is an input to Build, NOT a proof that Build holds.
-/
namespace Erdos708.IntegralBound

theorem exists_minimal_failing_divisor {n T : Nat} {I : List Nat}
    (fail : ¬ Covered n T I) :
    ∃ d : Nat, d ∣ T ∧ ¬ Covered n d I ∧
      (∀ u : Nat, u < d → u ∣ d → Covered n u I) := by
  induction T using Nat.strongRecOn with
  | ind T ih =>
    by_cases smaller : ∃ u : Nat, u < T ∧ u ∣ T ∧ ¬ Covered n u I
    · obtain ⟨u, hu, hdiv, hfail⟩ := smaller
      obtain ⟨d, hd, hbad, hmin⟩ := ih u hu hfail
      exact ⟨d, Nat.dvd_trans hd hdiv, hbad, hmin⟩
    · refine ⟨T, Nat.dvd_refl T, fail, ?_⟩
      intro u hu hd
      apply Classical.byContradiction
      intro hfail
      exact smaller ⟨u, hu, hd, hfail⟩

theorem minimal_failure_divisor_of_source {n : Nat} {I : List Nat}
    {A : List Nat} (hfail : ¬ Covered n (product A) I) :
    ∃ d : Nat, d ∣ product A ∧ ¬ Covered n d I ∧
      (∀ u : Nat, u < d → u ∣ d → Covered n u I) :=
  exists_minimal_failing_divisor hfail

theorem minimal_failure_is_nonzero {n d T : Nat} {I : List Nat}
    (hT : 0 < T) (hd : d ∣ T) : 0 < d := by
  by_cases hz : d = 0
  · subst d
    obtain ⟨k, hk⟩ := hd
    have hzero : T = 0 := by simpa using hk
    omega
  · omega

theorem smaller_divisor_covers {n d u : Nat} {I : List Nat}
    (hmin : ∀ v : Nat, v < d → v ∣ d → Covered n v I)
    (hu : u ∣ d) (hlt : u < d) : Covered n u I :=
  hmin u hlt hu

#print axioms exists_minimal_failing_divisor
#print axioms minimal_failure_divisor_of_source
#print axioms smaller_divisor_covers

end Erdos708.IntegralBound
