import ResidualFinish
import IntervalLevelCover

namespace Erdos708.SaturationRepair
open Finset IntervalLevelCover

/-- Prime-power supply guaranteed when every multiple of `d` is already selected. -/
def factorialSupply (M d p : ℕ) := (M/d) * d.factorization p + (M/d).factorial.factorization p

/-- A finite proof tree for a fixed target length and cardinality budget. Its
indices name the outstanding factor and the number of unspent positions. -/
inductive Strategy (M K : ℕ) (D : ℕ → ℕ) : ℕ → ℕ → Prop where
  | finish {r s} : r.primeFactorsList.length ≤ s → Strategy M K D r s
  | fresh {r s d} : 0 < d → d ∣ r → K-(s+1) < M/d →
      Strategy M K D (r/d) s → Strategy M K D r (s+1)
  | split {r s d} : 0 < d → d ∣ r →
      Strategy M K D (r/d) s →
      Strategy M K D (reducedResidual r D (factorialSupply M d)) (s+1) →
      Strategy M K D r (s+1)

private theorem freshSiteCredit {P r d x : ℕ} {C : Finset ℕ} (hdr : d ∣ r)
    (paid : P ∣ (∏ z ∈ C,z)*r) (hnot : x ∉ C) (hdvd : d ∣ x) :
    P ∣ (∏ z ∈ insert x C,z)*(r/d) := by
  have hdiv : (∏ z ∈ C,z)*d ∣ ∏ z ∈ insert x C,z := by
    rw [prod_insert hnot,mul_comm x]
    exact mul_dvd_mul (dvd_refl _) hdvd
  have hh := mul_dvd_mul hdiv (dvd_refl (r/d))
  rw [mul_assoc,Nat.mul_div_cancel' hdr] at hh
  exact paid.trans hh

theorem strategySound {M K : ℕ} {D : ℕ → ℕ} {r s : ℕ} (plan : Strategy M K D r s)
    (start P : ℕ) (positive : 0 < P) (upper : ∀ p, P.factorization p ≤ D p)
    (supply : P ∣ ∏ x ∈ Ioc start (start+M),x) :
    ∀ (C : Finset ℕ), r ≠ 0 → C ⊆ Ioc start (start+M) → C.card+s ≤ K →
      P ∣ (∏ x ∈ C,x)*r →
      ∃ T, C ⊆ T ∧ T ⊆ Ioc start (start+M) ∧ T.card ≤ C.card+s ∧ P ∣ ∏ x ∈ T,x := by
  classical
  induction plan with
  | @finish r s small =>
    intro C rn sub _ paid
    obtain ⟨T,hCT,hTI,hk,hP⟩ := finishFromResidual positive rn sub paid supply
    exact ⟨T,hCT,hTI,hk.trans (Nat.add_le_add_left small _),hP⟩
  | @fresh r s d hd hdr hn _ ih =>
    intro C rn sub size paid
    have hcounts := countMultiples start M d hd
    have hh : start/d+M/d ≤ (start+M)/d := Nat.div_add_div_le_add_div
    have hc : C.card < ((Ioc start (start+M)).filter fun z => d ∣ z).card := by omega
    obtain ⟨x,hxf,hxC⟩ := Finset.exists_mem_notMem_of_card_lt_card hc
    obtain ⟨xI,dx⟩ := mem_filter.mp hxf
    have quo := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero rn) hdr) hd
    have hxcard := card_insert_of_notMem hxC
    obtain ⟨T,hCT,hTI,hk,hP⟩ := ih (insert x C) quo.ne' (insert_subset xI sub)
      (by omega) (freshSiteCredit hdr paid hxC dx)
    exact ⟨T,(subset_insert ..).trans hCT,hTI,by omega,hP⟩
  | @split r s d hd hdr _ _ ihF ihS =>
    intro C rn sub size paid
    rcases freshOrSaturated positive.ne' rn start M d hd hdr C sub paid D (fun p _ => upper p) with fresh | sat
    · obtain ⟨x,xI,_,_,hxcard,paid'⟩ := fresh
      have quo := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero rn) hdr) hd
      obtain ⟨T,hCT,hTI,hk,hP⟩ := ihF (insert x C) quo.ne' (insert_subset xI sub) (by omega) paid'
      exact ⟨T,(subset_insert ..).trans hCT,hTI,by omega,hP⟩
    · have nz : reducedResidual r D (factorialSupply M d) ≠ 0 := prod_ne_zero_iff.mpr (fun p hp =>
        pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero)
      exact ihS C nz sub size sat

#print axioms strategySound
end Erdos708.SaturationRepair
