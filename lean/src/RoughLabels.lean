import RoughLift
namespace Erdos708.IntegralBound.Root
open Finset Filter Real
noncomputable section
open scoped Classical

def leaders (S : Finset ℕ) (x : ℕ) := S.filter fun p => p ∣ x

def leader (S : Finset ℕ) (x : ℕ) :=
  if h : (leaders S x).Nonempty then (leaders S x).min' h else 1

theorem leader_mem (S : Finset ℕ) (x : ℕ) (e : leader S x ≠ 1) :
    leader S x ∈ S ∧ leader S x ∣ x := by
  unfold leader at *
  split at * <;> rename_i h
  · simp only [dif_pos h]
    exact mem_filter.mp (min'_mem _ h)
  contradiction

theorem leader_small (S : Finset ℕ) (x p : ℕ) (m : p ∈ S) (d : p ∣ x) :
    leader S x ≤ p := by
  have a : p ∈ leaders S x := mem_filter.mpr ⟨m,d⟩
  rw [leader,dif_pos (show (leaders S x).Nonempty from ⟨_,a⟩)]
  exact min'_le _ _ a

def earlier (S : Finset ℕ) (k : ℕ) := S.filter fun p => p < k

theorem leader_mul (S : Finset ℕ) (x y k : ℕ) (pr : ∀ p ∈ S, Nat.Prime p)
    (l : leader S x = k) (ne : k ≠ 1) (ok : divHits (earlier S k) y = 0) :
    k = leader S (x*y) := by
  subst k
  obtain ⟨m,d⟩ := leader_mem S x ne
  have a : leader S x ∈ leaders S (x*y) := mem_filter.mpr ⟨m,d.trans (dvd_mul_right _ _)⟩
  have h : (leaders S (x*y)).Nonempty := ⟨_,a⟩
  apply le_antisymm _ (leader_small S (x*y) _ m (d.trans (dvd_mul_right _ _)))
  change leader S x ≤ (if b : (leaders S (x*y)).Nonempty then (leaders S (x*y)).min' b else 1)
  rw [dif_pos h]
  let p := (leaders S (x*y)).min' h
  obtain ⟨mp,dv⟩ := mem_filter.mp (min'_mem _ h)
  rcases (pr p mp).dvd_mul.mp dv with dx|dy
  · exact leader_small S x p mp dx
  by_contra! lt
  have c : 0 < divHits (earlier S (leader S x)) y :=
    card_pos.mpr ⟨p,mem_filter.mpr ⟨mem_filter.mpr ⟨mp,lt⟩,dy⟩⟩
  omega

theorem large_bright (P : Finset ℕ) (z : ℕ → ℝ) (M d p U : ℕ)
    (sm : SmallMass P z M) (hot : 1 < hotCapped P z d) (dp : 0 < d)
    (dr : d ≤ M.sqrt) (u : U^10 ≤ M.sqrt) (up : 0 < U)
    (m : p ∈ d.primeFactors) (l : M.sqrt/U < p) : p ∈ bright P z M := by
  obtain ⟨pr,dv,_⟩ := Nat.mem_primeFactors.mp m
  have pl := (Nat.le_of_dvd dp dv).trans dr
  obtain ⟨a,eq⟩ := dv
  have ap := Nat.pos_of_mul_pos_left (eq ▸ dp : 0 < p*a)
  have au : a ≤ U := by
    have b := (Nat.div_lt_iff_lt_mul up).mp l
    rw [eq] at dr
    by_contra! bad
    exact b.not_ge ((Nat.mul_le_mul_left _ bad.le).trans dr)
  have h := sm (a^10) (by positivity) (Nat.le_sqrt.mp ((Nat.pow_le_pow_left au _).trans u))
  rw [mass_power P z a 10 ap] at h
  norm_num at h
  have r := hot.trans_le (show hotCapped P z d ≤ mass P z d from sum_le_sum fun _ _ => min_le_right _ _)
  rw [eq,mass_mul P z pr.ne_zero ap.ne',prime_mass P z pr] at r
  by_cases e : p ∈ P
  · rw [if_pos e] at r
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨e,Nat.le_sqrt.mp pl⟩,by linarith⟩
  rw [if_neg e] at r
  linarith

end
end Erdos708.IntegralBound.Root
