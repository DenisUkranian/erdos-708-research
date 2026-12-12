import RootMultiplicity

namespace Erdos708.IntegralBound.Root
open Finset
noncomputable section

def fringe (T M : ℕ) := T.primeFactors.filter fun p => T.factorization p = 1 ∧ p*p ≤ M

def penalty (T M : ℕ) (D : ℤ) (p : ℕ) : ℕ :=
  if p ∈ fringe T M then 3*D.toNat else 0

variable {C n M s T : ℕ} {A : Finset ℕ} {D : ℤ} {u c : ℕ → ℕ}

theorem Demand.row (d : Demand A M s (g n) T) (r : Record C n A M s)
    (hc : 600 ≤ C) (big : 2401 ≤ M) (pos : 0 < D)
    (up : ∀ p ∈ T.primeFactors, (u p:ℤ) ≤ D)
    (share : ∀ p ∈ T.primeFactors, (↑(T.factorization p * c p) : ℤ) =
      residual D (ledgerEntry M D (primesOf T) u p))
    (xs : List ℕ) (sub : xs ⊆ primesOf T) (size : product xs ≤ M) :
    ((xs.map c).sum:ℤ) ≤ max (2*D - ((xs.map u).sum:ℤ)) 0 +
      ((xs.map (penalty T M D)).sum:ℤ) := by
  let es := entries M D (primesOf T) u
  have pr : ∀ p ∈ primesOf T, Nat.Prime p := fun _ hp =>
    (Nat.mem_primeFactors.mp (mem_toList.mp hp)).1
  have zp := fun p hp => up p (mem_toList.mp hp)
  have hg : ∀ e ∈ es, good D e := actual_good zp
  have h : LedgerBounds M D es u c T.factorization :=
    actual_ledger c T.factorization T.primeFactors.nodup_toList pr zp (fun p hp => share p (mem_toList.mp hp))
  have goodRow (ys : List ℕ) (i : ys ⊆ primesOf T) (fit : product ys ≤ M)
      (regular : ∀ p ∈ ys, p ∉ fringe T M) :
      ((ys.map c).sum:ℤ) ≤ max (2*D - ((ys.map u).sum:ℤ)) 0 := by
    have ok : ∀ p ∈ ys, FactorOK M D.toNat u c T.factorization p := by
      intro p hp
      have m := mem_toList.mp (i hp)
      have prime := pr p (i hp)
      have ep : 1 ≤ T.factorization p := (prime.pow_dvd_iff_le_factorization d.pos.ne').mp
        (by simpa using (Nat.mem_primeFactors.mp m).2.1 : p^1 ∣ T)
      have ex := d.exponent r hc p m (by
        by_contra! bad
        exact regular p hp (mem_filter.mpr ⟨m,by omega,bad.2⟩))
      have mem : ledgerEntry M D (primesOf T) u p ∈ es := List.mem_map_of_mem (i hp)
      exact ledger_factor big h _ mem (hg _ mem) ⟨prime.two_le,prime.eq_two_or_odd⟩ ex
    have test : Tests M D.toNat u c T.factorization ys := by
      intro p hp zs iz hm
      let e := ledgerEntry M D (primesOf T) u p
      have he : e ∈ es := List.mem_map_of_mem (i hp)
      have sb : zs ⊆ es.map Entry.p := by
        rw [show es.map Entry.p = primesOf T from entry_labels _ _ _ _]
        exact fun _ m => i (iz m)
      obtain ⟨V,hs,hd⟩ := h.cofactor e he zs sb hm
      have ht := residual_test D _ V e (hg e he) hs hd
      have eq := share p (mem_toList.mp (i hp))
      change residual D e ≤ max (2*D - (u p:ℤ) - _) 0 at ht
      change _ = residual D e at eq
      omega
    have := row_cost M D.toNat u c T.factorization ys big ok fit test
    omega
  induction l : xs.length using Nat.strongRecOn generalizing xs with
  | ind k ih =>
    by_cases reg : ∀ p ∈ xs, p ∉ fringe T M
    · exact (goodRow xs sub size reg).trans (le_add_of_nonneg_right (by positivity))
    push Not at reg
    obtain ⟨p,hp,m⟩ := reg
    have perm := List.perm_cons_erase hp
    have sm : product (xs.erase p) ≤ M := by
      rw [product_perm perm,product] at size
      exact (Nat.le_mul_of_pos_left _ (pr p (sub hp)).pos).trans size
    have prev := ih (xs.erase p).length (by rw [List.length_erase_of_mem hp]; have := List.length_pos_of_mem hp; omega)
      (xs.erase p) (fun _ hq => sub (List.mem_of_mem_erase hq)) sm rfl
    have cp := share p (mem_filter.mp m).1
    rw [(mem_filter.mp m).2.1,one_mul] at cp
    have he : ledgerEntry M D (primesOf T) u p ∈ es := List.mem_map_of_mem (sub hp)
    have g := hg _ he
    unfold good at g
    unfold residual fee at cp
    have pp : penalty T M D p = 3*D.toNat := if_pos m
    rw [(perm.map c).sum_eq,(perm.map (penalty T M D)).sum_eq]
    simp only [List.map_cons,List.sum_cons,pp,Int.natCast_add]
    omega

end
end Erdos708.IntegralBound.Root
