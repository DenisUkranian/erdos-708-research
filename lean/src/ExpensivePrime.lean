import PriceReduction
import TopHinge
import CheapPrice

/-! Lemma 4. A cheap price satisfies M^z ≤ p^(2D). Multiplying
the separate inequalities avoids logarithms, rounding and real powers. -/
namespace Erdos708.IntegralBound

private theorem multiply_cheap (M D T : Nat) (z : Nat → Nat) (ps : List Nat)
    (big : 2401 ≤ M)
    (hp : ∀ p ∈ ps, 2 ≤ p) (pm : ∀ p ∈ ps, p ≤ M)
    (zp : ∀ p ∈ ps, z p ≤ D)
    (expo : ∀ p ∈ ps, M^19 < (T.factorization p)^40 * p^38)
    (cheap : ∀ p ∈ ps, M^(z p) ≤ p^(2*D)) :
    M^((ps.map (fun p => T.factorization p * z p + (D-z p))).sum) ≤
      (factors ps (fun p => T.factorization p))^(2*D) *
        M^((ps.map (fun p => Nat.log p M*z p-D)).sum) := by
  induction ps with
  | nil => simp [factors, product]
  | cons p ps ih =>
    have tail := ih (fun q h => hp q (by simp [h])) (fun q h => pm q (by simp [h]))
      (fun q h => zp q (by simp [h])) (fun q h => expo q (by simp [h]))
      (fun q h => cheap q (by simp [h]))
    have one := cheap_price M p (T.factorization p) (z p) D big (hp p (by simp))
      (pm p (by simp)) (zp p (by simp)) (expo p (by simp)) (cheap p (by simp))
    simp only [List.map_cons, List.sum_cons, pow_add]
    rw [show factors (p :: ps) (fun t => T.factorization t) =
      p^(T.factorization p) * factors ps (fun t => T.factorization t) from rfl,
      mul_pow, mul_mul_mul_comm]
    rw [pow_add] at one
    exact Nat.mul_le_mul one tail

private theorem summed_costs (M T : Nat) (D : Int) (z : Nat → Nat) (ps : List Nat)
    (pos : 0 < D) (zp : ∀ p ∈ ps, (z p : Int) ≤ D) :
    ((↑(ps.map (fun p => T.factorization p*z p+(D.toNat-z p))).sum : Int) =
      totalPrice ps z T + ((entries M D ps z).map (fee D)).sum) ∧
    ((↑(ps.map (fun p => Nat.log p M*z p-D.toNat)).sum : Int) =
      (ps.map (fun p => hinge D ((Nat.log p M : Int) * z p))).sum) := by
  simp only [entries, List.map_map, Function.comp_def, fee, ledgerEntry, totalPrice]
  induction ps with
  | nil => simp
  | cons p ps ih =>
    obtain ⟨a,b⟩ := ih (fun q h => zp q (by simp [h]))
    have h := zp p (by simp)
    simp only [List.map_cons, List.sum_cons, Int.natCast_add, Int.natCast_mul, a, b, hinge]
    omega

theorem LPData.expensive_prime {M T start n : Nat} {ps : List Nat}
    (a : LPData M T (intervalList M start) ps)
    (big : 2401 ≤ M) (lt : T < M^n) (pos : 0 < T)
    (nd : ps.Nodup) (allp : ∀ p, p ∈ ps ↔ Nat.Prime p ∧ p ∣ T)
    (pm : ∀ p ∈ ps, p ≤ M)
    (expo : ∀ p ∈ ps, M^19 < (T.factorization p)^40 * p^38)
    (bad : ¬ Covered n T (intervalList M start)) :
    ∃ p ∈ ps, p^(2*a.D.toNat) < M^(a.z p) := by
  have pr : ∀ p ∈ ps, Nat.Prime p := fun p hp => ((allp p).mp hp).1
  have fac := factors_of_support ps nd T pos allp
  have size : 2 * n ≤ (support (intervalList M start) a.x).length := by
    by_contra! h
    have inc : (support (intervalList M start) a.x).Sublist (intervalList M start) :=
      List.filter_sublist
    exact bad ⟨_,inc,inc.nodup (List.nodup_range' 1),h,
      support_product a.D T _ ps a.x valuation (fun p => T.factorization p)
        a.pos a.box (dvd_of_eq fac.symm) (fun i _ => factors_of_primes _ nd pr i) a.primal⟩
  have hg : ∀ e ∈ entries M a.D ps a.z, good a.D e := actual_good a.zp
  have mass := basis_mass a.D _ a.x _ a.bs valuation (fun p => T.factorization p)
    a.pos a.box hg a.sub a.tight a.active (by
      intro i hi
      simpa only [entries, ledgerEntry, List.map_map, Function.comp_def,
        totalPrice, valuation] using a.slack i hi)
  have cost := rounded_cost a.D _ a.x _ a.bs hg a.box a.sub a.rank mass
  have du := a.dual
  have top := top_hinge M start a.D ps a.z a.pos pr pm
  have low := Int.mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr size) a.pos.le
  obtain ⟨ha,hb⟩ := summed_costs M T a.D a.z ps a.pos a.zp
  have hpos := a.pos
  have coeff : (↑(n*(2*a.D.toNat)) : Int) = a.D * (↑(2*n) : Int) := by
    push_cast
    rw [Int.toNat_of_nonneg a.pos.le]
    ring
  have pay : n*(2*a.D.toNat) + (ps.map (fun p => Nat.log p M*a.z p-a.D.toNat)).sum ≤
      (ps.map (fun p => T.factorization p*a.z p+(a.D.toNat-a.z p))).sum := by
    apply Int.ofNat_le.mp
    rw [Int.natCast_add, coeff, ha, hb]
    omega
  by_contra! cheap
  have all := multiply_cheap M a.D.toNat T a.z ps big (fun p hp => (pr p hp).two_le) pm
    (fun p hp => by have := a.zp p hp; omega) expo cheap
  rw [fac] at all
  have cmp := le_trans (Nat.pow_le_pow_right (show 0 < M by omega) pay) all
  rw [pow_add, pow_mul] at cmp
  exact (Nat.not_le_of_lt (Nat.pow_lt_pow_left lt (by omega : 2*a.D.toNat ≠ 0)))
    (Nat.le_of_mul_le_mul_right cmp (pow_pos (by omega) _))

#print axioms LPData.expensive_prime
end Erdos708.IntegralBound
