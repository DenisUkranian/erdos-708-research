import RootHarmonic
import RootLocalization
import Mathlib.Data.Nat.Choose.Factorization

namespace Erdos708.IntegralBound.Root
open Finset Filter
noncomputable section

def smooth (t : ℕ) :=
  (Ioc 0 (t*t)).filter fun v => ∀ p ∈ v.primeFactors, p ≤ t

def freq (P : Finset ℕ) (z : ℕ → ℝ) := ∑ p ∈ P, z p / p

theorem smooth_size : ∀ᶠ t : ℕ in atTop, (t:ℝ)*t ≤ 100 * ((smooth t).card:ℝ) := by
  filter_upwards [harmonic_tail] with t h
  let U := Nat.primesLE (t*t) \ Nat.primesLE t
  let I := Ioc 0 (t*t)
  let B := fun p : ℕ => I.filter (fun v => p ∣ v)
  have sub : I ⊆ smooth t ∪ U.biUnion B := by
    intro v hv
    by_cases a : ∀ p ∈ v.primeFactors, p ≤ t
    · exact mem_union_left _ (mem_filter.mpr ⟨hv,a⟩)
    push Not at a
    obtain ⟨p,m,l⟩ := a
    obtain ⟨pr,dv,_⟩ := Nat.mem_primeFactors.mp m
    have hi := (Nat.le_of_dvd (mem_Ioc.mp hv).1 dv).trans (mem_Ioc.mp hv).2
    exact mem_union_right _ (mem_biUnion.mpr ⟨p,by simp [U,Nat.mem_primesLE,pr,hi,l.not_ge],
      mem_filter.mpr ⟨hv,dv⟩⟩)
  have a := (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left (card_biUnion_le) _))
  have cnt : (t:ℝ)*t ≤ (smooth t).card + ∑ p ∈ U, ((B p).card:ℝ) := by
    simp only [I,Nat.card_Ioc,Nat.sub_zero] at a
    exact_mod_cast a
  have bound : (∑ p ∈ U, ((B p).card:ℝ)) ≤ ((t:ℝ)*t) * (99/100) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left h (by positivity))
    rw [mul_sum]
    apply sum_le_sum
    intro p hp
    have pr := (Nat.mem_primesLE.mp (mem_sdiff.mp hp).1).2
    have e := Erdos708.IntervalLevelCover.countMultiples 0 (t*t) p pr.pos
    simp only [zero_add,Nat.zero_div,Nat.sub_zero] at e
    rw [show (B p).card = _ from e,mul_one_div]
    exact (le_div_iff₀ (by exact_mod_cast pr.pos : 0 < (p:ℝ))).mpr
      (by exact_mod_cast Nat.div_mul_le_self (t*t) p)
  linarith

theorem smooth_mass (t : ℕ) (P : Finset ℕ) (z : ℕ → ℝ)
    (pr : ∀ p ∈ P, Nat.Prime p) (nn : ∀ p ∈ P, 0 ≤ z p) :
    ∑ v ∈ smooth t, mass P z v ≤ 2 * ((t:ℝ)*t) * freq (P.filter (· ≤ t)) z := by
  let U := P.filter (· ≤ t)
  have sub : U ⊆ P := filter_subset _ _
  have restrict (v) (m : v ∈ smooth t) : mass P z v = mass U z v := by
    symm
    apply sum_subset sub
    intro p hp out
    have h := mem_filter.mp m
    have nd : ¬ p ∣ v := fun dv => out (mem_filter.mpr ⟨hp,h.2 p
      (Nat.mem_primeFactors.mpr ⟨pr p hp,dv,(mem_Ioc.mp h.1).1.ne'⟩)⟩)
    rw [Nat.factorization_eq_zero_of_not_dvd nd,Nat.cast_zero,mul_zero]
  have fact (n : ℕ) : ∏ v ∈ Ioc 0 n, v = n.factorial := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [show Ioc 0 (n+1) = insert (n+1) (Ioc 0 n) by ext; simp; omega,
        prod_insert (by simp),ih,Nat.factorial_succ]
  rw [sum_congr rfl restrict]
  have subI : smooth t ⊆ Ioc 0 (t*t) := filter_subset _ _
  apply le_trans (sum_le_sum_of_subset_of_nonneg (f := mass U z) subI (fun v _ _ => sum_nonneg fun p hp =>
    mul_nonneg (nn p (sub hp)) (by positivity)))
  rw [← mass_product _ U z (fun x => x) (fun _ h => (mem_Ioc.mp h).1),fact,freq,mul_sum]
  apply sum_le_sum
  intro p hp
  have q := pr p (sub hp)
  have l := (Nat.mul_le_mul_right (p-1) (Nat.factorization_factorial_le_div_pred q (t*t))).trans
    (Nat.div_mul_le_self _ _)
  have u : ((t*t).factorial.factorization p:ℝ)*p ≤ 2*((t:ℝ)*t) := by
    have a := Nat.mul_le_mul_left ((t*t).factorial.factorization p)
      (show p ≤ 2*(p-1) by have := q.two_le; omega)
    exact_mod_cast a.trans (by rw [← mul_assoc,mul_comm _ 2,mul_assoc];exact Nat.mul_le_mul_left 2 l)
  rw [← mul_div_assoc,le_div_iff₀ (by exact_mod_cast q.pos : 0 < (p:ℝ)),mul_assoc,mul_comm _ (z p)]
  exact mul_le_mul_of_nonneg_left u (nn p (sub hp))

end
end Erdos708.IntegralBound.Root
