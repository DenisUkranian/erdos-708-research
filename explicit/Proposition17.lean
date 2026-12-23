import Charges17
import Squarefree17

/-!
# Counting all rows

This file constructs the exceptional fibers and the replacement map
for Proposition 1. All sums are over actual subsets of the interval.
-/

namespace Erdos708.Records17
open Finset Erdos708.IntegralBound
open scoped Classical
noncomputable section

def pureIndex (P : Finset ℕ) (a : ℕ) : Prop := ∃ p ∈ P, ∃ j : ℕ, a = p^j

def mixedIndex (P : Finset ℕ) (q a : ℕ) : Prop :=
  ∃ p ∈ P, ∃ j : ℕ, p ≠ q ∧ 2 ≤ j ∧ a = p^j*q

def fiber (P : Finset ℕ) (M q : ℕ) : Finset ℕ :=
  (Ioc 0 M).filter (mixedIndex P q)

def fullJ (P : Finset ℕ) (M : ℕ) (z : ℕ → ℝ) :=
  mixedRemainder P M z (fiber P M)

def residual (P : Finset ℕ) (M : ℕ) : Finset ℕ :=
  (Ioc 0 M).filter fun a => ¬pureIndex P a ∧ ¬∃ q ∈ P, mixedIndex P q a

private theorem pow_factor {p t : ℕ} (pp : p.Prime) (pt : t.Prime) {j : ℕ}
    (h : t ∣ p^j) : t = p :=
  (Nat.prime_dvd_prime_iff_eq pt pp).mp (pt.dvd_of_dvd_pow h)

theorem three_primes_residual {a p q r M : ℕ} {P : Finset ℕ} (pr : ∀ t ∈ P, Nat.Prime t)
    (ha : a ∈ Ioc 0 M) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (ne₁ : p ≠ q) (ne₂ : p ≠ r) (ne₃ : q ≠ r)
    (dp : p ∣ a) (dq : q ∣ a) (dr : r ∣ a) : a ∈ residual P M := by
  refine mem_filter.mpr ⟨ha,?_,?_⟩
  · rintro ⟨t,ht,j,rfl⟩
    exact ne₁ ((pow_factor (pr t ht) hp dp).trans (pow_factor (pr t ht) hq dq).symm)
  · rintro ⟨t,ht,u,hu,j,_,_,rfl⟩
    have h (x : ℕ) (hx : x.Prime) (div : x ∣ u^j*t) : x = u ∨ x = t :=
      (hx.dvd_mul.mp div).imp (pow_factor (pr u hu) hx)
        (Nat.prime_dvd_prime_iff_eq hx (pr t ht)).mp
    have := h p hp dp
    have := h q hq dq
    have := h r hr dr
    omega

theorem pure_high {P : Finset ℕ} {z : ℕ → ℝ} {a M : ℕ}
    (pr : ∀ t ∈ P, Nat.Prime t)
    (hm : a ≤ M) (hi : 15/8 ≤ Root.mass P z a) (h : pureIndex P a) :
    a ∈ pureRows M P z := by
  obtain ⟨p,hp,j,rfl⟩ := h
  have pp := pr p hp
  have eq : Root.mass P z (p^j) = z p * (j:ℝ) := by
    unfold Root.mass
    rw [sum_eq_single_of_mem p hp]
    · simp [pp.factorization_pow]
    · intro r _ hne
      simp [pp.factorization_pow,hne]
  rw [eq] at hi
  have pos : 1 ≤ j := by
    by_contra! h
    rw [show j=0 by omega,Nat.cast_zero,mul_zero] at hi
    norm_num at hi
  have le := (Nat.lt_two_pow_self (n := j)).le.trans
    ((Nat.pow_le_pow_left pp.two_le j).trans hm)
  exact mem_biUnion.mpr ⟨p,hp,mem_image.mpr ⟨j,
    mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨pos,le⟩,hm⟩,hi⟩,rfl⟩⟩

/-- Replace every designated large mixed row at once. -/
theorem replace_all {δ M : ℕ} {B P : Finset ℕ} {z : ℕ → ℝ}
    (hδ : 0 < δ) (small : SmallPrices δ P z)
    (pr : ∀ p ∈ P, Nat.Prime p) (hz : ∀ p ∈ P, 0 ≤ z p ∧ z p ≤ 1)
    (hB : ∀ a ∈ B, ∃ p q j : ℕ, p ∈ P ∧ q.Prime ∧ 37 < q ∧
      2 ≤ j ∧ a = p^j*q ∧ a ≤ M ∧ 5/4 < z p * (j:ℝ)) :
    ∃ f : ℕ → ℕ, Set.InjOn f B ∧ (∀ a ∈ B, f a ∈ residual P M) ∧
      ∀ a ∈ B, Root.loss P z (f a) < 1/20 →
        ∃ d e : ℕ, d ≠ e ∧ IsRecord δ M P z (f a,d) ∧ IsRecord δ M P z (f a,e) := by
  choose! p q j h using hB
  choose! v ok vinj using (fun p hp => Finite17.replacement_injection (pr p hp))
  let f (a : ℕ) := p a ^ j a * v (p a) (q a)
  have bound (a : ℕ) (ha : a ∈ B) : f a ≤ M := by
    obtain ⟨hp,pq,gt,_,eq,le,_⟩ := h a ha
    exact (Nat.mul_le_mul_left (p a ^ j a) (ok _ hp _ pq gt).2.1).trans
      (le_trans eq.ge le)
  refine ⟨f,?_,?_,?_⟩
  · intro a ha b hb he
    obtain ⟨hp,hq,gt,ge,ea,_,_⟩ := h a ha
    obtain ⟨hp',hq',gt',_,eb,_,_⟩ := h b hb
    obtain ⟨hv,_,np,_⟩ := ok _ hp _ hq gt
    obtain ⟨hw,_,nr,sf,_⟩ := ok _ hp' _ hq' gt'
    obtain ⟨ep,ej,ev⟩ := replacement_unique (pr _ hp) (pr _ hp') ge hv hw np nr sf he
    rw [ep] at ev
    have eq : q a = q b := vinj _ hp' ⟨hq,gt⟩ ⟨hq',gt'⟩ ev
    exact ea.trans ((by rw [ep,ej,eq] : p a ^ j a * q a = p b ^ j b * q b).trans eb.symm)
  · intro a ha
    obtain ⟨hp,hq,gt,ge,_⟩ := h a ha
    obtain ⟨hv,_,np,_,r,t,hr,ht,ne,dr,dt⟩ := ok _ hp _ hq gt
    have dp := (dvd_pow_self (p a) (by omega : j a ≠ 0)).trans
      (dvd_mul_right _ (v (p a) (q a)))
    exact three_primes_residual pr
      (mem_Ioc.mpr ⟨Nat.mul_pos (pow_pos (pr _ hp).pos _) hv,bound a ha⟩) (pr _ hp) hr ht
      (fun e => np (e.symm ▸ dr)) (fun e => np (e.symm ▸ dt)) ne dp
      (dr.trans (dvd_mul_left _ _)) (dt.trans (dvd_mul_left _ _))
  · intro a ha hl
    obtain ⟨hp,hq,gt,ge,_,_,sat⟩ := h a ha
    obtain ⟨hv,_,np,_,r,t,hr,ht,ne,dr,dt⟩ := ok _ hp _ hq gt
    exact replacement_records hδ small hz hv (bound a ha) hp (pr _ hp) np ge
      hr ht ne dr dt sat hl


/-- Proposition 1 with the concrete pure and mixed sums. The mixed
terms are counted once per distinct integer in the appropriate fiber.
Only the final analytic bounds for J and the partner count are inputs. -/
theorem proposition_one {δ M : ℕ} {A P : Finset ℕ} {z : ℕ → ℝ}
    (b : ℕ → ℕ) (hδ : 0 < δ) (hM : 2304 ≤ M)
    (pr : ∀ p ∈ P, Nat.Prime p) (hz : ∀ p ∈ P, 0 ≤ z p ∧ z p ≤ 1)
    (aM : A ⊆ Ioc 0 M) (mono : ∀ a ∈ A, Root.mass P z (b a) ≤ Root.mass P z a)
    {J e q : ℝ} (hJ : fullJ P M z ≤ J) (he : J ≤ e)
    (budget : e ≤ 28/25 * δ + 1/2) (hq : ((partners M P z).card : ℝ) ≤ q) :
    ∃ U : Finset (ℕ × ℕ), (∀ u ∈ U, IsRecord δ M P z u) ∧
      (A.card : ℝ) ≤ (U.card : ℝ) + 18 + 80*shortfall A P z b +
      40*(∑ a ∈ residual P M, Root.loss P z a) + (4 + 8/5*(q + 4/5*e))*J := by
  let F (r : ℕ) := (fiber P M r).filter fun a =>
    15/8 ≤ Root.mass P z a ∧ ¬ ∃ d, IsRecord δ M P z (a,d)
  let B := A.filter fun a => ∃ r ∈ P, 37 < r ∧ a ∈ F r
  have hs := small_prices_of_remainder hM
    (((mixed_dominates P M z (fiber P M)).trans hJ).trans (he.trans budget))
  have data (r : ℕ) (hr : r ∈ P) (a : ℕ) (ha : a ∈ F r) :
      (∃ p j : ℕ, p ∈ P ∧ 2 ≤ j ∧ a = p^j*r ∧ a ≤ M ∧ 5/4 < z p * (j:ℝ)) ∧
        1/4 ≤ Root.loss P z a ∧ (1-z r)-1/8 ≤ Root.loss P z a := by
    obtain ⟨hin,high,no⟩ := mem_filter.mp ha
    obtain ⟨fit,p,hp,j,ne,ge,eq⟩ := mem_filter.mp hin
    subst a
    have hm := (mem_Ioc.mp fit).2
    obtain ⟨t,loss₁,loss₂⟩ := mix_loss hδ hs hp (pr _ hp) (pr _ hr)
      ne ge (hz _ hp).1 (hz _ hr) hm high (fun recd => no ⟨_,recd⟩)
    rw [if_pos hr] at loss₂
    exact ⟨⟨p,j,hp,ge,rfl,hm,t⟩,loss₁,loss₂⟩
  have hB (a : ℕ) (ha : a ∈ B) :
      ∃ p r j : ℕ, p ∈ P ∧ r.Prime ∧ 37 < r ∧
        2 ≤ j ∧ a = p^j*r ∧ a ≤ M ∧ 5/4 < z p * (j:ℝ) := by
    obtain ⟨_,r,hr,hgt,hf⟩ := mem_filter.mp ha
    obtain ⟨p,j,hp,rest⟩ := (data r hr a hf).1
    exact ⟨p,r,j,hp,pr _ hr,hgt,rest⟩
  obtain ⟨f,inj,inT,recs⟩ := replace_all hδ hs pr hz hB
  have jm : mixedRemainder P M z F ≤ fullJ P M z := by
    apply sum_le_sum
    intro p _
    apply max_le_max _ le_rfl
    apply sub_le_sub _ le_rfl
    apply add_le_add le_rfl
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun a _ _ => Root.loss_nonneg P z a)
  refine aggregate F b f hδ hM pr hz aM mono (fun r hr _ a ha => (data r hr a ha).2)
    ?_ inj inT recs (jm.trans hJ) he budget hq
  intro a ha high no
  by_cases hp : pureIndex P a
  · left
    exact pure_high pr (mem_Ioc.mp (aM ha)).2 high hp
  right
  by_cases hm : ∃ r ∈ P, mixedIndex P r a
  · obtain ⟨r,hr,hra⟩ := hm
    have hf : a ∈ F r := mem_filter.mpr ⟨mem_filter.mpr ⟨aM ha,hra⟩,high,no⟩
    rcases le_or_gt r 37 with h|h
    · exact Or.inl (mem_biUnion.mpr ⟨r,mem_filter.mpr ⟨hr,h⟩,hf⟩)
    · exact Or.inr (Or.inl (mem_filter.mpr ⟨ha,r,hr,h,hf⟩))
  · exact Or.inr (Or.inr (Or.inl (mem_filter.mpr ⟨aM ha,hp,hm⟩)))

end
end Erdos708.Records17
