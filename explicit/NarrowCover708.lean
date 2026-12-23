import WideTwo708
import BaseBlocks4
import Batteries.Tactic.OpenPrivate

/-!
# Two reserved inputs in the finite Hall reduction

Adapted from Denis Paliy's BaseHall.lean, revision 9726e36.
The reserved sites are fixed. Their assignment to the reserved inputs
can depend on the prime. All other matched inputs pay for their cofactor
and leave at most one prime power to the level cover.
-/

namespace Erdos708.IntegralBound

open Finset IntervalLevelCover PairCoverPipeline
open private drop_largest from BaseHall

theorem base_two_finish (A H W : Finset ℕ) (M s : ℕ) (ha : A ⊆ Ioc 0 M)
    (hs : H ⊆ A) (hc : H.card = 2) (wi : W ⊆ Ioc s (s+M)) (wc : W.card = 2)
    (hW : ∀ p : ℕ, ∃ f : ℕ → ℕ, Set.InjOn f (↑H : Set ℕ) ∧
      ∀ i ∈ H, f i ∈ W ∧ i.factorization p ≤ (f i).factorization p)
    (hf : ∃ f : ℕ → ℕ, Set.InjOn f (↑((A ∩ baseHard M) \ H) : Set ℕ) ∧
      ∀ a ∈ (A ∩ baseHard M) \ H, f a ∈ baseBank M s (baseLabel a) \ W) :
    ∃ C ⊆ Ioc s (s+M), C.card + 2 ≤ 2*A.card ∧ (∏ a ∈ A, a) ∣ ∏ c ∈ C, c := by
  let I := Ioc s (s+M)
  let U := H ∪ (A ∩ baseHard M)
  let R := U \ H
  have ua : U ⊆ A := union_subset hs inter_subset_left
  have hu : H ⊆ U := subset_union_left
  have re : R = (A ∩ baseHard M) \ H := by
    ext a
    simp only [R,U,mem_sdiff,mem_union]
    tauto
  rw [← re] at hf
  obtain ⟨f,finj,loc⟩ := hf
  have hard : R ⊆ baseHard M := by
    rw [re]
    exact sdiff_subset.trans inter_subset_right
  let B := W ∪ R.image f
  have hBI : B ⊆ I := union_subset wi (by
    intro b hb
    obtain ⟨a,h,rfl⟩ := mem_image.mp hb
    exact (mem_filter.mp (mem_sdiff.mp (loc a h)).1).1)
  have hBc : B.card ≤ W.card + R.card :=
    (card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)
  have defer (a : ℕ) : ∃ p, a ∈ R → ∀ q ∈ a.primeFactors, q ≠ p →
      q ^ a.factorization q ∣ baseLabel a := by
    by_cases hr : a ∈ R
    · obtain ⟨p,_,h⟩ := drop_largest a (mem_Ioc.mp (ha (ua (mem_sdiff.mp hr).1))).1
        (mem_filter.mp (hard hr)).2
      exact ⟨p, fun _ => h⟩
    · exact ⟨0, fun h => (hr h).elim⟩
  choose p₀ hdef using defer
  let T := atoms A
  let paid := T.filter (fun x => x.1 ∈ U ∧ (x.1 ∈ H ∨ x.2 ≠ p₀ x.1))
  let value (p a : ℕ) := a.factorization p
  let exponent (x : ℕ × ℕ) := x.1.factorization x.2
  have atom {a p : ℕ} : (a,p) ∈ T ↔ a ∈ A ∧ p ∈ a.primeFactors := by
    simp [T,atoms,mem_biUnion,mem_image]
  have missing : T \ paid ⊆ atoms (A \ U) ∪ R.image (fun a => (a,p₀ a)) := by
    rintro ⟨a,p⟩ hx
    obtain ⟨ht,hp⟩ := mem_sdiff.mp hx
    obtain ⟨ha',prime⟩ := atom.mp ht
    by_cases h : a ∈ U
    · have neg : ¬ (a ∈ H ∨ p ≠ p₀ a) := fun h' => hp (mem_filter.mpr ⟨ht,h,h'⟩)
      push Not at neg
      exact mem_union_right _ (mem_image.mpr ⟨a,mem_sdiff.mpr ⟨h,neg.1⟩,by simp [neg.2]⟩)
    · exact mem_union_left _ (mem_biUnion.mpr
        ⟨a,mem_sdiff.mpr ⟨ha',h⟩,mem_image_of_mem (fun p => (a,p)) prime⟩)
  have easy : (atoms (A \ U)).card ≤ (A \ U).card * 2 := by
    apply card_biUnion_le_card_mul
    intro a h
    apply card_image_le.trans
    obtain ⟨ha',hU⟩ := mem_sdiff.mp h
    by_contra! h
    exact hU (mem_union_right _ (mem_inter.mpr ⟨ha',mem_filter.mpr ⟨ha ha',h⟩⟩))
  have unplaced : (T \ paid).card ≤ (A \ U).card * 2 + R.card :=
    (card_le_card missing).trans ((card_union_le _ _).trans (Nat.add_le_add easy card_image_le))
  have credit (p : ℕ) (_ : p ∈ T.image Prod.snd) (j : ℕ) :
      chargeCount paid Prod.snd exponent p j ≤ level B (value p) j := by
    obtain ⟨g,ginj,gval⟩ := hW p
    let place (a : ℕ) := if a ∈ H then g a else f a
    have inj : Set.InjOn place (↑U : Set ℕ) := by
      intro a ha b hb eq
      by_cases ea : a ∈ H <;> by_cases eb : b ∈ H
      · rw [show place a = g a from if_pos ea,show place b = g b from if_pos eb] at eq
        exact ginj ea eb eq
      · rw [show place a = g a from if_pos ea,show place b = f b from if_neg eb] at eq
        exact ((mem_sdiff.mp (loc b (mem_sdiff.mpr ⟨hb,eb⟩))).2 (eq ▸ (gval a ea).1)).elim
      · rw [show place a = f a from if_neg ea,show place b = g b from if_pos eb] at eq
        exact ((mem_sdiff.mp (loc a (mem_sdiff.mpr ⟨ha,ea⟩))).2 (eq.symm ▸ (gval b eb).1)).elim
      · rw [show place a = f a from if_neg ea,show place b = f b from if_neg eb] at eq
        exact finj (mem_sdiff.mpr ⟨ha,ea⟩) (mem_sdiff.mpr ⟨hb,eb⟩) eq
    unfold chargeCount level
    apply card_le_card_of_injOn (fun x => place x.1)
    · rintro ⟨a,q⟩ hx
      obtain ⟨hpaid,eq,hj⟩ := mem_filter.mp hx
      obtain ⟨ht,hu',hcov⟩ := mem_filter.mp hpaid
      change q = p at eq
      subst q
      change place a ∈ _
      by_cases eh : a ∈ H
      · rw [show place a = g a from if_pos eh]
        exact mem_filter.mpr ⟨mem_union_left _ (gval a eh).1,le_trans hj (gval a eh).2⟩
      · rw [show place a = f a from if_neg eh]
        have hr : a ∈ R := mem_sdiff.mpr ⟨hu',eh⟩
        have prime := (atom.mp ht).2
        have fb : f a ∈ B := mem_union_right _ (mem_image_of_mem _ hr)
        have nz : f a ≠ 0 := (Nat.zero_le s |>.trans_lt (mem_Ioc.mp (hBI fb)).1).ne'
        have dv := (mem_filter.mp (mem_sdiff.mp (loc a hr)).1).2
        have hpow := (hdef a hr p prime (hcov.resolve_left eh)).trans dv
        have leq := ((Nat.prime_of_mem_primeFactors prime).pow_dvd_iff_le_factorization nz).mp hpow
        exact mem_filter.mpr ⟨fb, le_trans hj leq⟩
    · intro x hx y hy eq
      obtain ⟨xh,xp,_⟩ := mem_filter.mp hx
      obtain ⟨yh,yp,_⟩ := mem_filter.mp hy
      exact Prod.ext (inj (mem_filter.mp xh).2.1 (mem_filter.mp yh).2.1 eq) (xp.trans yp.symm)
  have capacity (p : ℕ) (hp : p ∈ T.image Prod.snd) (j : ℕ) :
      chargeCount T Prod.snd exponent p j ≤ level I (value p) j := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
    exact atomCapacity ha s x.2 j (Nat.prime_of_mem_primeFactors (atom.mp hx).2)
  obtain ⟨C,cI,_,cost,levels⟩ := coverFromCredits (T.image Prod.snd) I B hBI T paid
    (filter_subset _ _) value Prod.snd exponent capacity credit
  have split := card_sdiff_add_card_eq_card ua
  have anchors : R.card + H.card = U.card := card_sdiff_add_card_eq_card hu
  refine ⟨C,cI,by omega,?_⟩
  apply productOfLevelCover A C
    (fun a h => (mem_Ioc.mp (ha h)).1.ne')
    (fun b h => (Nat.zero_le s |>.trans_lt (mem_Ioc.mp (cI h)).1).ne')
  intro p _ j hj
  by_cases hp : p ∈ T.image Prod.snd
  · rw [← charge_eq_level A p j hj]
    exact levels p hp j
  · have zero : level A (value p) j = 0 := by
      apply card_eq_zero.mpr
      apply filter_false_of_mem
      intro a ha' hlevel
      apply hp
      refine mem_image.mpr ⟨(a,p),atom.mpr ⟨ha',?_⟩,rfl⟩
      rw [← Nat.support_factorization,Finsupp.mem_support_iff]
      exact (hj.trans_le hlevel).ne'
    rw [zero]
    exact Nat.zero_le _

end Erdos708.IntegralBound
