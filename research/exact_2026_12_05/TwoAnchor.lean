import IntervalLevelCover

/-! Two arbitrary rows may be reserved before repairing all other prime-power
levels. The two reserved rows need two sites even if their ranks are unbounded. -/
namespace Erdos708.TwoAnchor
open Finset PairCoverPipeline IntervalLevelCover

private theorem multiplesLower (s M d k : ℕ) (hd : 0 < d) (h : k*d ≤ M) :
    k ≤ ((Ioc s (s+M)).filter fun x => d ∣ x).card := by
  rw [countMultiples s M d hd]
  have h₁ := (Nat.le_div_iff_mul_le hd).mpr h
  have h₂ : s/d + M/d ≤ (s+M)/d := Nat.div_add_div_le_add_div
  omega

private theorem oneSite (s M d : ℕ) (h : 0 < d) (hM : d ≤ M) :
    ∃ x ∈ Ioc s (s+M), d ∣ x := by
  have hc := multiplesLower s M d 1 h (by simpa using hM)
  obtain ⟨x,hx⟩ := card_pos.mp hc
  exact ⟨x,(mem_filter.mp hx).1,(mem_filter.mp hx).2⟩

private theorem pairPayment {a b x y : ℕ} (hab : a ≠ b) (hxy : x ≠ y)
    (P : ℕ → Prop) [DecidablePred P]
    (any : P a ∨ P b → P x ∨ P y) (both : P a ∧ P b → P x ∧ P y) :
    (({a,b} : Finset ℕ).filter P).card ≤ (({x,y} : Finset ℕ).filter P).card := by
  by_cases ha : P a <;> by_cases hb : P b <;> by_cases hx : P x <;> by_cases hy : P y <;>
    simp_all [filter_insert, filter_singleton]

theorem twoAnchors (a b s M : ℕ) (ha : 0 < a) (hb : 0 < b)
    (hab : a ≠ b) (haM : a ≤ M) (hbM : b ≤ M) :
    ∃ C ⊆ Ioc s (s+M), C.card = 2 ∧ ∀ d : ℕ,
    (({a,b} : Finset ℕ).filter fun z => d ∣ z).card ≤ (C.filter fun z => d ∣ z).card := by
  obtain ⟨x,hx,hax⟩ := oneSite s M a ha haM
  obtain ⟨y,hy,hby⟩ := oneSite s M b hb hbM
  by_cases hxy : x = y
  · subst y
    let g := a.gcd b
    have hg : 0 < g := Nat.gcd_pos_of_pos_left _ ha
    have hgM : 2*g ≤ M := by
      by_contra! h
      have sm {v : ℕ} (hv : 0 < v) (hdv : g ∣ v) (hvM : v ≤ M) : v = g := by
        obtain ⟨m,rfl⟩ := hdv
        have hm : 0 < m := Nat.pos_of_mul_pos_left hv
        by_cases he : m = 1
        · simp [he]
        · have hh := Nat.mul_le_mul_left g (show 2 ≤ m by omega)
          omega
      exact hab ((sm ha (Nat.gcd_dvd_left _ _) haM).trans
        (sm hb (Nat.gcd_dvd_right _ _) hbM).symm)
    obtain ⟨z,hz,hzx⟩ := exists_mem_ne (multiplesLower s M g 2 hg hgM) x
    obtain ⟨hzI,hgz⟩ := mem_filter.mp hz
    refine ⟨{x,z}, insert_subset hx (singleton_subset_iff.mpr hzI), by simp [Ne.symm hzx], ?_⟩
    intro d
    apply pairPayment hab (Ne.symm hzx)
    · rintro (h | h)
      · exact Or.inl (h.trans hax)
      · exact Or.inl (h.trans hby)
    · rintro ⟨ha',hb'⟩
      exact ⟨ha'.trans hax,(Nat.dvd_gcd ha' hb').trans hgz⟩
  · refine ⟨{x,y}, insert_subset hx (singleton_subset_iff.mpr hy), by simp [hxy], ?_⟩
    intro d
    apply pairPayment hab hxy
    · rintro (h | h)
      · exact Or.inl (h.trans hax)
      · exact Or.inr (h.trans hby)
    · rintro ⟨ha',hb'⟩
      exact ⟨ha'.trans hax,hb'.trans hby⟩

private theorem atomMem {A : Finset ℕ} {a p : ℕ} :
    (a,p) ∈ atoms A ↔ a ∈ A ∧ p ∈ a.primeFactors := by
  simp [atoms, mem_biUnion, mem_image]

private theorem countsDivisibility (S : Finset ℕ) (pos : ∀ x ∈ S, x ≠ 0)
    (p j : ℕ) (hp : p.Prime) :
    level S (fun x => x.factorization p) j = (S.filter fun x => p^j ∣ x).card := by
  unfold level
  congr 1
  ext x
  simp only [mem_filter]
  exact and_congr_right fun hx => (hp.pow_dvd_iff_le_factorization (pos x hx)).symm

/-- Arbitrary two chosen rows cost two positions; every other row costs at most
its number of distinct prime factors. Both the levelwise and product conclusions
are valid for all positive target intervals. -/
theorem coverTwoAnchors (A : Finset ℕ) (a b s M : ℕ)
    (hA : A ⊆ Ioc 0 M) (ha : a ∈ A) (hb : b ∈ A) (hab : a ≠ b) :
    ∃ C ⊆ Ioc s (s+M), C.card ≤ 2 + ∑ z ∈ A \ {a,b}, z.primeFactors.card ∧
      (∀ p : ℕ, p.Prime → ∀ j : ℕ, 0 < j →
        level A (fun z => z.factorization p) j ≤ level C (fun z => z.factorization p) j) ∧
      (∏ z ∈ A, z) ∣ (∏ z ∈ C, z) := by
  classical
  let S : Finset ℕ := {a,b}
  have sub : S ⊆ A := insert_subset ha (singleton_subset_iff.mpr hb)
  have posA (x) (hx : x ∈ A) : x ≠ 0 := (mem_Ioc.mp (hA hx)).1.ne'
  obtain ⟨B,hBI,hBc,hard⟩ := twoAnchors a b s M (mem_Ioc.mp (hA ha)).1
    (mem_Ioc.mp (hA hb)).1 hab (mem_Ioc.mp (hA ha)).2 (mem_Ioc.mp (hA hb)).2
  let bases := (atoms A).image Prod.snd
  let v (p x : ℕ) := x.factorization p
  have getPrime {p} (hp : p ∈ bases) : p.Prime := by
    obtain ⟨⟨z,q⟩,hq,rfl⟩ := mem_image.mp hp
    exact Nat.prime_of_mem_primeFactors (atomMem.mp hq).2
  have hAtoms : atoms S ⊆ atoms A := by
    rintro ⟨z,p⟩ h
    exact atomMem.mpr ⟨sub (atomMem.mp h).1,(atomMem.mp h).2⟩
  have cap (p) (hp : p ∈ bases) (j : ℕ) := atomCapacity hA s p j (getPrime hp)
  have credit (p) (hp : p ∈ bases) (j : ℕ) :
      chargeCount (atoms S) Prod.snd (fun t => t.1.factorization t.2) p j ≤ level B (v p) j := by
    by_cases hj : j = 0
    · subst j
      have small : chargeCount (atoms S) Prod.snd (fun t => t.1.factorization t.2) p 0 ≤ S.card := by
        unfold chargeCount
        apply card_le_card_of_injOn Prod.fst
        · intro x hx
          exact (atomMem.mp (mem_filter.mp hx).1).1
        · intro x hx y hy h
          exact Prod.ext h ((mem_filter.mp hx).2.1.trans (mem_filter.mp hy).2.1.symm)
      simpa [level, S, hab, hBc] using small
    · have hj' := Nat.pos_of_ne_zero hj
      have hp' := getPrime hp
      rw [charge_eq_level S p j hj']
      change level S _ _ ≤ level B (fun z => z.factorization p) j
      rw [countsDivisibility S (fun z h => posA z (sub h)) p j hp',
        countsDivisibility B (fun z h => (Nat.zero_le s |>.trans_lt (mem_Ioc.mp (hBI h)).1).ne') p j hp']
      exact hard (p^j)
  obtain ⟨C,hCI,_,hcost,hcover⟩ := coverFromCredits bases (Ioc s (s+M)) B hBI (atoms A)
    (atoms S) hAtoms v Prod.snd (fun t => t.1.factorization t.2) cap credit
  have eqAtoms : atoms A \ atoms S = atoms (A \ S) := by
    ext t
    rcases t with ⟨z,p⟩
    simp only [mem_sdiff,atomMem]
    tauto
  rw [hBc,eqAtoms,card_atoms] at hcost
  have levels (p) (pp : p.Prime) (j) (hj : 0 < j) :
      level A (fun z => z.factorization p) j ≤ level C (fun z => z.factorization p) j := by
    by_cases hp : p ∈ bases
    · simpa [charge_eq_level A p j hj,v] using hcover p hp j
    · have zero : level A (fun z => z.factorization p) j = 0 := by
        unfold level
        apply card_eq_zero.mpr
        apply filter_false_of_mem
        intro z hz hlev
        apply hp
        apply mem_image.mpr
        refine ⟨(z,p),atomMem.mpr ⟨hz,?_⟩,rfl⟩
        rw [←Nat.support_factorization,Finsupp.mem_support_iff]
        exact (hj.trans_le hlev).ne'
      simp [zero]
  refine ⟨C,hCI,hcost,levels,productOfLevelCover _ _ posA ?_ levels⟩
  intro z hz
  exact (Nat.zero_le s |>.trans_lt (mem_Ioc.mp (hCI hz)).1).ne'

/-- If the other rows have average rank at most two, the upper bound is
already two below the conjectural coefficient-two budget. -/
theorem strictOfTrimmedAverage (A : Finset ℕ) (a b s M : ℕ)
    (hA : A ⊆ Ioc 0 M) (ha : a ∈ A) (hb : b ∈ A) (hab : a ≠ b)
    (havg : ∑ z ∈ A \ {a,b}, z.primeFactors.card ≤ 2 * (A \ {a,b}).card) :
    ∃ C ⊆ Ioc s (s+M), C.card + 2 ≤ 2*A.card ∧
      (∏ z ∈ A, z) ∣ (∏ z ∈ C, z) := by
  have hsub : ({a,b} : Finset ℕ) ⊆ A := insert_subset ha (singleton_subset_iff.mpr hb)
  have hc := card_sdiff_add_card_eq_card hsub
  simp [hab] at hc
  obtain ⟨C,hCI,hcost,_,hprod⟩ := coverTwoAnchors A a b s M hA ha hb hab
  exact ⟨C,hCI,by omega,hprod⟩

#print axioms coverTwoAnchors
#print axioms strictOfTrimmedAverage
end Erdos708.TwoAnchor
