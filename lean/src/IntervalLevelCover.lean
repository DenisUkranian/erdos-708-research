import Mathlib.Data.Nat.Factorization.Basic
import PairCoverPipeline

namespace Erdos708.IntervalLevelCover

open Finset PairCoverPipeline

/-- Floor formula for the number of multiples in an interval of consecutive integers. -/
theorem countMultiples (s M d : ℕ) (hd : 0 < d) :
    ((Ioc s (s+M)).filter fun a => d ∣ a).card = (s+M)/d - s/d := by
  let J := Ioc (s/d) ((s+M)/d)
  have hf : J.image (fun a => a*d) = (Ioc s (s+M)).filter (fun a => d ∣ a) := by
    ext v
    constructor
    · intro hv
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hv
      have hh := mem_Ioc.mp ha
      refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨?_, ?_⟩, dvd_mul_left d a⟩
      · exact (Nat.div_lt_iff_lt_mul hd).mp hh.1
      · exact (Nat.le_div_iff_mul_le hd).mp hh.2
    · intro hv
      obtain ⟨hv, ⟨a, rfl⟩⟩ := mem_filter.mp hv
      rw [Nat.mul_comm d a] at hv ⊢
      have hh := mem_Ioc.mp hv
      exact mem_image.mpr ⟨a, mem_Ioc.mpr ⟨(Nat.div_lt_iff_lt_mul hd).mpr hh.1,
        (Nat.le_div_iff_mul_le hd).mpr hh.2⟩, rfl⟩
  rw [← hf, card_image_of_injective _ (fun _ _ he => Nat.eq_of_mul_eq_mul_right hd he)]
  exact Nat.card_Ioc _ _

/-- Each prime-power level has enough total capacity in every interval of length `M`. -/
theorem intervalCapacity (s M p : ℕ) (pp : p.Prime) (j : ℕ) :
    level (Ioc 0 M) (fun a => a.factorization p) j ≤
      level (Ioc s (s+M)) (fun a => a.factorization p) j := by
  have eq (k n : ℕ) : level (Ioc k (k+n)) (fun a => a.factorization p) j =
      ((Ioc k (k+n)).filter (fun a => p^j ∣ a)).card := by
    unfold level
    congr 1
    ext x
    simp only [mem_filter]
    constructor
    · rintro ⟨hx, hv⟩
      have nz : x ≠ 0 := Nat.ne_of_gt (Nat.zero_le k |>.trans_lt (mem_Ioc.mp hx).1)
      exact ⟨hx, (pp.pow_dvd_iff_le_factorization nz).mpr hv⟩
    · rintro ⟨hx, hv⟩
      have nz : x ≠ 0 := Nat.ne_of_gt (Nat.zero_le k |>.trans_lt (mem_Ioc.mp hx).1)
      exact ⟨hx, (pp.pow_dvd_iff_le_factorization nz).mp hv⟩
  have hp : 0 < p^j := pow_pos pp.pos _
  rw [show (Ioc 0 M : Finset ℕ) = Ioc 0 (0+M) by simp, eq, eq,
    countMultiples _ _ _ hp, countMultiples _ _ _ hp]
  have h : s/(p^j) + M/(p^j) ≤ (s+M)/(p^j) := Nat.div_add_div_le_add_div
  simp only [zero_add, Nat.zero_div, Nat.sub_zero]
  omega

/-- An atom is indexed by a source integer and a prime in its support. -/
def atoms (A : Finset ℕ) : Finset (ℕ × ℕ) :=
  A.biUnion fun a => a.primeFactors.image fun p => (a,p)

private theorem mem_atoms {A : Finset ℕ} {a p : ℕ} :
    (a,p) ∈ atoms A ↔ a ∈ A ∧ p ∈ a.primeFactors := by
  simp [atoms, mem_biUnion, mem_image]

/-- At a positive layer, the atom count is exactly the source level count. -/
theorem charge_eq_level (A : Finset ℕ) (p j : ℕ) (hj : 0 < j) :
    chargeCount (atoms A) Prod.snd (fun a => a.1.factorization a.2) p j =
      level A (fun a => a.factorization p) j := by
  let S := A.filter fun a => j ≤ a.factorization p
  have hEq : (atoms A).filter
      (fun a => a.2 = p ∧ j ≤ a.1.factorization a.2) = S.image (fun a => (a,p)) := by
    ext x
    rcases x with ⟨a,q⟩
    simp only [mem_filter, mem_atoms, mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨ha, _⟩, rfl, hv⟩
      exact ⟨a, mem_filter.mpr ⟨ha,hv⟩, rfl, rfl⟩
    · rintro ⟨_, hz, rfl, rfl⟩
      obtain ⟨ha,hv⟩ := mem_filter.mp hz
      refine ⟨⟨ha, ?_⟩, rfl, hv⟩
      rw [← Nat.support_factorization, Finsupp.mem_support_iff]
      exact (hj.trans_le hv).ne'
  unfold chargeCount level
  rw [hEq, card_image_of_injective]
  exact fun _ _ h => congrArg Prod.fst h

private theorem charge_zero_le (A : Finset ℕ) (p : ℕ) :
    chargeCount (atoms A) Prod.snd (fun a => a.1.factorization a.2) p 0 ≤ A.card := by
  unfold chargeCount
  apply card_le_card_of_injOn Prod.fst
  · intro x hx
    exact (mem_atoms.mp (mem_filter.mp hx).1).1
  · intro x hx y hy he
    exact Prod.ext he ((mem_filter.mp hx).2.1.trans (mem_filter.mp hy).2.1.symm)

/-- Atom layer capacity is automatic from the source and interval bounds. -/
theorem atomCapacity {A : Finset ℕ} {M : ℕ} (hAM : A ⊆ Ioc 0 M)
    (s p j : ℕ) (pp : p.Prime) :
    chargeCount (atoms A) Prod.snd (fun a => a.1.factorization a.2) p j ≤
      level (Ioc s (s+M)) (fun a => a.factorization p) j := by
  by_cases hj : j = 0
  · subst j
    have hsize : A.card ≤ M := (card_le_card hAM).trans_eq (by simp [Nat.card_Ioc])
    have ht : level (Ioc s (s+M)) (fun a => a.factorization p) 0 = M := by
      simp [level, Nat.card_Ioc]
    exact (charge_zero_le A p).trans (hsize.trans_eq ht.symm)
  · rw [charge_eq_level A p j (Nat.pos_of_ne_zero hj)]
    apply le_trans _ (intervalCapacity s M p pp j)
    exact card_le_card (filter_subset_filter _ hAM)

/-- Counting the exponent layers counts each source valuation once. -/
theorem sum_levels (S : Finset ℕ) (p L : ℕ)
    (hL : ∀ a ∈ S, a.factorization p ≤ L) :
    ∑ j ∈ range L, level S (fun a => a.factorization p) (j+1) =
      ∑ a ∈ S, a.factorization p := by
  have hdouble : (∑ j ∈ range L, level S (fun a => a.factorization p) (j+1)) =
      ∑ j ∈ range L, ∑ a ∈ S, (if j+1 ≤ a.factorization p then 1 else 0 : ℕ) := by
    apply sum_congr rfl
    intro j _
    exact (sum_boole (R := ℕ) (fun a => j+1 ≤ a.factorization p) S).symm
  rw [hdouble, sum_comm]
  apply sum_congr rfl
  intro a ha
  rw [sum_boole (R := ℕ)]
  have h : ((range L).filter fun j => j+1 ≤ a.factorization p) =
      range (a.factorization p) := by
    ext j
    simp only [mem_filter, mem_range]
    have htop := hL a ha
    omega
  simp only [h, card_range, Nat.cast_id]

/-- A layer cover supplies the complete product divisibility. -/
theorem productOfLevelCover (A C : Finset ℕ)
    (hA : ∀ a ∈ A, a ≠ 0) (hC : ∀ c ∈ C, c ≠ 0)
    (hcover : ∀ p : ℕ, p.Prime → ∀ j : ℕ, 0 < j →
      level A (fun a => a.factorization p) j ≤ level C (fun a => a.factorization p) j) :
    (∏ a ∈ A, a) ∣ (∏ c ∈ C, c) := by
  apply (Nat.factorization_le_iff_dvd (prod_ne_zero_iff.mpr hA) (prod_ne_zero_iff.mpr hC)).mp
  intro p
  rw [Nat.factorization_prod_apply hA, Nat.factorization_prod_apply hC]
  by_cases hp : p.Prime
  · let L := max (A.sup (fun a => a.factorization p)) (C.sup (fun c => c.factorization p))
    have ha (a) (ha : a ∈ A) : a.factorization p ≤ L :=
      (le_sup (f := fun i => i.factorization p) ha).trans (le_max_left _ _)
    have hc (c) (hc : c ∈ C) : c.factorization p ≤ L :=
      (le_sup (f := fun i => i.factorization p) hc).trans (le_max_right _ _)
    rw [← sum_levels A p L ha, ← sum_levels C p L hc]
    exact sum_le_sum fun j _ => hcover p hp (j+1) (by omega)
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

/-- The total atom budget is the sum of the numbers of distinct prime factors. -/
theorem card_atoms (A : Finset ℕ) :
    (atoms A).card = ∑ a ∈ A, a.primeFactors.card := by
  unfold atoms
  have hdisj : (A : Set ℕ).PairwiseDisjoint
      (fun a => a.primeFactors.image fun p => (a,p)) := by
    intro a _ b _ hne
    apply disjoint_left.mpr
    intro x ha hb
    obtain ⟨p, _, rfl⟩ := mem_image.mp ha
    obtain ⟨q, _, he⟩ := mem_image.mp hb
    exact hne (congrArg Prod.fst he).symm
  rw [card_biUnion hdisj]
  apply sum_congr rfl
  intro a _
  exact card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h)

private theorem bases_prime {A : Finset ℕ} {p : ℕ} (h : p ∈ (atoms A).image Prod.snd) :
    p.Prime := by
  obtain ⟨⟨a,q⟩, hq, rfl⟩ := mem_image.mp h
  exact Nat.prime_of_mem_primeFactors (mem_atoms.mp hq).2

private theorem allSourceLevels (A C : Finset ℕ)
    (covered : ∀ p ∈ (atoms A).image Prod.snd, ∀ j,
      chargeCount (atoms A) Prod.snd (fun x => x.1.factorization x.2) p j ≤
        level C (fun x => x.factorization p) j) :
    ∀ p : ℕ, p.Prime → ∀ j : ℕ, 0 < j →
      level A (fun x => x.factorization p) j ≤ level C (fun x => x.factorization p) j := by
  intro p _ j hj
  by_cases hp : p ∈ (atoms A).image Prod.snd
  · rw [← charge_eq_level A p j hj]
    exact covered p hp j
  · have hz : level A (fun x => x.factorization p) j = 0 := by
      unfold level
      apply card_eq_zero.mpr
      apply filter_false_of_mem
      intro a ha hlevel
      apply hp
      refine mem_image.mpr ⟨(a,p), mem_atoms.mpr ⟨ha, ?_⟩, rfl⟩
      rw [← Nat.support_factorization, Finsupp.mem_support_iff]
      exact (hj.trans_le hlevel).ne'
    rw [hz]
    exact Nat.zero_le _

/-- Actual integer product covering given a feasible headwise Hall instance. -/
theorem coverIntervalFromHall {Request : Type*} [Fintype Request]
    (A : Finset ℕ) (s M : ℕ) (hAM : A ⊆ Ioc 0 M)
    (endpoint : Request × Bool → ℕ × ℕ) (candidates : Request → Finset ℕ)
    (hEndpoint : Function.Injective endpoint)
    (hAvail : ∀ r b, endpoint (r,b) ∈ atoms A)
    (hCand : ∀ r, candidates r ⊆ Ioc s (s+M))
    (hExact : ∀ r x, x ∈ candidates r → ∀ b,
      x.factorization (endpoint (r,b)).2 =
        (endpoint (r,b)).1.factorization (endpoint (r,b)).2)
    (hOrder : ∀ r,
      (endpoint (r,false)).2 ^ ((endpoint (r,false)).1.factorization (endpoint (r,false)).2) <
      (endpoint (r,true)).2 ^ ((endpoint (r,true)).1.factorization (endpoint (r,true)).2))
    (hall : ∀ q : ℕ,
      ∀ S : Finset {r // (endpoint (r,true)).2 ^
        ((endpoint (r,true)).1.factorization (endpoint (r,true)).2) = q},
      S.card ≤ (S.biUnion fun r => candidates r.1).card) :
    ∃ C ⊆ Ioc s (s+M), C.card ≤ (atoms A).card - Fintype.card Request ∧
      (∀ p : ℕ, p.Prime → ∀ j : ℕ, 0 < j →
        level A (fun x => x.factorization p) j ≤ level C (fun x => x.factorization p) j) ∧
      (∏ a ∈ A, a) ∣ (∏ c ∈ C, c) := by
  let exp (a : ℕ × ℕ) := a.1.factorization a.2
  let power (a : ℕ × ℕ) := a.2 ^ exp a
  let val (p a : ℕ) := a.factorization p
  let bases := (atoms A).image Prod.snd
  have hw (x y : ℕ × ℕ) (hb : x.2 = y.2) (he : exp x = exp y) :
      power x = power y := congrArg₂ (· ^ ·) hb he
  have hcap (p : ℕ) (hp : p ∈ bases) (j : ℕ) :=
    atomCapacity hAM s p j (bases_prime hp)
  obtain ⟨C, hCI, hcost, hc⟩ := coverFromHall (atoms A) bases (Ioc s (s+M))
    endpoint candidates Prod.snd exp power val hEndpoint hAvail hCand hExact hw hOrder hall hcap
  have levels := allSourceLevels A C hc
  refine ⟨C, hCI, hcost, levels, ?_⟩
  apply productOfLevelCover _ _ _ _ levels
  · intro a ha
    exact (mem_Ioc.mp (hAM ha)).1.ne'
  · intro c hc'
    exact (Nat.zero_le s |>.trans_lt (mem_Ioc.mp (hCI hc')).1).ne'

/-- Exact pair-free upper bound by the source support size at all interval lengths. -/
theorem coverByDistinctPrimeFactors (A : Finset ℕ) (s M : ℕ) (hAM : A ⊆ Ioc 0 M) :
    ∃ C ⊆ Ioc s (s+M), C.card ≤ ∑ a ∈ A, a.primeFactors.card ∧
      (∀ p : ℕ, p.Prime → ∀ j : ℕ, 0 < j →
        level A (fun x => x.factorization p) j ≤ level C (fun x => x.factorization p) j) ∧
      (∏ a ∈ A, a) ∣ (∏ c ∈ C, c) := by
  let exp (a : ℕ × ℕ) := a.1.factorization a.2
  let val (p a : ℕ) := a.factorization p
  let bases := (atoms A).image Prod.snd
  have hcap (p : ℕ) (hp : p ∈ bases) (j : ℕ) :=
    atomCapacity hAM s p j (bases_prime hp)
  have hcredit (p : ℕ) (_ : p ∈ bases) (j : ℕ) :
      chargeCount ∅ Prod.snd exp p j ≤ level ∅ (val p) j := by
    simp [chargeCount, level]
  obtain ⟨C, hCI, _, hcost, hc⟩ := coverFromCredits bases (Ioc s (s+M)) ∅
    (empty_subset _) (atoms A) ∅ (empty_subset _) val Prod.snd exp hcap hcredit
  simp only [card_empty, sdiff_empty, zero_add] at hcost
  have levels := allSourceLevels A C hc
  refine ⟨C, hCI, hcost.trans_eq (card_atoms A), levels, ?_⟩
  apply productOfLevelCover _ _ _ _ levels
  · intro a ha
    exact (mem_Ioc.mp (hAM ha)).1.ne'
  · intro c hc'
    exact (Nat.zero_le s |>.trans_lt (mem_Ioc.mp (hCI hc')).1).ne'

/-- At most two prime bases per source integer imply the exact coefficient two. -/
theorem coverRankTwo (A : Finset ℕ) (s M : ℕ) (hAM : A ⊆ Ioc 0 M)
    (rankTwo : ∀ a ∈ A, a.primeFactors.card ≤ 2) :
    ∃ C ⊆ Ioc s (s+M), C.card ≤ 2 * A.card ∧
      (∏ a ∈ A, a) ∣ (∏ c ∈ C,c) := by
  obtain ⟨C, hs, hc, _, hdiv⟩ := coverByDistinctPrimeFactors A s M hAM
  refine ⟨C, hs, hc.trans ?_, hdiv⟩
  have hh := sum_le_sum (fun a ha => rankTwo a ha)
  simpa [Nat.mul_comm] using hh

#print axioms countMultiples
#print axioms intervalCapacity
#print axioms charge_eq_level
#print axioms atomCapacity
#print axioms productOfLevelCover
#print axioms card_atoms
#print axioms coverIntervalFromHall
#print axioms coverByDistinctPrimeFactors
#print axioms coverRankTwo

end Erdos708.IntervalLevelCover
