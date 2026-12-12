import Mathlib.Data.Nat.GCD.Basic
import WideIntervalUpper

/-!
# Prime multiplicities in a minimal failure
-/

/-! ## Quantitative Multiplicity -/

/-!
Exact integer multiplicity lower bound behind the real-log estimates
of the manuscript.  All quantifiers are over natural numbers; no
approximations, floors of logarithms, or assumed prime distribution.
-/
namespace Erdos708.QuantitativeMultiplicity

/-- If m = 2k+1 allocated factors all have at least d, their total
source budget is p*d^m ≤ M^(k+1). If replacement forces M < p*d*E,
then the demand E must obey the sharp power inequality below.
This directly implies E ≥ 2 whenever p² ≤ M. -/
theorem multiplicity_power_bound
    (M p d E k : ℕ) (hM : 0 < M)
    (hbudget : p * d ^ (2*k+1) ≤ M ^ (k+1))
    (hforce : M < p * d * E) :
    M ^ k < (p*p) ^ k * E ^ (2*k+1) := by
  have hexp : p ^ (2*k+1) = p * (p*p)^k := by
    calc
      p ^ (2*k+1) = p ^ (k+k+1) := by congr 1; omega
      _ = p ^ (k+k) * p := by rw [pow_succ]
      _ = (p^k*p^k)*p := by rw [pow_add]
      _ = p*(p*p)^k := by rw [mul_pow]; ac_rfl
  have hprod :
      (p*d) ^ (2*k+1) = (p*d^(2*k+1)) * (p*p)^k := by
    rw [mul_pow, hexp]
    ring
  have hm : 2*k+1 ≠ 0 := by omega
  have hstrict : M^(2*k+1) < (p*d*E)^(2*k+1) :=
    Nat.pow_lt_pow_left hforce hm
  have hmult : (p*d^(2*k+1)) * (p*p)^k * E^(2*k+1) ≤
      M^(k+1) * (p*p)^k * E^(2*k+1) := by
    exact Nat.mul_le_mul_right (E^(2*k+1))
      (Nat.mul_le_mul_right ((p*p)^k) hbudget)
  have hmain : M^(2*k+1) < M^(k+1) * ((p*p)^k*E^(2*k+1)) := by
    calc
      M^(2*k+1) < (p*d*E)^(2*k+1) := hstrict
      _ = (p*d^(2*k+1))*(p*p)^k*E^(2*k+1) := by rw [mul_pow, hprod]
      _ ≤ M^(k+1)*(p*p)^k*E^(2*k+1) := hmult
      _ = M^(k+1)*((p*p)^k*E^(2*k+1)) := by ring
  have hpowers : M^(2*k+1) = M^k * M^(k+1) := by
    rw [← pow_add]
    congr 1
    omega
  have hpositive : 0 < M^(k+1) := pow_pos hM _
  have hcancel : (M^k)*M^(k+1) <
      ((p*p)^k*E^(2*k+1))*M^(k+1) := by
    calc
      M^k * M^(k+1) = M^(2*k+1) := hpowers.symm
      _ < M^(k+1)*((p*p)^k*E^(2*k+1)) := hmain
      _ = ((p*p)^k*E^(2*k+1))*M^(k+1) := by
        rw [Nat.mul_comm]
  by_contra hn
  have hreverse : (p*p)^k*E^(2*k+1) ≤ M^k := by omega
  have hcontr := Nat.mul_le_mul_right (M^(k+1)) hreverse
  omega

#print axioms multiplicity_power_bound
end Erdos708.QuantitativeMultiplicity

/-! ## Factor Allocation -/

/-!
Factor allocation for an arbitrary divisor of the selected-site product.

Given T > 0 and T | product(B), construct positive factors allocated(b)
such that allocated(b) | b at every selected site and
product(allocated) = T. This is unconditional and uses no factorization
or prime-dependent hypotheses. The proof uses gcd cancellation.
-/
namespace Erdos708.FactorAllocation
open Finset

theorem allocate_divisor_to_sites
    (B : Finset ℕ) (T : ℕ) (hT : 0 < T)
    (hdiv : T ∣ ∏ b ∈ B, b) :
    ∃ allocated : ℕ → ℕ,
      (∀ b ∈ B, 0 < allocated b ∧ allocated b ∣ b) ∧
      (∏ b ∈ B, allocated b) = T := by
  classical
  induction B using Finset.induction_on generalizing T with
  | empty =>
      have ht1 : T = 1 := Nat.dvd_one.mp (by simpa using hdiv)
      refine ⟨fun _ => 1, ?_, ?_⟩
      · intro b hb
        simp at hb
      · simp [ht1]
  | @insert b S hb ih =>
      have hsrc : T ∣ b * (∏ x ∈ S, x) := by
        simpa only [Finset.prod_insert hb] using hdiv
      let g := T.gcd b
      have hgT : g ∣ T := Nat.gcd_dvd_left T b
      have hgB : g ∣ b := Nat.gcd_dvd_right T b
      have hgPos : 0 < g := Nat.gcd_pos_of_pos_left b hT
      let t := T / g
      have htPos : 0 < t :=
        Nat.div_pos (Nat.le_of_dvd hT hgT) hgPos
      have hTsplit : T = g * t := by
        calc
          T = (T / g) * g := (Nat.div_mul_cancel hgT).symm
          _ = g * t := by simp [t, Nat.mul_comm]
      have hbsplit : b = g * (b / g) := by
        calc
          b = (b / g) * g := (Nat.div_mul_cancel hgB).symm
          _ = g * (b / g) := Nat.mul_comm _ _
      have htrim : t ∣ (b / g) * (∏ x ∈ S, x) := by
        have h : g * t ∣ g * ((b / g) * (∏ x ∈ S, x)) := by
          calc
            g * t = T := hTsplit.symm
            _ ∣ b * (∏ x ∈ S, x) := hsrc
            _ = g * ((b / g) * (∏ x ∈ S, x)) := by
              conv_lhs => rw [hbsplit]
              ring
        exact (Nat.mul_dvd_mul_iff_left hgPos).mp h
      have hcoprime : t.Coprime (b / g) := by
        dsimp [t, g]
        exact Nat.coprime_div_gcd_div_gcd hgPos
      have hrest : t ∣ ∏ x ∈ S, x := by
        apply hcoprime.dvd_of_dvd_mul_right
        simpa only [Nat.mul_comm (b/g) (∏ x ∈ S, x)] using htrim
      obtain ⟨f,hf,hprod⟩ := ih t htPos hrest
      let allocated : ℕ → ℕ := fun x => if x = b then g else f x
      have hS : ∀ x ∈ S, allocated x = f x := by
        intro x hx
        have hne : x ≠ b := by
          intro he
          subst x
          exact hb hx
        simp [allocated, hne]
      refine ⟨allocated, ?_, ?_⟩
      · intro x hx
        rcases Finset.mem_insert.mp hx with heq | hxS
        · have hxb : x = b := heq
          subst x
          simpa [allocated] using (show 0 < g ∧ g ∣ b from ⟨hgPos,hgB⟩)
        · rw [hS x hxS]
          exact hf x hxS
      · have heq : (∏ x ∈ S, allocated x) = ∏ x ∈ S, f x := by
          apply Finset.prod_congr rfl
          intro x hx
          exact hS x hx
        rw [Finset.prod_insert hb, heq, hprod]
        change (if b = b then g else f b) * t = T
        simpa using hTsplit.symm

#print axioms allocate_divisor_to_sites
end Erdos708.FactorAllocation

/-! ## Divisor Deficit -/

/-!
A local divisor-deficit certificate for arbitrary natural numbers.

If T divides P, but p*T does not divide P, then the p-valuation of P
is exactly the p-valuation of T.  This is the *one-missing-p* assertion
needed before any factor allocation into the selected positions, and
does not depend on the number or order of those positions.
-/
namespace Erdos708.DivisorDeficit

theorem factorization_exact_of_divides_not_topup
    (p T P : ℕ) (_hp : p.Prime)
    (hT : T ≠ 0) (hP : P ≠ 0)
    (hdiv : T ∣ P) (hbad : ¬ p*T ∣ P) :
    P.factorization p = T.factorization p := by
  obtain ⟨u, hu⟩ := hdiv
  have hu0 : u ≠ 0 := by
    intro hz
    have hzero : P = 0 := by simpa [hz] using hu
    exact hP hzero
  have hnot : ¬ p ∣ u := by
    intro hd
    obtain ⟨v, hv⟩ := hd
    apply hbad
    refine ⟨v, ?_⟩
    calc
      P = T * u := hu
      _ = T * (p * v) := by rw [hv]
      _ = (p * T) * v := by ring
  calc
    P.factorization p = (T*u).factorization p := by rw [hu]
    _ = T.factorization p + u.factorization p := by
      rw [Nat.factorization_mul hT hu0]
      rfl
    _ = T.factorization p := by
      rw [Nat.factorization_eq_zero_of_not_dvd hnot]
      omega

theorem exact_one_missing_prime
    (p T D P : ℕ) (hp : p.Prime) (hT : T ≠ 0)
    (hP : P ≠ 0) (hD : D = p*T)
    (hdiv : T ∣ P) (hbad : ¬ D ∣ P) :
    P.factorization p = D.factorization p - 1 := by
  have hnot : ¬ p*T ∣ P := by simpa [hD] using hbad
  have hfactor := factorization_exact_of_divides_not_topup
    p T P hp hT hP hdiv hnot
  have hDfact : D.factorization p = 1 + T.factorization p := by
    rw [hD, Nat.factorization_mul hp.ne_zero hT]
    simp [hp.factorization_self]
  omega

#print axioms factorization_exact_of_divides_not_topup
#print axioms exact_one_missing_prime
end Erdos708.DivisorDeficit

/-! ## Minimal Cover Size -/

/-!
The missing "exactly m sites" step in the minimal-failing-divisor
argument. Every target interval has full prime-power capacity. If
a set B covers T=D/p but fails to cover D, its p-valuation is exactly
one short; a fresh p-multiple outside B must then exist. Hence an
uncoverable D cannot have a T-cover with fewer than m sites.

We leave the global target capacity assumption explicit; it follows
from interval factorial/product supply in the established project.
-/
namespace Erdos708.MinimalCoverSize
open Finset Erdos708.DivisorDeficit

theorem fresh_multiple_from_valuation_deficit
    (I B : Finset ℕ) (p T : ℕ) (hp : p.Prime)
    (hT : 0 < T)
    (hBI : B ⊆ I) (hIpos : ∀ x ∈ I, 0 < x)
    (hTCover : T ∣ ∏ b ∈ B, b)
    (hDmiss : ¬ p*T ∣ ∏ b ∈ B, b)
    (hcapacity : (p*T).factorization p ≤
      ∑ x ∈ I, x.factorization p) :
    ∃ x ∈ I, x ∉ B ∧ p ∣ x := by
  classical
  have hBpos : ∀ x ∈ B, 0 < x := by
    intro x hx
    exact hIpos x (hBI hx)
  have hprodB : 0 < ∏ b ∈ B, b := Finset.prod_pos hBpos
  have heq := exact_one_missing_prime
    p T (p*T) (∏ b ∈ B, b) hp hT.ne' hprodB.ne' rfl hTCover hDmiss
  have hsumB : (∑ b ∈ B, b.factorization p) =
      (p*T).factorization p - 1 := by
    rw [← Nat.factorization_prod_apply (fun b hb => (hBpos b hb).ne')]
    exact heq
  have hEpositive : 0 < (p*T).factorization p := by
    have hpdiv : p^1 ∣ p*T := by
      simp
    exact (hp.pow_dvd_iff_le_factorization
      (Nat.mul_pos hp.pos hT).ne').mp hpdiv
  have hstrict : (∑ b ∈ B, b.factorization p) <
      ∑ x ∈ I, x.factorization p := by omega
  by_contra hexists
  have hno : ∀ x ∈ I \ B, ¬p ∣ x := by
    intro x hx hpdiv
    apply hexists
    exact ⟨x,(mem_sdiff.mp hx).1,(mem_sdiff.mp hx).2,hpdiv⟩
  have hzeros : (∑ x ∈ I \ B, x.factorization p) = 0 := by
    apply Finset.sum_eq_zero
    intro x hx
    exact Nat.factorization_eq_zero_of_not_dvd (hno x hx)
  have hunion : B ∪ (I \ B) = I := sup_sdiff_cancel_right hBI
  have hdisj : Disjoint B (I \ B) := disjoint_sdiff_self_right
  have hsame : (∑ x ∈ I, x.factorization p) =
      (∑ x ∈ B, x.factorization p) := by
    rw [← hunion, Finset.sum_union hdisj, hzeros, Nat.add_zero]
  omega

theorem cover_of_smaller_divisor_uses_full_budget
    (I B : Finset ℕ) (p T m : ℕ) (hp : p.Prime)
    (hT : 0 < T)
    (hBI : B ⊆ I) (hIpos : ∀ x ∈ I, 0 < x)
    (hTCover : T ∣ ∏ b ∈ B, b)
    (hcapacity : (p*T).factorization p ≤
      ∑ x ∈ I, x.factorization p)
    (hBcard : B.card ≤ m)
    (hfailure : ∀ C : Finset ℕ, C ⊆ I → C.card ≤ m →
      ¬ p*T ∣ ∏ c ∈ C, c) :
    B.card = m := by
  classical
  by_contra hneq
  have hstrict : B.card < m := by omega
  have hmiss := hfailure B hBI hBcard
  obtain ⟨x,hxI,hxB,hpdiv⟩ :=
    fresh_multiple_from_valuation_deficit I B p T hp hT
      hBI hIpos hTCover hmiss hcapacity
  let C : Finset ℕ := insert x B
  have hCI : C ⊆ I := by
    intro y hy
    rcases mem_insert.mp hy with rfl | hmem
    · exact hxI
    · exact hBI hmem
  have hCcard : C.card ≤ m := by
    dsimp [C]
    rw [Finset.card_insert_of_notMem hxB]
    omega
  have hcover : p*T ∣ ∏ y ∈ C, y := by
    dsimp [C]
    rw [Finset.prod_insert hxB]
    exact Nat.mul_dvd_mul hpdiv hTCover
  exact hfailure C hCI hCcard hcover

#print axioms fresh_multiple_from_valuation_deficit
#print axioms cover_of_smaller_divisor_uses_full_budget
end Erdos708.MinimalCoverSize

/-! ## Full Interval Capacity -/

/-!
Removing the prime-capacity hypothesis from the "m sites" lemma:
if D=p*T divides the full target product, then its p-valuation is
automatically supplied by all sites of the target.  No analytic
assumption or interval shift restriction is introduced.
-/
namespace Erdos708.FullIntervalCapacity
open Finset Erdos708.MinimalCoverSize

theorem prime_capacity_of_product_divisibility
    (I : Finset ℕ) (D p : ℕ)
    (hD : 0 < D)
    (hIpos : ∀ x ∈ I, 0 < x)
    (hfull : D ∣ ∏ x ∈ I, x) :
    D.factorization p ≤ ∑ x ∈ I, x.factorization p := by
  have hProdPos : 0 < ∏ x ∈ I, x := Finset.prod_pos hIpos
  have hf : D.factorization ≤ (∏ x ∈ I, x).factorization :=
    (Nat.factorization_le_iff_dvd hD.ne' hProdPos.ne').mpr hfull
  have hpbound : D.factorization p ≤ (∏ x ∈ I, x).factorization p := hf p
  simpa only [Nat.factorization_prod_apply (fun x hx => (hIpos x hx).ne')]
    using hpbound

theorem smaller_divisor_cover_uses_exact_budget
    (I B : Finset ℕ) (p T m : ℕ) (hp : p.Prime)
    (hT : 0 < T)
    (hBI : B ⊆ I) (hIpos : ∀ x ∈ I, 0 < x)
    (hTcover : T ∣ ∏ b ∈ B, b)
    (hFull : p*T ∣ ∏ x ∈ I, x)
    (hBcard : B.card ≤ m)
    (hFailure : ∀ C : Finset ℕ, C ⊆ I → C.card ≤ m →
      ¬ p*T ∣ ∏ c ∈ C, c) :
    B.card = m := by
  have hc : (p*T).factorization p ≤ ∑ x ∈ I, x.factorization p :=
    prime_capacity_of_product_divisibility I (p*T) p
      (Nat.mul_pos hp.pos hT) hIpos hFull
  exact cover_of_smaller_divisor_uses_full_budget
    I B p T m hp hT hBI hIpos hTcover hc hBcard hFailure

#print axioms prime_capacity_of_product_divisibility
#print axioms smaller_divisor_cover_uses_exact_budget
end Erdos708.FullIntervalCapacity

/-! ## Minimal Size From Source -/

/-!
The full cardinality of the minimal D/p covering is forced by the
actual interval-product supply. There is no independent prime-power
capacity assumption and no condition on the shift.

This is the "the D/p-cover must use exactly m sites" step of the
minimal failing divisor lemma, assuming such a cover already exists.
-/
namespace Erdos708.MinimalSizeFromSource
open Finset Erdos708.FullIntervalCapacity

theorem divisor_cover_has_exact_size
    (A B : Finset ℕ) (M start D p m : ℕ)
    (hp : p.Prime)
    (hA : ∀ a ∈ A, 2 ≤ a ∧ a ≤ M)
    (hDdiv : D ∣ ∏ a ∈ A, a)
    (hPdiv : p ∣ D)
    (hBsub : B ⊆ Ioc start (start+M))
    (hBsize : B.card ≤ m)
    (hTcover : D/p ∣ ∏ b ∈ B, b)
    (hFailure : ∀ C : Finset ℕ, C ⊆ Ioc start (start+M) →
      C.card ≤ m → ¬ D ∣ ∏ c ∈ C, c) :
    B.card = m := by
  have hAprod : 0 < ∏ a ∈ A, a := by
    apply Finset.prod_pos
    intro a ha
    have h := hA a ha
    omega
  have hDpos : 0 < D := by
    by_contra hz
    have hzD : D = 0 := by omega
    subst D
    have hzero : (∏ a ∈ A, a) = 0 := by simpa using hDdiv
    omega
  have hTpos : 0 < D/p :=
    Nat.div_pos (Nat.le_of_dvd hDpos hPdiv) hp.pos
  have hDfact : D = p * (D/p) := by
    calc
      D = (D/p)*p := (Nat.div_mul_cancel hPdiv).symm
      _ = p*(D/p) := Nat.mul_comm _ _
  have hIpos : ∀ x ∈ Ioc start (start+M), 0 < x := by
    intro x hx
    have hm := Finset.mem_Ioc.mp hx
    omega
  have hFullA : (∏ a ∈ A, a) ∣
      ∏ x ∈ Ioc start (start+M), x :=
    Erdos708.IntegralBound.full_supply_finset A M start hA
  have hFullD : D ∣ ∏ x ∈ Ioc start (start+M), x :=
    Nat.dvd_trans hDdiv hFullA
  have hFull : p*(D/p) ∣ ∏ x ∈ Ioc start (start+M), x := by
    rw [←hDfact]
    exact hFullD
  have hFail : ∀ C : Finset ℕ, C ⊆ Ioc start (start+M) →
      C.card ≤ m → ¬ p*(D/p) ∣ ∏ c ∈ C, c := by
    intro C hCI hcard
    rw [←hDfact]
    exact hFailure C hCI hcard
  exact smaller_divisor_cover_uses_exact_budget
    (Ioc start (start+M)) B p (D/p) m hp hTpos
    hBsub hIpos hTcover hFull hBsize hFail

#print axioms divisor_cover_has_exact_size
end Erdos708.MinimalSizeFromSource

/-! ## Prime Top Up -/

/-!
Uniform shifted-interval supply and the "forced multiples" count.
This is the source of the prime-exponent lower bound used in the
minimal-failing-divisor argument; the remaining replacement argument
has to be formalized separately.

All inequalities are integer inequalities, not approximations by logarithms.
-/
namespace Erdos708.ForcedMultiples

open Finset Erdos708.IntervalLevelCover

theorem forced_divisor_count
    (s M q : Nat) (hq : 0 < q)
    (B : Finset Nat)
    (forced : ∀ x ∈ Ioc s (s + M), q ∣ x → x ∈ B) :
    M / q ≤ B.card := by
  have hsub :
      ((Ioc s (s + M)).filter (fun x => q ∣ x)) ⊆ B := by
    intro x hx
    obtain ⟨hxI, hxd⟩ := mem_filter.mp hx
    exact forced x hxI hxd
  have hcard := card_le_card hsub
  rw [countMultiples s M q hq] at hcard
  have hfloor : s / q + M / q ≤ (s + M) / q := Nat.div_add_div_le_add_div
  omega

theorem forced_prime_count
    (p d s M : Nat) (hp : p.Prime) (hd : 0 < d)
    (B : Finset Nat)
    (forced : ∀ x ∈ Ioc s (s + M), p*d ∣ x → x ∈ B) :
    M / (p*d) ≤ (B.filter (fun x => p ∣ x)).card := by
  have hq : 0 < p*d := Nat.mul_pos hp.pos hd
  apply forced_divisor_count s M (p*d) hq (B.filter (fun x => p ∣ x))
  intro x hx hdvd
  apply mem_filter.mpr
  exact ⟨forced x hx hdvd, (dvd_mul_right p d).trans hdvd⟩

theorem prime_divisor_count_le_valuation
    (p s M : Nat) (hp : p.Prime)
    (B : Finset Nat) (hBI : B ⊆ Ioc s (s + M)) :
    (B.filter (fun x => p ∣ x)).card ≤
      ∑ x ∈ B, x.factorization p := by
  have point : ∀ x ∈ B,
      (if p ∣ x then 1 else 0) ≤ x.factorization p := by
    intro x hx
    by_cases hd : p ∣ x
    · have hpos : x ≠ 0 :=
        (Nat.zero_le s |>.trans_lt (mem_Ioc.mp (hBI hx)).1).ne'
      have hv : 1 ≤ x.factorization p :=
        (hp.pow_dvd_iff_le_factorization hpos).mp (by simpa using hd)
      simpa [hd] using hv
    · simp [hd]
  have id : (B.filter (fun x => p ∣ x)).card =
      ∑ x ∈ B, if p ∣ x then 1 else 0 := by
    simp
  rw [id]
  exact Finset.sum_le_sum point

theorem forced_prime_valuation_bound
    (p d s M : Nat) (hp : p.Prime) (hd : 0 < d)
    (B : Finset Nat) (hBI : B ⊆ Ioc s (s + M))
    (forced : ∀ x ∈ Ioc s (s + M), p*d ∣ x → x ∈ B) :
    M / (p*d) ≤ ∑ x ∈ B, x.factorization p := by
  exact (forced_prime_count p d s M hp hd B forced).trans
    (prime_divisor_count_le_valuation p s M hp B hBI)


/-- A direct integer form of the forced-multiplicity estimate.
If the selected sites have exactly E-1 p-factors and all p*d multiples
are forced to be selected, then floor(M/(p*d)) is strictly below E. -/
theorem forced_exponent_lower
    (E p d s M : Nat) (hp : p.Prime) (hd : 0 < d) (hE : 0 < E)
    (B : Finset Nat) (hBI : B ⊆ Ioc s (s + M))
    (forced : ∀ x ∈ Ioc s (s + M), p*d ∣ x → x ∈ B)
    (exact : (∑ x ∈ B, x.factorization p) = E - 1) :
    M / (p*d) < E := by
  have h := forced_prime_valuation_bound p d s M hp hd B hBI forced
  omega

#print axioms forced_exponent_lower

#print axioms forced_divisor_count
#print axioms forced_prime_count
#print axioms prime_divisor_count_le_valuation
#print axioms forced_prime_valuation_bound

end Erdos708.ForcedMultiples

/-! ## Forced Replacement -/

/-!
The *replacement* half of the minimal-failing-divisor argument (section 1
of the 12 Dec manuscript).  Unlike the earlier PrimeTopUp module, the
forcing of ALL p*d multiples is proved from the failure of a size-m cover.

The data "allocated" encode a factor of D/p allotted to every selected
site.  No pairwise coprimality is assumed between allocated factors.
-/
namespace Erdos708.ForcedReplacement
open Finset Erdos708.ForcedMultiples

private theorem allocated_product_dvd
    (S : Finset ℕ) (allocated : ℕ → ℕ)
    (h : ∀ y ∈ S, allocated y ∣ y) :
    (∏ y ∈ S, allocated y) ∣ ∏ y ∈ S, y := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      have hhead : allocated a ∣ a := h a (by simp)
      have htail : ∀ y ∈ S, allocated y ∣ y := by
        intro y hy
        exact h y (by simp [hy])
      exact Nat.mul_dvd_mul hhead (ih htail)

/-- If the assigned factors already multiply to a multiple of D/p,
replacing site b with ANY unused multiple of p*allocated(b) would
immediately give a product-divisibility cover of D of the same size. -/
theorem replacement_covers
    (B : Finset ℕ) (allocated : ℕ → ℕ)
    (D p b x : ℕ)
    (hb : b ∈ B) (hx : x ∉ B)
    (halloc : ∀ y ∈ B, allocated y ∣ y)
    (hD : D ∣ p * ∏ y ∈ B, allocated y)
    (hpx : p * allocated b ∣ x) :
    D ∣ ∏ y ∈ insert x (B.erase b), y := by
  classical
  have hrest : ∀ y ∈ B.erase b, allocated y ∣ y := by
    intro y hy
    exact halloc y (erase_subset _ _ hy)
  have hrestprod := allocated_product_dvd (B.erase b) allocated hrest
  have hfac : p * (∏ y ∈ B, allocated y) =
      (p * allocated b) * (∏ y ∈ B.erase b, allocated y) := by
    rw [← Finset.mul_prod_erase B allocated hb]
    ac_rfl
  have hDrest : D ∣ (p * allocated b) * ∏ y ∈ B.erase b, allocated y := by
    rw [← hfac]
    exact hD
  have hnew : D ∣ x * ∏ y ∈ B.erase b, y :=
    dvd_trans hDrest (Nat.mul_dvd_mul hpx hrestprod)
  have hxnot : x ∉ B.erase b := fun he => hx (erase_subset _ _ he)
  rw [Finset.prod_insert hxnot]
  exact hnew

/-- Main replacement-forcing lemma: if NO cover of size <= |B| can
cover D, then every interval site divisible by p*allocated(b)
must already be in B. -/
theorem forced_multiples_of_failed_cover
    (I B : Finset ℕ) (D p b : ℕ) (allocated : ℕ → ℕ)
    (hBI : B ⊆ I) (hb : b ∈ B)
    (halloc : ∀ y ∈ B, allocated y ∣ y)
    (hD : D ∣ p * ∏ y ∈ B, allocated y)
    (failure : ∀ C : Finset ℕ, C ⊆ I → C.card ≤ B.card →
      ¬ D ∣ ∏ y ∈ C, y) :
    ∀ x ∈ I, p * allocated b ∣ x → x ∈ B := by
  classical
  intro x hxI hpx
  by_contra hxB
  let C : Finset ℕ := insert x (B.erase b)
  have hxnot : x ∉ B.erase b := fun he => hxB (erase_subset _ _ he)
  have hCI : C ⊆ I := by
    intro y hy
    rcases mem_insert.mp hy with rfl | hy
    · exact hxI
    · exact hBI (erase_subset _ _ hy)
  have hc : C.card ≤ B.card := by
    have hBpos : 0 < B.card := Finset.card_pos.mpr ⟨b, hb⟩
    dsimp [C]
    rw [Finset.card_insert_of_notMem hxnot, card_erase_of_mem hb]
    omega
  have hd : D ∣ ∏ y ∈ C, y :=
    replacement_covers B allocated D p b x hb hxB halloc hD hpx
  exact failure C hCI hc hd

/-- Consequence of the swap argument and exact interval divisibility
count: no real logarithms or unproved forcing hypothesis remains.
The precise p-valuation of the chosen sites is an explicit premise. -/
theorem forced_prime_exponent_from_failure
    (s M D E p b : ℕ) (hp : p.Prime) (hE : 0 < E)
    (B : Finset ℕ) (hBI : B ⊆ Ioc s (s+M))
    (hb : b ∈ B) (allocated : ℕ → ℕ)
    (hd : 0 < allocated b)
    (halloc : ∀ y ∈ B, allocated y ∣ y)
    (hD : D ∣ p * ∏ y ∈ B, allocated y)
    (failure : ∀ C : Finset ℕ, C ⊆ Ioc s (s+M) →
      C.card ≤ B.card → ¬ D ∣ ∏ y ∈ C, y)
    (hexact : (∑ y ∈ B, y.factorization p) = E - 1) :
    M / (p * allocated b) < E := by
  apply forced_exponent_lower E p (allocated b) s M hp hd hE B hBI
  · exact forced_multiples_of_failed_cover (Ioc s (s+M)) B D p b
      allocated hBI hb halloc hD failure
  · exact hexact

/-- Convert the floor estimate to the useful *integer product* form.
It is valid even when p divides the allocated factor b. -/
theorem forced_integer_product_bound
    (s M D E p b : ℕ) (hp : p.Prime) (hE : 0 < E)
    (B : Finset ℕ) (hBI : B ⊆ Ioc s (s+M))
    (hb : b ∈ B) (allocated : ℕ → ℕ)
    (hd : 0 < allocated b)
    (halloc : ∀ y ∈ B, allocated y ∣ y)
    (hD : D ∣ p * ∏ y ∈ B, allocated y)
    (failure : ∀ C : Finset ℕ, C ⊆ Ioc s (s+M) →
      C.card ≤ B.card → ¬ D ∣ ∏ y ∈ C, y)
    (hexact : (∑ y ∈ B, y.factorization p) = E - 1) :
    M < (p * allocated b) * E := by
  let q := p * allocated b
  have hq : 0 < q := Nat.mul_pos hp.pos hd
  have hfloor : M / q < E := by
    simpa [q] using forced_prime_exponent_from_failure s M D E p b hp hE
      B hBI hb allocated hd halloc hD failure hexact
  have hEbound : M / q + 1 ≤ E := by omega
  have hdiv : M = (M / q) * q + M % q := by
    simpa [Nat.add_comm, Nat.mul_comm] using (Nat.mod_add_div M q).symm
  have hstrict : M < (M / q + 1) * q := by
    calc
      M = (M / q) * q + M % q := hdiv
      _ < (M / q) * q + q := Nat.add_lt_add_left (Nat.mod_lt M hq) _
      _ = (M / q + 1) * q := by ring
  have hbound : M < q * E := by
    calc
      M < (M / q + 1) * q := hstrict
      _ ≤ E * q := Nat.mul_le_mul_right q hEbound
      _ = q * E := Nat.mul_comm E q
  simpa [q] using hbound

#print axioms replacement_covers
#print axioms forced_multiples_of_failed_cover
#print axioms forced_prime_exponent_from_failure
#print axioms forced_integer_product_bound
end Erdos708.ForcedReplacement

/-! ## Selected Valuation -/

/-!
Exactness of the selected p-valuation in a minimal failing divisor.

If the selected cover is divisible by D/p but not by D, the deficit is
*exactly one p-factor*. This lemma eliminates a hypothesis that was
previously left open in the small-prime multiplicity bridge.

No coprimality is imposed on the allocated factors, and p may divide
several of them.
-/
namespace Erdos708.SelectedValuation
open Finset

private theorem allocated_product_divides_selected
    (B : Finset ℕ) (f : ℕ → ℕ)
    (h : ∀ b ∈ B, f b ∣ b) :
    (∏ b ∈ B, f b) ∣ (∏ b ∈ B, b) := by
  classical
  induction B using Finset.induction_on with
  | empty => simp
  | @insert b B hb ih =>
      have hhead := h b (by simp)
      have htail : ∀ y ∈ B, f y ∣ y := by
        intro y hy
        exact h y (by simp [hy])
      rw [Finset.prod_insert hb, Finset.prod_insert hb]
      exact Nat.mul_dvd_mul hhead (ih htail)

/-- From D = p * product(allocated) and the failure of D to divide
the selected product, obtain the exact missing exponent at p. -/
theorem exact_prime_deficit
    (B : Finset ℕ) (p D : ℕ) (hp : p.Prime)
    (f : ℕ → ℕ)
    (hBpos : ∀ b ∈ B, 0 < b)
    (hfpos : ∀ b ∈ B, 0 < f b)
    (hf : ∀ b ∈ B, f b ∣ b)
    (hfact : D = p * ∏ b ∈ B, f b)
    (hbad : ¬ D ∣ ∏ b ∈ B, b) :
    (∑ b ∈ B, b.factorization p) = D.factorization p - 1 := by
  classical
  let T := ∏ b ∈ B, f b
  let P := ∏ b ∈ B, b
  have hTpos : 0 < T := by
    dsimp [T]
    exact Finset.prod_pos hfpos
  have hPpos : 0 < P := by
    dsimp [P]
    exact Finset.prod_pos hBpos
  have hTP : T ∣ P := allocated_product_divides_selected B f hf
  obtain ⟨u, hu⟩ := hTP
  have hu0 : u ≠ 0 := by
    intro hz
    have hzero : P = 0 := by simpa [hz] using hu
    exact (Nat.ne_of_gt hPpos) hzero
  have hno : ¬ p ∣ u := by
    intro hpd
    obtain ⟨v, hv⟩ := hpd
    apply hbad
    have hDprime : D = p*T := hfact
    refine ⟨v, ?_⟩
    change P = D * v
    calc
      P = T * u := hu
      _ = T * (p * v) := by rw [hv]
      _ = (p * T) * v := by ring
      _ = D * v := by rw [hDprime]
  have hDfactor : D.factorization p = 1 + T.factorization p := by
    have hDprime : D = p*T := hfact
    rw [hDprime, Nat.factorization_mul hp.ne_zero (Nat.ne_of_gt hTpos)]
    simp [hp.factorization_self]
  have hPfactor : P.factorization p = T.factorization p + u.factorization p := by
    simp [hu, Nat.factorization_mul (Nat.ne_of_gt hTpos) hu0]
  have huFactor : u.factorization p = 0 :=
    Nat.factorization_eq_zero_of_not_dvd hno
  have hSum : (∑ b ∈ B, b.factorization p) = P.factorization p := by
    dsimp [P]
    symm
    exact Nat.factorization_prod_apply (fun b hb => (Nat.ne_of_gt (hBpos b hb)))
  calc
    (∑ b ∈ B, b.factorization p) = P.factorization p := hSum
    _ = T.factorization p := by rw [hPfactor, huFactor]; omega
    _ = D.factorization p - 1 := by omega

#print axioms exact_prime_deficit
end Erdos708.SelectedValuation

/-! ## Min Allocated Factor -/

/-!
The minimum allocated factor, and a purely integer prime-multiplicity
consequence of the site replacement argument.

This is deliberately independent of any real logarithm, logarithmic
rounding, or prime number theorem.
-/
namespace Erdos708.MinAllocatedFactor
open Finset

private theorem uniform_power_le_product
    (B : Finset ℕ) (allocated : ℕ → ℕ) (d : ℕ)
    (hlower : ∀ b ∈ B, d ≤ allocated b) :
    d ^ B.card ≤ ∏ b ∈ B, allocated b := by
  classical
  induction B using Finset.induction_on with
  | empty => simp
  | @insert b B hb ih =>
      have hhead : d ≤ allocated b := hlower b (by simp)
      have htail : ∀ x ∈ B, d ≤ allocated x := by
        intro x hx
        exact hlower x (by simp [hx])
      have hprod := ih htail
      rw [Finset.card_insert_of_notMem hb, Finset.prod_insert hb, pow_succ]
      simpa only [mul_comm] using Nat.mul_le_mul hprod hhead

/-- One selected position carries a factor d whose m-th power does
not exceed the product of ALL m assigned factors. The allocation
may contain repeated factors, including powers of a given prime. -/
theorem exists_min_allocated_factor
    (B : Finset ℕ) (allocated : ℕ → ℕ) (hB : B.Nonempty) :
    ∃ b ∈ B, (∀ x ∈ B, allocated b ≤ allocated x) ∧
      (allocated b) ^ B.card ≤ ∏ x ∈ B, allocated x := by
  classical
  obtain ⟨b, hb, hmin⟩ := B.exists_min_image allocated hB
  exact ⟨b, hb, hmin, uniform_power_le_product B allocated (allocated b) hmin⟩

/-- Integer-only multiplicity estimate. Write m=2n-1, with n=k+1.
The first premise is the product budget from the m selected allocations;
the second comes from the forced-multiple replacement inequality.
If p² ≤ M, no prime can occur only once in a minimal failure. -/
theorem multiplicity_at_least_two
    (p d M E k : ℕ)
    (_hp : 0 < p)
    (hroot : p * p ≤ M)
    (hbudget : p * d ^ (2 * k + 1) ≤ M ^ (k + 1))
    (hforce : M < p * d * E) :
    2 ≤ E := by
  have hEpos : 0 < E := by
    by_contra h
    have hz : E = 0 := by omega
    subst E
    simp at hforce
  by_contra hnot
  have heq : E = 1 := by omega
  subst E
  have hf : M < p * d := by simpa using hforce
  have hexp : p ^ (2 * k + 1) = p * (p * p) ^ k := by
    calc
      p ^ (2 * k + 1) = p ^ (k + k + 1) := by congr 1; omega
      _ = p ^ (k + k) * p := by rw [pow_succ]
      _ = (p ^ k * p ^ k) * p := by rw [pow_add]
      _ = p * (p * p) ^ k := by rw [mul_pow]; ac_rfl
  have hdecompose :
      (p * d) ^ (2 * k + 1) =
        (p * d ^ (2 * k + 1)) * (p * p) ^ k := by
    rw [mul_pow, hexp]
    ring
  have hpower : (p * p) ^ k ≤ M ^ k :=
    Nat.pow_le_pow_left hroot k
  have hproduct : (p * d ^ (2 * k + 1)) * (p * p) ^ k ≤
      M ^ (k + 1) * M ^ k :=
    Nat.mul_le_mul hbudget hpower
  have hEqRight : M ^ (k + 1) * M ^ k = M ^ (2 * k + 1) := by
    rw [← pow_add]
    congr 1
    omega
  have hstrict : M ^ (2 * k + 1) < (p * d) ^ (2 * k + 1) :=
    Nat.pow_lt_pow_left hf (by omega)
  have hback : (p * d) ^ (2 * k + 1) ≤ M ^ (2 * k + 1) := by
    rw [hdecompose, ← hEqRight]
    exact hproduct
  exact (Nat.not_lt.mpr hback) hstrict

#print axioms exists_min_allocated_factor
#print axioms multiplicity_at_least_two

end Erdos708.MinAllocatedFactor

/-! ## Small Prime Multiplicity -/

/-!
First nontrivial global consequence of the minimal-divisor replacement
argument, entirely with NATURAL-NUMBER arithmetic.  It proves the
E_p >= 2 part of manuscript Lemma 2 for p² <= M, given the already
available minimality/allocations/selected p-valuation/product budget.
-/
namespace Erdos708.SmallPrimeMultiplicity
open Finset Erdos708.ForcedReplacement Erdos708.MinAllocatedFactor

theorem exponent_at_least_two_of_minimal_failure
    (s M D E p k : ℕ) (hp : p.Prime) (hE : 0 < E)
    (hsmall : p * p ≤ M)
    (B : Finset ℕ) (hne : B.Nonempty)
    (hcount : B.card = 2*k+1)
    (hBI : B ⊆ Ioc s (s+M))
    (allocated : ℕ → ℕ)
    (hallocpos : ∀ y ∈ B, 0 < allocated y)
    (halloc : ∀ y ∈ B, allocated y ∣ y)
    (hD : D ∣ p * ∏ y ∈ B, allocated y)
    (hbudget : p * (∏ y ∈ B, allocated y) ≤ M^(k+1))
    (hfail : ∀ C : Finset ℕ, C ⊆ Ioc s (s+M) →
      C.card ≤ B.card → ¬ D ∣ ∏ y ∈ C, y)
    (hexact : (∑ y ∈ B, y.factorization p) = E-1) :
    2 ≤ E := by
  obtain ⟨b,hb,hmin,hpower⟩ :=
    exists_min_allocated_factor B allocated hne
  have hd : 0 < allocated b := hallocpos b hb
  have hpow : p * allocated b ^ (2*k+1) ≤ M^(k+1) := by
    calc
      p * allocated b ^ (2*k+1) = p * allocated b ^ B.card := by rw [hcount]
      _ ≤ p * ∏ y ∈ B, allocated y := Nat.mul_le_mul_left p hpower
      _ ≤ M^(k+1) := hbudget
  have hforced : M < (p * allocated b) * E :=
    forced_integer_product_bound s M D E p b hp hE B hBI hb allocated
      hd halloc hD hfail hexact
  exact multiplicity_at_least_two p (allocated b) M E k
    hp.pos hsmall hpow (by simpa [Nat.mul_assoc] using hforced)

#print axioms exponent_at_least_two_of_minimal_failure
end Erdos708.SmallPrimeMultiplicity

/-! ## Small Prime Source -/

/-!
Discharging the abstract source-product budget from an actual bounded
source set A and a divisor of its product.
-/
namespace Erdos708.SmallPrimeSource
open Finset Erdos708.SmallPrimeMultiplicity

theorem source_product_le_power
    (A : Finset ℕ) (M : ℕ)
    (hA : ∀ a ∈ A, a ≤ M) :
    (∏ a ∈ A, a) ≤ M ^ A.card := by
  classical
  induction A using Finset.induction_on with
  | empty => simp
  | @insert a A ha ih =>
      have haM : a ≤ M := hA a (by simp)
      have ht : ∀ x ∈ A, x ≤ M := by
        intro x hx
        exact hA x (by simp [hx])
      have hr := ih ht
      rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ]
      simpa only [Nat.mul_comm] using Nat.mul_le_mul haM hr

theorem small_prime_exponent_from_source
    (A B : Finset ℕ) (s M D E p k : ℕ)
    (hp : p.Prime) (hE : 0 < E) (hsmall : p*p ≤ M)
    (hA : ∀ a ∈ A, 2 ≤ a ∧ a ≤ M)
    (hAcard : A.card = k + 1)
    (hDdiv : D ∣ ∏ a ∈ A, a)
    (hne : B.Nonempty) (hBcard : B.card = 2*k+1)
    (hBI : B ⊆ Ioc s (s+M))
    (allocated : ℕ → ℕ)
    (hallocpos : ∀ y ∈ B, 0 < allocated y)
    (halloc : ∀ y ∈ B, allocated y ∣ y)
    (hfact : D = p * ∏ y ∈ B, allocated y)
    (hfail : ∀ C : Finset ℕ, C ⊆ Ioc s (s+M) →
      C.card ≤ B.card → ¬ D ∣ ∏ y ∈ C, y)
    (hexact : (∑ y ∈ B, y.factorization p) = E-1) :
    2 ≤ E := by
  have haPos : 0 < ∏ a ∈ A, a :=
    Finset.prod_pos (fun a ha => by
      have h := hA a ha
      omega)
  have hDle : D ≤ ∏ a ∈ A, a :=
    Nat.le_of_dvd haPos hDdiv
  have hprodBound : (∏ a ∈ A, a) ≤ M^(k+1) := by
    simpa only [hAcard] using
      (source_product_le_power A M (fun a ha => (hA a ha).2))
  have hbudget : p * (∏ y ∈ B, allocated y) ≤ M^(k+1) := by
    calc
      p * (∏ y ∈ B, allocated y) = D := hfact.symm
      _ ≤ ∏ a ∈ A, a := hDle
      _ ≤ M^(k+1) := hprodBound
  have hcoverDiv : D ∣ p * (∏ y ∈ B, allocated y) := by
    rw [← hfact]
  exact exponent_at_least_two_of_minimal_failure
    s M D E p k hp hE hsmall B hne hBcard hBI
    allocated hallocpos halloc hcoverDiv hbudget hfail hexact

#print axioms source_product_le_power
#print axioms small_prime_exponent_from_source
end Erdos708.SmallPrimeSource

/-! ## Quantitative From Minimal -/

/-!
The entire *integer quantitative* minimal-divisor multiplicity bound,
with factor allocations, exact selected size and selected p-adic
valuation all constructed rather than hypothesized.

Only the existence of a D/p-cover and nonexistence of a D-cover
for the m=2n-1 budget are assumed; divisor-minimality supplies the
former in the global counterexample argument.

No assumption p² ≤ M is needed for the quantitative inequality.
-/
namespace Erdos708.QuantitativeFromMinimal
open Finset Erdos708.FactorAllocation Erdos708.SelectedValuation
open Erdos708.MinAllocatedFactor Erdos708.MinimalSizeFromSource
open Erdos708.SmallPrimeSource Erdos708.QuantitativeMultiplicity
open Erdos708.ForcedReplacement

theorem integer_exponent_bound_of_minimal_failure
    (A B : Finset ℕ) (M start D p k : ℕ)
    (hp : p.Prime)
    (hA : ∀ a ∈ A, 2 ≤ a ∧ a ≤ M)
    (hAcard : A.card = k+1)
    (hDdiv : D ∣ ∏ a ∈ A, a)
    (hPdiv : p ∣ D)
    (hBI : B ⊆ Ioc start (start+M))
    (hBcard : B.card ≤ 2*k+1)
    (hTcover : D/p ∣ ∏ b ∈ B, b)
    (hFailure : ∀ C : Finset ℕ, C ⊆ Ioc start (start+M) →
      C.card ≤ 2*k+1 → ¬D ∣ ∏ c ∈ C, c) :
    M^k < (p*p)^k * (D.factorization p)^(2*k+1) := by
  have hprodApos : 0 < ∏ a ∈ A, a := by
    apply Finset.prod_pos
    intro a ha
    have h := hA a ha
    omega
  have hDpos : 0 < D := by
    by_contra h
    have hz : D = 0 := by omega
    subst D
    have hzero : (∏ a ∈ A, a) = 0 := by simpa using hDdiv
    omega
  have hTpPos : 0 < D/p :=
    Nat.div_pos (Nat.le_of_dvd hDpos hPdiv) hp.pos
  have hDfact : D = p*(D/p) := by
    calc
      D = (D/p)*p := (Nat.div_mul_cancel hPdiv).symm
      _ = p*(D/p) := Nat.mul_comm _ _
  have hEp : 0 < D.factorization p := by
    have hpPow : p^1 ∣ D := by simpa using hPdiv
    exact (hp.pow_dvd_iff_le_factorization hDpos.ne').mp hpPow
  have hBexact : B.card = 2*k+1 :=
    divisor_cover_has_exact_size A B M start D p (2*k+1)
      hp hA hDdiv hPdiv hBI hBcard hTcover hFailure
  have hBnonempty : B.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨w,hw⟩ := hBnonempty
  have hMpos : 0 < M := by
    have hbI := Finset.mem_Ioc.mp (hBI hw)
    omega
  have hBpos : ∀ b ∈ B, 0 < b := by
    intro b hb
    have h := Finset.mem_Ioc.mp (hBI hb)
    omega
  obtain ⟨allocated,halloc,hprod⟩ :=
    allocate_divisor_to_sites B (D/p) hTpPos hTcover
  have hallocpos : ∀ b ∈ B, 0 < allocated b := by
    intro b hb
    exact (halloc b hb).1
  have hallocDvd : ∀ b ∈ B, allocated b ∣ b := by
    intro b hb
    exact (halloc b hb).2
  have hfact : D = p * ∏ b ∈ B, allocated b := by
    rw [hprod]
    exact hDfact
  have hBadB : ¬D ∣ ∏ b ∈ B, b :=
    hFailure B hBI (by omega)
  have hexact : (∑ b ∈ B, b.factorization p) =
      D.factorization p - 1 :=
    exact_prime_deficit B p D hp allocated hBpos
      hallocpos hallocDvd hfact hBadB
  have hFailureB : ∀ C : Finset ℕ, C ⊆ Ioc start (start+M) →
      C.card ≤ B.card → ¬D ∣ ∏ c ∈ C, c := by
    intro C hc hcard
    apply hFailure C hc
    omega
  obtain ⟨b,hb,hmin,hpower⟩ :=
    exists_min_allocated_factor B allocated ⟨w,hw⟩
  have hSourceBound : (∏ a ∈ A, a) ≤ M^(k+1) := by
    simpa only [hAcard] using source_product_le_power A M
      (fun a ha => (hA a ha).2)
  have hDle : D ≤ ∏ a ∈ A, a :=
    Nat.le_of_dvd hprodApos hDdiv
  have hbudget : p*allocated b^(2*k+1) ≤ M^(k+1) := by
    calc
      p*allocated b^(2*k+1) = p*allocated b^B.card := by rw [hBexact]
      _ ≤ p*(∏ x ∈ B, allocated x) := Nat.mul_le_mul_left p hpower
      _ = D := hfact.symm
      _ ≤ ∏ a ∈ A, a := hDle
      _ ≤ M^(k+1) := hSourceBound
  have hforce : M < (p*allocated b)*(D.factorization p) :=
    forced_integer_product_bound start M D (D.factorization p) p b
      hp hEp B hBI hb allocated (hallocpos b hb)
      hallocDvd (by rw [←hfact]) hFailureB hexact
  exact multiplicity_power_bound M p (allocated b)
    (D.factorization p) k hMpos hbudget (by simpa [Nat.mul_assoc] using hforce)

#print axioms integer_exponent_bound_of_minimal_failure
end Erdos708.QuantitativeFromMinimal

/-! ## Minimal Small Prime -/

/-!
Fully connected integer Lemma-2 fragment:
E_p >= 2 for p^2 <= M in a divisor-minimal failed cover.

Unlike SmallPrimeSource, there is NO axiom/hypothesis asserting that the
chosen sites have p-valuation E_p - 1: this exact valuation is derived
from D=p*product(allocated), the sitewise allocation, and the failure
of a covering for D.
-/
namespace Erdos708.MinimalSmallPrime
open Finset Erdos708.SmallPrimeSource Erdos708.SelectedValuation

theorem exponent_ge_two_from_failed_divisor
    (A B : Finset ℕ) (s M D p k : ℕ)
    (hp : p.Prime) (hsmall : p*p ≤ M)
    (hA : ∀ a ∈ A, 2 ≤ a ∧ a ≤ M)
    (hAcard : A.card = k + 1)
    (hDdiv : D ∣ ∏ a ∈ A, a)
    (hne : B.Nonempty) (hBcard : B.card = 2*k+1)
    (hBI : B ⊆ Ioc s (s+M))
    (allocated : ℕ → ℕ)
    (hallocpos : ∀ y ∈ B, 0 < allocated y)
    (halloc : ∀ y ∈ B, allocated y ∣ y)
    (hfact : D = p * ∏ y ∈ B, allocated y)
    (hfail : ∀ C : Finset ℕ, C ⊆ Ioc s (s+M) →
      C.card ≤ B.card → ¬ D ∣ ∏ y ∈ C, y) :
    2 ≤ D.factorization p := by
  have hBpos : ∀ y ∈ B, 0 < y := by
    intro y hy
    have h := mem_Ioc.mp (hBI hy)
    omega
  have hTpos : 0 < ∏ y ∈ B, allocated y :=
    Finset.prod_pos hallocpos
  have hDpos : 0 < D := by
    rw [hfact]
    exact Nat.mul_pos hp.pos hTpos
  have hpDiv : p ∣ D := by
    rw [hfact]
    exact ⟨∏ y ∈ B, allocated y, rfl⟩
  have hEp : 0 < D.factorization p := by
    have hpPow : p^1 ∣ D := by simpa using hpDiv
    exact (hp.pow_dvd_iff_le_factorization (Nat.ne_of_gt hDpos)).mp hpPow
  have hbadB : ¬ D ∣ ∏ y ∈ B, y :=
    hfail B hBI (le_refl _)
  have hexact :
      (∑ y ∈ B, y.factorization p) = D.factorization p - 1 :=
    exact_prime_deficit B p D hp allocated hBpos hallocpos
      halloc hfact hbadB
  exact small_prime_exponent_from_source A B s M D
    (D.factorization p) p k hp hEp hsmall hA hAcard hDdiv
    hne hBcard hBI allocated hallocpos halloc hfact hfail hexact

#print axioms exponent_ge_two_from_failed_divisor
end Erdos708.MinimalSmallPrime

/-! ## Small Prime Integrated -/

/-!
Strong integer fragment of minimal-divisor Lemma 2. No factor allocation
exists in the hypothesis: it is constructed by gcd from divisibility
of D/p by the selected product, and the exact p-deficit is deduced
automatically from failure to cover D.

The only retained cover hypothesis is the existence of a selected
cover for D/p of exactly 2n-1 sites; proving that count from minimality
is a separate step.
-/
namespace Erdos708.SmallPrimeIntegrated
open Finset Erdos708.FactorAllocation Erdos708.MinimalSmallPrime

theorem small_prime_multiplicity_of_cover
    (A B : Finset ℕ) (s M D p k : ℕ)
    (hp : p.Prime) (hsmall : p*p ≤ M)
    (hA : ∀ a ∈ A, 2 ≤ a ∧ a ≤ M)
    (hAcard : A.card = k + 1)
    (hDdiv : D ∣ ∏ a ∈ A, a)
    (hBnonempty : B.Nonempty)
    (hBcard : B.card = 2*k+1)
    (hBI : B ⊆ Ioc s (s+M))
    (hPdiv : p ∣ D)
    (hTcover : D / p ∣ ∏ b ∈ B, b)
    (hfailure : ∀ C : Finset ℕ, C ⊆ Ioc s (s+M) →
      C.card ≤ B.card → ¬ D ∣ ∏ b ∈ C, b) :
    2 ≤ D.factorization p := by
  have hApos : 0 < ∏ a ∈ A, a := by
    apply Finset.prod_pos
    intro a ha
    have h := hA a ha
    omega
  have hDpositive : 0 < D := by
    by_contra hz
    have hzero : D = 0 := by omega
    subst D
    have hproduct0 : (∏ a ∈ A, a) = 0 := by simpa using hDdiv
    omega
  have hTpos : 0 < D / p :=
    Nat.div_pos (Nat.le_of_dvd hDpositive hPdiv) hp.pos
  obtain ⟨allocated,halloc,hprod⟩ :=
    allocate_divisor_to_sites B (D/p) hTpos hTcover
  have hallocpos : ∀ b ∈ B, 0 < allocated b := by
    intro b hb
    exact (halloc b hb).1
  have halloc_dvd : ∀ b ∈ B, allocated b ∣ b := by
    intro b hb
    exact (halloc b hb).2
  have hDfact : D = p*(D/p) := by
    calc
      D = (D/p)*p := (Nat.div_mul_cancel hPdiv).symm
      _ = p*(D/p) := Nat.mul_comm _ _
  have hfact : D = p * ∏ b ∈ B, allocated b := by
    rw [hprod]
    exact hDfact
  exact exponent_ge_two_from_failed_divisor
    A B s M D p k hp hsmall hA hAcard hDdiv
    hBnonempty hBcard hBI allocated hallocpos halloc_dvd
    hfact hfailure

#print axioms small_prime_multiplicity_of_cover
end Erdos708.SmallPrimeIntegrated

/-! ## Small Prime Final -/

/-!
Complete conditional Lemma 2 (weak integer form) from a minimal
D-failure plus a D/p-cover of cardinality <= 2n-1.  The hypotheses
do NOT include:
* an allocated factorization of D/p,
* the exact p-valuation of the selected B,
* B.card = 2n-1,
* forcing of every pd-multiple,
* a logarithmic inequality,
* a separate target capacity certificate.

Every one of these intermediate properties is now derived in Lean.
The only remaining existence input is the D/p-cover itself, which
the global strong induction on a divisor-minimal counterexample supplies.
-/
namespace Erdos708.SmallPrimeFinal
open Finset Erdos708.SmallPrimeIntegrated Erdos708.MinimalSizeFromSource

theorem forced_small_prime_multiplicity
    (A B : Finset ℕ) (M start D p k : ℕ)
    (hp : p.Prime) (hsmall : p*p ≤ M)
    (hA : ∀ a ∈ A, 2 ≤ a ∧ a ≤ M)
    (hAcard : A.card = k+1)
    (hDdiv : D ∣ ∏ a ∈ A, a)
    (hPdiv : p ∣ D)
    (hBI : B ⊆ Ioc start (start+M))
    (hBcard : B.card ≤ 2*k+1)
    (hTcover : D/p ∣ ∏ b ∈ B, b)
    (hFailure : ∀ C : Finset ℕ, C ⊆ Ioc start (start+M) →
      C.card ≤ 2*k+1 → ¬D ∣ ∏ c ∈ C, c) :
    2 ≤ D.factorization p := by
  have hBexact : B.card = 2*k+1 :=
    divisor_cover_has_exact_size A B M start D p (2*k+1)
      hp hA hDdiv hPdiv hBI hBcard hTcover hFailure
  have hBpositive : B.Nonempty := Finset.card_pos.mp (by omega)
  have hFailureB : ∀ C : Finset ℕ, C ⊆ Ioc start (start+M) →
      C.card ≤ B.card → ¬D ∣ ∏ c ∈ C, c := by
    intro C hCI hc
    apply hFailure C hCI
    omega
  exact small_prime_multiplicity_of_cover
    A B start M D p k hp hsmall hA hAcard hDdiv
    hBpositive hBexact hBI hPdiv hTcover hFailureB

#print axioms forced_small_prime_multiplicity
end Erdos708.SmallPrimeFinal

/-! ## Minimal Prime Lemma -/

/-!
Minimal-divisor Lemma 2 in its actual proof-application shape.
A divisor-minimal D which cannot be covered in m=2n-1 sites
must have every prime p with p*p <= M occurring at least twice.

No selected D/p-cover is passed as an extra hypothesis: it is obtained
from minimality because D/p is a strictly smaller divisor of D.
All allocations, p-adic exactness, full interval capacity, forced
multiples and the exact size m are derived by the supporting modules.
-/
namespace Erdos708.MinimalPrimeLemma
open Finset Erdos708.SmallPrimeFinal

def CoveredBy (m T : ℕ) (I : Finset ℕ) : Prop :=
  ∃ B : Finset ℕ, B ⊆ I ∧ B.card ≤ m ∧ T ∣ ∏ b ∈ B, b

theorem small_prime_multiplicity_of_minimal_failure
    (A : Finset ℕ) (M start D p k : ℕ)
    (hp : p.Prime) (hsmall : p*p ≤ M)
    (hA : ∀ a ∈ A, 2 ≤ a ∧ a ≤ M)
    (hAcard : A.card = k+1)
    (hDdiv : D ∣ ∏ a ∈ A, a)
    (hPdiv : p ∣ D)
    (hbad : ¬ CoveredBy (2*k+1) D (Ioc start (start+M)))
    (hminimal : ∀ u : ℕ, u < D → u ∣ D →
      CoveredBy (2*k+1) u (Ioc start (start+M))) :
    2 ≤ D.factorization p := by
  have hAprod : 0 < ∏ a ∈ A, a := by
    apply Finset.prod_pos
    intro a ha
    have h := hA a ha
    omega
  have hDpos : 0 < D := by
    by_contra hz
    have hzero : D = 0 := by omega
    subst D
    have he : (∏ a ∈ A, a) = 0 := by simpa using hDdiv
    omega
  have hlt : D/p < D := Nat.div_lt_self hDpos hp.one_lt
  have hDpDiv : D/p ∣ D := by
    refine ⟨p, ?_⟩
    exact (Nat.div_mul_cancel hPdiv).symm
  obtain ⟨B,hBsub,hBcard,hBcover⟩ := hminimal (D/p) hlt hDpDiv
  have hfailing : ∀ C : Finset ℕ, C ⊆ Ioc start (start+M) →
      C.card ≤ 2*k+1 → ¬D ∣ ∏ c ∈ C, c := by
    intro C hc hcard hd
    exact hbad ⟨C,hc,hcard,hd⟩
  exact forced_small_prime_multiplicity A B M start D p k hp hsmall
    hA hAcard hDdiv hPdiv hBsub hBcard hBcover hfailing

#print axioms small_prime_multiplicity_of_minimal_failure
end Erdos708.MinimalPrimeLemma

/-! ## Minimal Prime Power Bound -/

/-!
Quantitative arithmetic replacement for manuscript Lemma 2, in the
minimal-divisor application form.

For every prime p dividing a divisor-minimal uncovered D, the whole
integer power bound is a theorem:
    M^k < (p*p)^k * (v_p(D))^(2*k+1)
where the source cardinality is k+1 and the covering budget is 2k+1.

There is NO assumption of a chosen D/p-cover, allocations, full
interval supply, saturated cover size, or exact p-deficit: these all
follow from minimality and the supporting lemmas.

This is the multiplicity step in the reduction.
-/
namespace Erdos708.MinimalPrimePowerBound
open Finset Erdos708.MinimalPrimeLemma Erdos708.QuantitativeFromMinimal

theorem prime_exponent_power_bound_of_minimal_failure
    (A : Finset ℕ) (M start D p k : ℕ)
    (hp : p.Prime)
    (hA : ∀ a ∈ A, 2 ≤ a ∧ a ≤ M)
    (hAcard : A.card = k+1)
    (hDdiv : D ∣ ∏ a ∈ A, a)
    (hPdiv : p ∣ D)
    (hbad : ¬ CoveredBy (2*k+1) D (Ioc start (start+M)))
    (hminimal : ∀ u : ℕ, u < D → u ∣ D →
      CoveredBy (2*k+1) u (Ioc start (start+M))) :
    M^k < (p*p)^k * (D.factorization p)^(2*k+1) := by
  have hApositive : 0 < ∏ a ∈ A, a := by
    apply Finset.prod_pos
    intro a ha
    have h := hA a ha
    omega
  have hDpositive : 0 < D := by
    by_contra hz
    have hzero : D = 0 := by omega
    subst D
    have hzeroProd : (∏ a ∈ A, a) = 0 := by simpa using hDdiv
    omega
  have hless : D/p < D := Nat.div_lt_self hDpositive hp.one_lt
  have hdvd : D/p ∣ D := by
    refine ⟨p, ?_⟩
    exact (Nat.div_mul_cancel hPdiv).symm
  obtain ⟨B,hBI,hBcard,hTCover⟩ := hminimal (D/p) hless hdvd
  have hfailure : ∀ C : Finset ℕ, C ⊆ Ioc start (start+M) →
      C.card ≤ 2*k+1 → ¬D ∣ ∏ c ∈ C, c := by
    intro C hc hcsize hd
    exact hbad ⟨C,hc,hcsize,hd⟩
  exact integer_exponent_bound_of_minimal_failure A B M start D p k
    hp hA hAcard hDdiv hPdiv hBI hBcard hTCover hfailure

#print axioms prime_exponent_power_bound_of_minimal_failure
end Erdos708.MinimalPrimePowerBound

/-! ## Minimal List Power -/

/-! Transfer the integer multiplicity estimate to the List formulation
used in NarrowBuild. The cardinality bound is exact in both directions. -/
namespace Erdos708.IntegralBound
open Finset Erdos708.MinimalPrimeLemma Erdos708.MinimalPrimePowerBound

theorem list_product_eq (xs : List ℕ) (nd : xs.Nodup) :
    (∏ x ∈ xs.toFinset, x) = product xs := by
  rw [List.prod_toFinset (fun x : ℕ => x) nd]
  suffices eq : xs.prod = product xs by simpa using eq
  clear nd
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.prod_cons, product, ih]

/-- The < 2n bound for an ordered distinct sublist is equivalent to
the Finset budget ≤ 2(n−1)+1 whenever n is positive. -/
theorem list_finset_cover_iff (n M start T : ℕ) (hn : 0 < n) :
    Covered n T (List.range' (start+1) M) ↔
      CoveredBy (2*(n-1)+1) T (Ioc start (start+M)) := by
  let I := List.range' (start+1) M
  have site (x : ℕ) : x ∈ I ↔ x ∈ Ioc start (start+M) := by
    rw [show I = _ from rfl, List.mem_range'_1, Finset.mem_Ioc]
    omega
  constructor
  · rintro ⟨B,sub,nd,size,dvd⟩
    refine ⟨B.toFinset, ?_, ?_, ?_⟩
    · intro x hx
      exact (site x).mp (sub.subset (List.mem_toFinset.mp hx))
    · rw [List.toFinset_card_of_nodup nd]
      omega
    · rwa [list_product_eq B nd]
  · rintro ⟨C,sub,size,dvd⟩
    let B := I.filter (fun x => decide (x ∈ C))
    have hB : B.Sublist I := List.filter_sublist
    have nd := hB.nodup (List.nodup_range' 1)
    have eq : B.toFinset = C := by
      ext x
      simp only [B, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
      exact ⟨And.right, fun hx => ⟨(site x).mpr (sub hx), hx⟩⟩
    refine ⟨B,hB,nd,?_,?_⟩
    · rw [← List.toFinset_card_of_nodup nd, eq]
      omega
    · rwa [← list_product_eq B nd, eq]

/-- The prime power estimate from an actual minimal failure, with
E = v_p(T) and k = |A|−1. No choice of cover or allocation is assumed. -/
theorem list_prime_power (A : List Nat) (M start T p : Nat) (nd : A.Nodup)
    (hn : 11 ≤ A.length) (bound : ∀ a ∈ A, 2 ≤ a ∧ a ≤ M)
    (hd : T ∣ product A)
    (mini : ∀ u : Nat, u < T → u ∣ T → Covered A.length u (List.range' (start+1) M))
    (bad : ¬ Covered A.length T (List.range' (start+1) M))
    (hp : p.Prime) (ht : p ∣ T) :
    M^(A.length-1) < (p*p)^(A.length-1) * (T.factorization p)^(2*(A.length-1)+1) := by
  have move := fun u => list_finset_cover_iff A.length M start u (by omega)
  refine prime_exponent_power_bound_of_minimal_failure A.toFinset M start T p
    (A.length-1) hp (fun a ha => bound a (List.mem_toFinset.mp ha)) ?_ ?_ ht
    (fun cover => bad ((move T).mpr cover)) (fun u hu du => (move u).mp (mini u hu du))
  · rw [List.toFinset_card_of_nodup nd]
    omega
  · rwa [list_product_eq A nd]

#print axioms list_finset_cover_iff
#print axioms list_prime_power
end Erdos708.IntegralBound
