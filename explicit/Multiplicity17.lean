import RootEnds
import Prime17

/-!
# Multiplicities in a least counterexample to the 1/17 bound

The exponential estimate uses only natural-number powers.
A factor of two is absorbed by nine powers of 625/576.
-/
namespace Erdos708.IntegralBound.Root

open Finset

variable {n M s T : ℕ} {A : Finset ℕ} {b : ℕ → ℕ} {z : ℕ → ℝ} {D : ℤ} {u : ℕ → ℕ}

/-- At most one new binary digit is needed per block of 54 inputs. -/
private theorem dyadic_cubic (hn : 290 ≤ n) :
    ∃ k : ℕ, (2*n^3)^2 ≤ 2^k ∧ 9*k ≤ 2*n-2 := by
  let j := (n-290)/54
  have h : n ≤ 2^(9+j) := by
    rw [pow_add]
    have gt := Nat.lt_two_pow_self (n := j)
    dsimp [j] at *
    omega
  refine ⟨(1+(9+j)*3)*2,?_,?_⟩
  · rw [pow_mul, pow_add 2 1, pow_one, pow_mul]
    exact Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left h 3)) 2
  · unfold j
    omega

private theorem dyadic_quintic {δ : ℕ} (hδ : 2 ≤ δ) (fail : (17*δ)^2 < n) :
    ∃ k : ℕ, ((2*n)^5)^(δ+1) ≤ 2^k ∧ 9*k ≤ 2*n-δ-1 := by
  let t := n.sqrt
  have h : 17*δ ≤ t := Nat.le_sqrt.mpr (by rw [← sq]; exact fail.le)
  have low : 34 ≤ t := by omega
  have fit : t*t ≤ n := Nat.sqrt_le n
  let j := (t-34)/6
  have bin : t+1 ≤ 2^(6+j) := by
    rw [pow_add]
    have gt := Nat.lt_two_pow_self (n := j)
    dsimp only [j] at *
    omega
  have v : n ≤ 2^((6+j)*2) := by
    rw [pow_mul,sq]
    exact (Nat.lt_succ_sqrt n).le.trans (Nat.mul_self_le_mul_self bin)
  refine ⟨(1+(6+j)*2)*5*(δ+1),?_,?_⟩
  · rw [pow_mul,pow_mul,pow_add 2 1,pow_one]
    exact Nat.pow_le_pow_left (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ v) 5) (δ+1)
  · have u : 3*(1+(6+j)*2) ≤ t+5 := by unfold j; omega
    have w : 17*(δ+1) ≤ t+17 := by omega
    have upper := Nat.mul_le_mul u w
    have a : 9*((1+(6+j)*2)*5*(δ+1)) + δ+1 ≤ 2*n := by
      nlinarith [Nat.mul_le_mul_right t low, Nat.mul_le_mul_left 34 low]
    omega

private theorem absorb_twos {k m : ℕ} (h : 9*k ≤ m) :
    2^k * 576^m ≤ (625:ℕ)^m := by
  have hh : 2 * 576^9 ≤ (625:ℕ)^9 := by decide
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [pow_add,pow_add,← mul_assoc,pow_mul,pow_mul,← mul_pow]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left hh k) (Nat.pow_le_pow_left (by decide) l)

theorem Record.margin17 (r : Record 17 n A M s)
    (cubic : deficit n = 1 → M < 2*n^3) :
    1 < g n ∧ M^(deficit n + 1) * 576^(g n-1) ≤ (625:ℕ)^(g n-1) := by
  have dp := deficit_pos n r.pos
  have big : 290 ≤ n := r.big
  have h : 17 * deficit n ≤ n.sqrt := Nat.le_sqrt.mpr (by rw [← sq]; exact r.fails.le)
  have h' : n.sqrt ≤ n := Nat.sqrt_le_self n
  have gpos : 1 < g n := by unfold deficit at h; omega
  have eq : g n = 2*n - deficit n := by
    have := g_lt_two_mul_unconditional n r.pos
    unfold deficit
    omega
  refine ⟨gpos,?_⟩
  have step : ∃ k : ℕ, M^(deficit n+1) ≤ 2^k ∧ 9*k ≤ g n - 1 := by
    by_cases one : deficit n = 1
    · obtain ⟨k,hk,fit⟩ := dyadic_cubic big
      rw [eq,one]
      exact ⟨k,(Nat.pow_le_pow_left (cubic one).le 2).trans hk,by omega⟩
    · obtain ⟨k,hk,fit⟩ := dyadic_quintic (by omega) r.fails
      rw [eq]
      exact ⟨k,(Nat.pow_le_pow_left (r.narrow (by decide)).le _).trans hk,fit⟩
  obtain ⟨k,hk,fit⟩ := step
  exact (Nat.mul_le_mul_right _ hk).trans (absorb_twos fit)

/-- Integer form of the first assertion of Lemma 1. -/
theorem Demand.multiplicity17 (d : Demand A M s (g n) T) (r : Record 17 n A M s)
    (cubic : deficit n = 1 → M < 2*n^3) (p : ℕ) (hp : p ∈ T.primeFactors) :
    576 * M < 625 * (p*T.factorization p)^2 := by
  obtain ⟨gm,margin⟩ := r.margin17 cubic
  let m := g n-1
  let w := p*T.factorization p
  have pos := r.pos
  have mp := (r.bound M r.top).1
  have v := Nat.pow_lt_pow_left (d.power r gm p hp) (show 2 ≠ 0 by decide)
  rw [mul_pow,← pow_mul,← pow_mul,← pow_mul] at v
  have window : M^m < (w^2)^m * M^(deficit n+1) := by
    apply (mul_lt_mul_iff_left₀ (pow_pos (by omega : 0 < M) m)).mp
    have eq : m+(deficit n+1) = n*2 := by
      have := g_lt_two_mul_unconditional n pos
      unfold deficit m
      omega
    rw [← pow_add,← pow_mul,mul_assoc,mul_comm (M^(deficit n+1)),← pow_add,eq,
      ← two_mul,mul_comm 2 m]
    exact v
  by_contra! bad
  have u : 625^m * (w^2)^m ≤ 576^m * M^m := by
    rw [← mul_pow,← mul_pow]
    exact Nat.pow_le_pow_left bad _
  have strict := Nat.mul_lt_mul_of_pos_left window (pow_pos (by decide : 0 < 625) m)
  apply strict.not_ge
  calc
    _ = (625^m * (w^2)^m) * M^(deficit n+1) := by ring
    _ ≤ (576^m * M^m) * M^(deficit n+1) := Nat.mul_le_mul_right _ u
    _ = (M^(deficit n+1)*576^m)*M^m := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ margin

/-- The exact coefficient 0.96 for every prime in the minimal divisor. -/
theorem Data.multiplicity17 (a : Data n A M s T b z D u) (r : Record 17 n A M s)
    (cubic : deficit n = 1 → M < 2*n^3) (p : ℕ) (hp : p ∈ T.primeFactors) :
    (24/25:ℝ) * Real.sqrt M < (p:ℝ)*T.factorization p := by
  have e : 576*(M:ℝ) < 625*((p:ℝ)*T.factorization p)^2 := by
    exact_mod_cast a.demand.multiplicity17 r cubic p hp
  apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  linarith


/-- The set A' in Sections 3 and 6, excluding inputs with a singleton
prime in their assigned divisor. -/
def nonSingleton (A : Finset ℕ) (T : ℕ) (b : ℕ → ℕ) : Finset ℕ :=
  A.filter fun i => ∀ p ∈ T.primeFactors, p ∣ b i → T.factorization p ≠ 1

theorem Data.singleton_unique (a : Data n A M s T b z D u) (r : Record 17 n A M s)
    {p : ℕ} (hp : p ∈ T.primeFactors) (ep : T.factorization p = 1)
    {x y : ℕ} (hx : x ∈ A) (hy : y ∈ A) (dx : p ∣ b x) (dy : p ∣ b y) :
    x = y := by
  by_contra ne
  have pos (i) (hi : i ∈ A) := Nat.pos_of_dvd_of_pos (a.alloc.divides i hi)
    ((show 0 < 2 by decide).trans_le (r.bound i hi).1)
  have pp := Nat.prime_of_mem_primeFactors hp
  have one (i) (hi : i ∈ A) (d : p ∣ b i) : 1 ≤ (b i).factorization p := by
    rwa [← pp.pow_dvd_iff_le_factorization (pos i hi).ne', pow_one]
  have x1 := one x hx dx
  have y1 := one y hy dy
  rw [← a.alloc.total, Nat.factorization_prod (fun i h => (pos i h).ne'),
    Finsupp.finsetSum_apply] at ep
  have sub : ({x,y} : Finset ℕ) ⊆ A := insert_subset hx (singleton_subset_iff.mpr hy)
  have l := sum_le_sum_of_subset (f := fun i => (b i).factorization p) sub
  rw [sum_pair ne] at l
  change (∑ i ∈ A, (b i).factorization p) = 1 at ep
  rw [ep] at l
  omega

/-- The number of inputs outside A' is at most the number of primes in
(B,2n] provided singleton primes exceed B. -/
theorem Data.nonSingleton_count (a : Data n A M s T b z D u) (r : Record 17 n A M s)
    {B : ℕ} (hB : B ≤ 2*n)
    (avoid : ∀ p ∈ T.primeFactors, T.factorization p = 1 → B < p) :
    n + Nat.primeCounting B ≤ (nonSingleton A T b).card + Nat.primeCounting (2*n) := by
  let U := A \ nonSingleton A T b
  have witness : ∀ x ∈ U, ∃ p ∈ T.primeFactors, p ∣ b x ∧ T.factorization p = 1 := by
    intro x hx
    obtain ⟨hx,h⟩ := mem_sdiff.mp hx
    by_contra! bad
    exact h (mem_filter.mpr ⟨hx,bad⟩)
  choose! f hf div single using witness
  have card : U.card ≤ (Nat.primesLE (2*n) \ Nat.primesLE B).card := by
    apply card_le_card_of_injOn f
    · intro x hx
      exact mem_sdiff.mpr ⟨Nat.mem_primesLE.mpr
        ⟨a.private_le r (by decide) (f x) (hf x hx) (single x hx),
          Nat.prime_of_mem_primeFactors (hf x hx)⟩, fun h =>
            (avoid _ (hf x hx) (single x hx)).not_ge (Nat.mem_primesLE.mp h).1⟩
    · intro x hx y hy eq
      exact a.singleton_unique r (hf x hx) (single x hx) (mem_sdiff.mp hx).1
        (mem_sdiff.mp hy).1 (div x hx) (by rw [eq]; exact div y hy)
  have sub : Nat.primesLE B ⊆ Nat.primesLE (2*n) := by
    intro p hp
    obtain ⟨le,pr⟩ := Nat.mem_primesLE.mp hp
    exact Nat.mem_primesLE.mpr ⟨le.trans hB,pr⟩
  have c := card_le_card sub
  rw [Nat.primesLE_card_eq_primeCounting,Nat.primesLE_card_eq_primeCounting] at c
  have u : nonSingleton A T b ⊆ A := filter_subset _ _
  unfold U at card
  rw [card_sdiff_of_subset u, r.size, card_sdiff_of_subset sub,
    Nat.primesLE_card_eq_primeCounting,Nat.primesLE_card_eq_primeCounting] at card
  omega

/-- Section 6, with an arbitrary prime exclusion threshold B. -/
theorem Data.nonSingleton_lower (a : Data n A M s T b z D u) (r : Record 17 n A M s)
    (cubic : deficit n = 1 → M < 2*n^3) {B : ℕ}
    (hB : B ≤ 2*n) (fit : 625*B^2 ≤ 576*M) :
    n + Nat.primeCounting B ≤ (nonSingleton A T b).card + Nat.primeCounting (2*n) := by
  apply a.nonSingleton_count r hB
  intro p hp e
  have l := a.demand.multiplicity17 r cubic p hp
  rw [e,mul_one] at l
  by_contra! bad
  exact l.not_ge ((Nat.mul_le_mul_left 625 (Nat.pow_le_pow_left bad 2)).trans fit)

theorem Data.nonSingleton14 (a : Data n A M s T b z D u) (r : Record 17 n A M s)
    (cubic : deficit n = 1 → M < 2*n^3) (hm : 2304 ≤ M) :
    n - Nat.primeCounting (2*n) + 14 ≤ (nonSingleton A T b).card := by
  have hn : 290 ≤ n := r.big
  have h := a.nonSingleton_lower r cubic (B := 46) (by omega) (by norm_num; omega)
  have e : Nat.primeCounting 46 = 14 := by decide +kernel
  have c := Finite17.prime_quarter (2*n) (by omega)
  omega


theorem Data.nonSingleton15 (a : Data n A M s T b z D u) (r : Record 17 n A M s)
    (cubic : deficit n = 1 → M < 2*n^3) (hm : 2401 ≤ M) :
    n - Nat.primeCounting (2*n) + 15 ≤ (nonSingleton A T b).card := by
  have hn : 290 ≤ n := r.big
  have h := a.nonSingleton_lower r cubic (B := 47) (by omega) (by norm_num; omega)
  have e : Nat.primeCounting 47 = 15 := by decide +kernel
  have c := Finite17.prime_quarter (2*n) (by omega)
  omega

/-- Distinctness of the inputs bounds their product by a falling
factorial, normalized at a fixed cap N ≥ M. -/
private theorem distinct_bound (A : Finset ℕ) {N : ℕ} (hm : M ≤ N)
    (h : ∀ i ∈ A, i ≤ M) :
    N^A.card * (∏ i ∈ A, i) ≤ N.descFactorial A.card * M^A.card := by
  induction A using Finset.induction_on_min with
  | empty => simp
  | insert x S lt ih =>
    have fresh : x ∉ S := fun hx => (lt x hx).false
    have fit := h x (mem_insert_self _ _)
    have sub : ∀ i ∈ S, i ≤ M := fun i hi => h i (mem_insert_of_mem hi)
    have cnt := card_le_card (show S ⊆ Ioc x M from fun i hi =>
      mem_Ioc.mpr ⟨lt i hi,sub i hi⟩)
    rw [Nat.card_Ioc] at cnt
    have step : N*x ≤ (N-S.card)*M := by
      have plus : x+S.card ≤ M := by omega
      rw [Nat.sub_mul,Nat.le_sub_iff_add_le (Nat.mul_le_mul_right M (by omega))]
      nlinarith [Nat.mul_le_mul_left N plus,Nat.mul_le_mul_left S.card hm]
    rw [card_insert_of_notMem fresh,prod_insert fresh,Nat.descFactorial_succ,pow_succ,pow_succ]
    calc
      _ = (N*x)*(N^S.card*(∏ i ∈ S, i)) := by ring
      _ ≤ ((N-S.card)*M)*(N.descFactorial S.card * M^S.card) :=
        Nat.mul_le_mul step (ih sub)
      _ = _ := by ring

set_option maxRecDepth 4000 in
private theorem falling_bound (hn : 290 ≤ n) :
    95 * (9025:ℕ).descFactorial n ≤ 9025^n := by
  induction n,hn using Nat.le_induction with
  | base => decide +kernel
  | succ n _ ih =>
    rw [Nat.descFactorial_succ,mul_left_comm,pow_succ']
    exact Nat.mul_le_mul (Nat.sub_le _ _) ih

theorem Record.product95 (r : Record 17 n A M s) (hm : M ≤ 95^2) :
    95 * (∏ i ∈ A, i) ≤ M^n := by
  have bound := distinct_bound A (show M ≤ 9025 from hm) (fun i hi => (r.bound i hi).2)
  rw [r.size] at bound
  have w := falling_bound (show 290 ≤ n from r.big)
  apply (Nat.mul_le_mul_left_iff (pow_pos (by decide : 0 < 9025) n)).mp
  calc
    _ = 95*(9025^n * (∏ i ∈ A, i)) := by ring
    _ ≤ 95*(Nat.descFactorial 9025 n * M^n) := Nat.mul_le_mul_left _ bound
    _ = 95*Nat.descFactorial 9025 n * M^n := by ring
    _ ≤ _ := Nat.mul_le_mul_right (M^n) w

open Erdos708.FactorAllocation Erdos708.SelectedValuation
open Erdos708.MinAllocatedFactor Erdos708.MinimalSizeFromSource
open Erdos708.SmallPrimeSource Erdos708.QuantitativeMultiplicity
open Erdos708.ForcedReplacement

/-- Keep the product of the distinct inputs and the factor p omitted
in the coarser power estimate. -/
theorem Demand.singleton_power (d : Demand A M s (g n) T) (r : Record 17 n A M s)
    (gm : 1 < g n) (p : ℕ) (hp : p ∈ T.primeFactors) (ep : T.factorization p = 1) :
    p * M^(g n-1) < p^(g n-1) * (∏ i ∈ A, i) := by
  obtain ⟨pp,dv,_⟩ := Nat.mem_primeFactors.mp hp
  obtain ⟨B,bi,cover,sz⟩ := d.minimal (T/p) (Nat.div_dvd_of_dvd dv)
    (Nat.div_lt_self d.pos pp.one_lt)
  have fail : ∀ C ⊆ Ioc s (s+M), C.card ≤ g n-1 → ¬ T ∣ ∏ i ∈ C, i := by
    intro C c l v
    have := d.lower C c v
    omega
  have card : B.card = g n-1 := divisor_cover_has_exact_size A B M s T p (g n-1)
    pp r.bound d.divides dv bi (by omega) cover fail
  have pos : 0 < T/p := Nat.div_pos (Nat.le_of_dvd d.pos dv) pp.pos
  obtain ⟨f,assign,total⟩ := allocate_divisor_to_sites B (T/p) pos cover
  have eq : T = p * ∏ i ∈ B, f i := by rw [total,Nat.mul_div_cancel' dv]
  have exactVal := exact_prime_deficit B p T pp f
    (fun i hi => (Nat.zero_le _).trans_lt (mem_Ioc.mp (bi hi)).1)
    (fun i hi => (assign i hi).1) (fun i hi => (assign i hi).2) eq (fail B bi card.le)
  obtain ⟨i,hi,_,low⟩ := exists_min_allocated_factor B f (card_pos.mp (by omega))
  have force := forced_integer_product_bound s M T (T.factorization p) p i pp
    (by omega) B bi hi f (assign i hi).1 (fun j hj => (assign j hj).2)
    (by rw [← eq]) (fun C c l => fail C c (l.trans card.le)) exactVal
  rw [ep,mul_one] at force
  rw [card] at low
  have budget : p*(f i)^(g n-1) ≤ ∏ j ∈ A, j := by
    have h := Nat.mul_le_mul_left p low
    rw [← eq] at h
    exact h.trans (Nat.le_of_dvd (prod_pos (fun j hj => (show 0 < 2 by decide).trans_le
      (r.bound j hj).1)) d.divides)
  have high := Nat.pow_lt_pow_left force (by omega : g n-1 ≠ 0)
  rw [mul_pow] at high
  refine (Nat.mul_lt_mul_of_pos_left high pp.pos).trans_le ?_
  rw [mul_left_comm]
  exact Nat.mul_le_mul_left _ budget

theorem Demand.large_radius (d : Demand A M s (g n) T) (r : Record 17 n A M s)
    (one : deficit n = 1) (p : ℕ) (hp : p ∈ T.primeFactors) (ep : T.factorization p = 1)
    (small : p ≤ M.sqrt) : 95^2 < M := by
  by_contra! hm
  have hn : 290 ≤ n := r.big
  have gn : g n = 2*n-1 := by unfold deficit at one; omega
  have power := d.singleton_power r (by omega) p hp ep
  have pp := Nat.prime_of_mem_primeFactors hp
  have fits : p^2 ≤ M := by rw [sq]; exact Nat.le_sqrt.mp small
  have pl : p ≤ 95 := le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (Nat.zero_le _) (fits.trans hm)
  apply power.not_ge
  calc
    _ = p * ((p^2)^(n-2) * (p * ∏ i ∈ A, i)) := by
      rw [← pow_mul, show g n-1 = 2*(n-2)+1+1 by omega, pow_succ,pow_succ]
      ring
    _ ≤ p * (M^(n-2) * M^n) := Nat.mul_le_mul_left _
      (Nat.mul_le_mul (Nat.pow_le_pow_left fits _) ((Nat.mul_le_mul_right _ pl).trans
        (r.product95 hm)))
    _ = _ := by rw [← pow_add,show n-2+n = g n-1 by omega]

theorem Data.nonSingleton23 (a : Data n A M s T b z D u) (r : Record 17 n A M s)
    (one : deficit n = 1) (cubic : M < 2*n^3)
    (singleton : ∃ p ∈ T.primeFactors, T.factorization p = 1 ∧ p ≤ M.sqrt) :
    n - Nat.primeCounting (2*n) + 23 ≤ (nonSingleton A T b).card := by
  obtain ⟨p,hp,e,l⟩ := singleton
  have hm := a.demand.large_radius r one p hp e l
  have hn : 290 ≤ n := r.big
  have h := a.nonSingleton_lower r (fun _ => cubic) (B := 85) (by omega) (by norm_num at *; omega)
  have e' : Nat.primeCounting 85 = 23 := by decide +kernel
  have c := Finite17.prime_quarter (2*n) (by omega)
  omega


/-- Every group of 290 inputs saves another factor of 95 as long
as their maximum is at most 95 squared. -/
private theorem falling_groups (k n : ℕ) (hn : 290*k ≤ n) :
    95^k * (9025:ℕ).descFactorial n ≤ 9025^n := by
  induction k generalizing n with
  | zero => simpa using Nat.descFactorial_le_pow 9025 n
  | succ k ih =>
    have a := ih (n-290) (by omega)
    have b := falling_bound (show 290 ≤ 290 by decide)
    have c := Nat.descFactorial_le (n-290) (Nat.sub_le 9025 290)
    rw [← Nat.descFactorial_mul_descFactorial (by omega : 290 ≤ n),pow_succ]
    calc
      _ = (95^k * (9025-290:ℕ).descFactorial (n-290)) *
          (95 * (9025:ℕ).descFactorial 290) := by ring
      _ ≤ 9025^(n-290) * 9025^290 :=
        Nat.mul_le_mul ((Nat.mul_le_mul_left _ c).trans a) b
      _ = _ := by rw [← pow_add, Nat.sub_add_cancel (by omega)]

theorem Record.product95_all (r : Record 17 n A M s) (hm : M ≤ 95^2) :
    95^(deficit n) * (∏ i ∈ A, i) ≤ M^n := by
  have bound := distinct_bound A (show M ≤ 9025 from hm) (fun i hi => (r.bound i hi).2)
  rw [r.size] at bound
  have cnt : 290*deficit n ≤ n := by
    by_cases one : deficit n = 1
    · rw [one,mul_one]
      exact r.big
    · have hi := deficit_pos n r.pos
      nlinarith [r.fails, Nat.mul_le_mul_right (deficit n) (by omega : 2 ≤ deficit n)]
  have w := falling_groups _ _ cnt
  apply (Nat.mul_le_mul_left_iff (pow_pos (by decide : 0 < 9025) n)).mp
  calc
    _ = 95^(deficit n)*(9025^n * (∏ i ∈ A, i)) := by ring
    _ ≤ 95^(deficit n)*(Nat.descFactorial 9025 n * M^n) := Nat.mul_le_mul_left _ bound
    _ = 95^(deficit n)*Nat.descFactorial 9025 n * M^n := by ring
    _ ≤ _ := Nat.mul_le_mul_right (M^n) w

/-- The radius conclusion of Lemma 1 for every value of the deficit. -/
theorem Demand.large_radius_all (d : Demand A M s (g n) T) (r : Record 17 n A M s)
    (p : ℕ) (hp : p ∈ T.primeFactors) (ep : T.factorization p = 1)
    (small : p ≤ M.sqrt) : 95^2 < M := by
  by_contra! hm
  have hn : 290 ≤ n := r.big
  have h : 17 * deficit n ≤ n.sqrt := Nat.le_sqrt.mpr (by rw [← sq]; exact r.fails.le)
  have h' : n.sqrt ≤ n := Nat.sqrt_le_self n
  have gn : g n + deficit n = 2*n := by
    have := g_lt_two_mul_unconditional n r.pos
    unfold deficit
    omega
  have power := d.singleton_power r (by omega) p hp ep
  have fits : p^2 ≤ M := by rw [sq]; exact Nat.le_sqrt.mp small
  have pl : p ≤ 95 := le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (Nat.zero_le _) (fits.trans hm)
  let k := n-deficit n-1
  have eq : g n-1 = 2*k+deficit n+1 := by unfold k; omega
  apply power.not_ge
  calc
    _ = p * ((p^2)^k * (p^(deficit n) * ∏ i ∈ A, i)) := by
      rw [← pow_mul,eq,pow_succ,pow_add]
      ring
    _ ≤ p * (M^k * M^n) := Nat.mul_le_mul_left _
      (Nat.mul_le_mul (Nat.pow_le_pow_left fits _)
        ((Nat.mul_le_mul_right _ (Nat.pow_le_pow_left pl _)).trans (r.product95_all hm)))
    _ = _ := by rw [← pow_add,show k+n = g n-1 by unfold k; omega]

end Erdos708.IntegralBound.Root
