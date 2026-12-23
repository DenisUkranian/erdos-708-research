import Std

/-! # Finite cases of the uniform saving

All arithmetic is integral. Values of the prime count and all searches are
checked by reduction in Lean's kernel. The endpoint of the prime count is
inclusive. The only input about primes outside the finite range is made
explicit in the envelope comparison theorem.
-/

namespace Finite17

private def trial (n d : Nat) : Nat → Bool
  | 0 => true
  | f+1 => n.blt (d*d) || (0 : Nat).blt (n%d) && trial n (d+1) f

private theorem trial_iff (n d f : Nat) :
    trial n d f = true ↔
    ∀ m, d ≤ m → m < d+f → m*m ≤ n → ¬m ∣ n := by
  induction f generalizing d with
  | zero =>
    simp only [trial, true_iff]
    intro m h hm
    omega
  | succ f ih =>
    rw [trial, Bool.or_eq_true, Bool.and_eq_true, Nat.blt_eq, Nat.blt_eq, ih]
    constructor
    · intro h m hd hmf hmn
      rcases h with h | ⟨h0,h⟩
      · have hle := Nat.mul_le_mul hd hd
        omega
      · by_cases he : m = d
        · subst m
          intro hm
          have := Nat.mod_eq_zero_of_dvd hm
          omega
        · exact h m (by omega) (by omega) hmn
    · intro h
      by_cases he : n < d*d
      · exact Or.inl he
      refine Or.inr ⟨?_, ?_⟩
      · have hn := h d (by omega) (by omega) (by omega)
        rw [Nat.dvd_iff_mod_eq_zero] at hn
        omega
      · exact fun m hd hmf hmn => h m (by omega) (by omega) hmn

def isPrime (n : Nat) : Bool := (2 : Nat).ble n && trial n 2 n

/-- This is the ordinary divisor characterization of a prime. -/
theorem isPrime_iff (n : Nat) : isPrime n = true ↔
    2 ≤ n ∧ ∀ m, m ∣ n → m = 1 ∨ m = n := by
  rw [isPrime, Bool.and_eq_true, Nat.ble_eq, trial_iff]
  constructor
  · rintro ⟨hn,h⟩
    refine ⟨hn,?_⟩
    intro m hm
    by_cases he : m = 1 ∨ m = n
    · exact he
    have hle := Nat.le_of_dvd (by omega : 0 < n) hm
    obtain ⟨a,ha⟩ := hm
    have hm : 2 ≤ m := by
      by_cases h0 : m = 0
      · simp [h0] at ha
        omega
      omega
    have hp : 2 ≤ a := by
      by_cases h0 : a = 0
      · simp [h0] at ha
        omega
      by_cases h1 : a = 1
      · simp [h1] at ha
        omega
      omega
    rcases Nat.le_total m a with hma|ham
    · have hs := Nat.mul_le_mul_left m hma
      exact False.elim (h m hm (by omega) (by omega) ⟨a, ha⟩)
    · have hs := Nat.mul_le_mul_right a ham
      exact False.elim (h a hp (by omega) (by omega) ⟨m, ha.trans (Nat.mul_comm _ _)⟩)
  · rintro ⟨hn,h⟩
    refine ⟨hn, ?_⟩
    intro m hm _ hsq hd
    have hl := Nat.mul_le_mul_right m hm
    have := h m hd
    omega

def primeCount : Nat → Nat
  | 0 => 0
  | n+1 => primeCount n + (isPrime (n+1)).toNat

/-- `below n p` tests every natural number strictly below `n`. -/
private def below (p : Nat → Bool) : Nat → Bool
  | 0 => true
  | n+1 => p n && below p n

private theorem below_spec {p : Nat → Bool} {n : Nat} (h : below p n = true)
    {i : Nat} (hi : i < n) : p i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [below, Bool.and_eq_true] at h
    by_cases he : i = n
    · exact he.symm ▸ h.1
    exact ih h.2 (by omega)

/-- Twice the minimum of `(m+1)/2 - π(m)` for `m ≥ i`, on `0 ≤ i ≤ 120`.
The packed base-64 digits are merely a certificate. The comparisons and
witnesses establishing its interpretation are checked below. -/
def envelope (i : Nat) : Nat :=
  341706400521446594394941530385862844411681615466393460908993187640349253489336043922322512360334938178574299533341558178065707237713859236200095143591113725476238196847500380366820412938626601755251553418170553604243456 / 64^i % 64

private def witness (i : Nat) : Nat :=
  i + 140018756307854313733686709920294719917513256297428339121281943703520218500163424360454433889530941523 / 8^i % 8

set_option maxRecDepth 10000
set_option maxHeartbeats 0

private theorem env_checked : below (fun i =>
    (envelope i + 2*primeCount i).ble (i+1) &&
    ((119 : Nat).blt i || (envelope i).ble (envelope (i+1))) &&
    (envelope i).ble 61 &&
    (i.ble (witness i) && (witness i).ble 120 &&
      decide (envelope i + 2*primeCount (witness i) = witness i + 1))) 121 = true := by
  decide +kernel

private theorem env_properties (i : Nat) (hi : i ≤ 120) :
    envelope i + 2*primeCount i ≤ i+1 ∧ (120 ≤ i ∨ envelope i ≤ envelope (i+1)) ∧
    envelope i ≤ 61 ∧ i ≤ witness i ∧ witness i ≤ 120 ∧
    envelope i + 2*primeCount (witness i) = witness i + 1 := by
  have h := below_spec env_checked (i := i) (by omega)
  simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.blt_eq, Nat.ble_eq, decide_eq_true_eq] at h
  exact ⟨h.1.1.1,h.1.1.2,h.1.2,h.2.1.1,h.2.1.2,h.2.2⟩

theorem envelope_attained (i : Nat) (hi : i ≤ 120) :
    ∃ j, i ≤ j ∧ j ≤ 120 ∧ envelope i + 2*primeCount j = j+1 :=
  ⟨witness i, (env_properties i hi).2.2.2⟩

theorem envelope_mono {i j : Nat} (h : i ≤ j) (hj : j ≤ 120) :
    envelope i ≤ envelope j := by
  induction j with
  | zero =>
    have : i = 0 := by omega
    subst i
    exact Nat.le_refl _
  | succ j ih =>
    by_cases hij : i = j + 1
    · exact hij ▸ Nat.le_refl _
    have h1 := ih (by omega) (by omega)
    have h2 := (env_properties j (by omega)).2.1
    omega

private theorem checked_quarters : below (fun i =>
    i.blt 120 || (4*primeCount i).ble i) 1000 = true := by decide +kernel

theorem prime_quarter_finite (j : Nat) (h : 120 ≤ j) (hj : j < 1000) :
    4*primeCount j ≤ j := by
  have hs := below_spec checked_quarters hj
  rw [Bool.or_eq_true, Nat.blt_eq, Nat.ble_eq] at hs
  omega

/-- The inequality needed from the envelope, with the analytic tail separate. -/
theorem envelope_lower (tail : ∀ j, 1000 ≤ j → 4*primeCount j ≤ j)
    {i j : Nat} (hi : i ≤ 120) (hij : i ≤ j) :
    envelope i + 2*primeCount j ≤ j+1 := by
  by_cases hj : j ≤ 120
  · have h1 := (env_properties j hj).1
    have h2 := envelope_mono hij hj
    omega
  have hq : 4*primeCount j ≤ j := by
    by_cases h : j < 1000
    · exact prime_quarter_finite j (by omega) h
    exact tail j (by omega)
  have h1 := (env_properties i hi).2.2.1
  omega

/-- `E` denotes `400 e`. The two parameters `upper` and `required`
are the last two columns, respectively, of the six-row table. -/
structure Row where
  δ : Nat
  singleton : Bool
  E : Nat
  radius : Nat
  upper : Nat
  required : Nat
  deriving DecidableEq

def case1_clear     : Row := ⟨1, false, 600, 49, 196, 199⟩
def case1_singleton : Row := ⟨1, true,  648, 49, 205, 207⟩
def case2           : Row := ⟨2, true, 1096, 48, 681, 827⟩
def case3           : Row := ⟨3, true, 1544, 72, 1159, 1924⟩
def case4           : Row := ⟨4, true, 1992, 96, 1795, 3493⟩
def case5           : Row := ⟨5, true, 2440, 120, 2379, 5545⟩

def rows := [case1_clear, case1_singleton, case2, case3, case4, case5]

def row (δ : Nat) (exceptional : Bool) : Row :=
  if δ = 1 then (if exceptional then case1_singleton else case1_clear)
  else if δ = 2 then case2 else if δ = 3 then case3
  else if δ = 4 then case4 else case5

theorem row_mem {δ : Nat} (b : Bool) : row δ b ∈ rows := by
  unfold row
  split
  · cases b <;> decide
  split
  · decide
  split
  · decide
  split <;> decide

theorem row_delta {δ : Nat} (h1 : 1 ≤ δ) (h5 : δ ≤ 5) (b : Bool) :
    (row δ b).δ = δ := by
  have hh : δ = 1 ∨ δ = 2 ∨ δ = 3 ∨ δ = 4 ∨ δ = 5 := by omega
  rcases hh with rfl|rfl|rfl|rfl|rfl <;> cases b <;> decide

def Row.K (r : Row) : Nat := if r.δ = 1 then 80 else 230
def Row.n₀ (r : Row) : Nat := 289 * r.δ * r.δ + 1

def Row.excluded (r : Row) : Nat :=
  if r.δ = 1 then (if r.singleton then 23 else 15) else 14

def C (x : Nat) := x * (x-1) / 2

/-- Twelve times B. The Mantel deduction is subtracted after taking the minimum. -/
def marks12 (r : Row) (x y z : Nat) : Nat :=
  if r.δ = 1 then
    min (4*C x + 2*C y + 6*C z) (12*C (x/2) + 6*(C y + C z))
      - 3*(C z - z*z/4)
  else 6*(C x + C y)

/-- Four hundred times T. The envelope entries already represent twice χ. -/
def cost400 (r : Row) (x y z : Nat) : Nat :=
  50*(envelope x + envelope y) + if r.δ = 1 then 25*envelope z else 0

/-- Equation (13) times 1200 with the cost moved to the left. -/
def lastInequality (r : Row) (x y z a : Nat) : Prop :=
  1200*a + 3*r.K*cost400 r x y z ≤
    21600 + 100*marks12 r x y z + 3*r.K*r.E

private def atTriple (r : Row) (x y z : Nat) : Bool :=
  r.E.blt (cost400 r x y z) ||
    (21600 + 100*marks12 r x y z + 3*r.K*r.E).blt
      (1200*(r.upper+1) + 3*r.K*cost400 r x y z)

private def check (r : Row) : Bool :=
  below (fun x =>
    r.E.blt (50*envelope x) ||
      below (fun y =>
        r.E.blt (50*(envelope x + envelope y)) ||
        below (atTriple r x y) (if r.δ = 1 then y+1 else 1)) (x+1)) 120

private theorem check_all :
    check case1_clear = true ∧ check case1_singleton = true ∧
    check case2 = true ∧ check case3 = true ∧ check case4 = true ∧ check case5 = true := by
  decide +kernel

private theorem check_of_mem {r : Row} (h : r ∈ rows) : check r = true := by
  simp only [rows, List.mem_cons, List.not_mem_nil, or_false] at h
  obtain ⟨a,b,c,d,e,f⟩ := check_all
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl
  · exact a
  · exact b
  · exact c
  · exact d
  · exact e
  · exact f

/-- Integer upper bound in the penultimate column of the table. -/
theorem table_upper {r : Row} (h : r ∈ rows) {x y z a : Nat}
    (hx : x < 120) (hy : y ≤ x) (hz : z ≤ y)
    (hc : cost400 r x y z ≤ r.E) (ha : lastInequality r x y z a) :
    a ≤ r.upper := by
  have hm : 50*(envelope x + envelope y) ≤ r.E := by
    unfold cost400 at hc
    omega
  have he := check_of_mem h
  unfold check at he
  have he1 := below_spec he hx
  rw [Bool.or_eq_true, Nat.blt_eq] at he1
  have he2 := below_spec (he1.resolve_left (by omega)) (i := y) (by omega)
  rw [Bool.or_eq_true, Nat.blt_eq] at he2
  have he3 := he2.resolve_left (by omega)
  have he4 : atTriple r x y z = true := by
    by_cases h1 : r.δ = 1
    · rw [if_pos h1] at he3
      exact below_spec he3 (by omega)
    · rw [if_neg h1] at he3
      have h0 := below_spec he3 (i := 0) (by decide)
      simpa only [atTriple, cost400, marks12, if_neg h1] using h0
  rw [atTriple, Bool.or_eq_true, Nat.blt_eq, Nat.blt_eq] at he4
  unfold lastInequality at ha
  omega

/-- The primes excluded below the radius and the five endpoint counts. -/
theorem prime_table :
    primeCount 46 = 14 ∧ primeCount 47 = 15 ∧ primeCount 85 = 23 ∧
    primeCount 580 = 106 ∧ primeCount 2314 = 344 ∧ primeCount 5204 = 692 ∧
    primeCount 9250 = 1146 ∧ primeCount 14452 = 1695 := by
  decide +kernel

private theorem lower_from_count (r : Row) (n k : Nat)
    (hn : 2*r.n₀ = n) (hp : primeCount n = k)
    (ha : r.required = r.n₀ - k + r.excluded) :
    r.required = r.n₀ - primeCount (2*r.n₀) + r.excluded := by
  rw [hn, hp, ha]

theorem table_lower {r : Row} (h : r ∈ rows) :
    r.required = r.n₀ - primeCount (2*r.n₀) + r.excluded := by
  obtain ⟨_,_,_,a,b,c,d,e⟩ := prime_table
  simp only [rows, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl
  · exact lower_from_count case1_clear 580 106 rfl a rfl
  · exact lower_from_count case1_singleton 580 106 rfl a rfl
  · exact lower_from_count case2 2314 344 rfl b rfl
  · exact lower_from_count case3 5204 692 rfl c rfl
  · exact lower_from_count case4 9250 1146 rfl d rfl
  · exact lower_from_count case5 14452 1695 rfl e rfl

/-- Integer checks for the radius, e, η = E/(200·envelope R) and K.
After clearing denominators, the last inequality reads
4 + (8/5)(2F/(7/8-2η) + 4e/5) ≤ K at F = 3e + 7/2.
-/
def rowFacts (r : Row) : Prop :=
  let s := envelope r.radius
  let g := 175*s - 2*r.E
  let m := if r.δ = 1 then 2401 else 2*r.n₀-r.δ
  r.upper < r.required ∧
  r.E = 200 + (if r.singleton then 448 else 400)*r.δ ∧
  r.radius * r.radius ≤ m ∧ m < (r.radius+1)*(r.radius+1) ∧ r.radius ≤ 120 ∧
  r.E < 3000 ∧ 3*r.E < 200*s ∧ 2*r.E < 175*s ∧ 80 ≤ r.K ∧
  80*(3*r.E + 1400)*(200*s) + 32*r.E*g ≤ (r.K-4)*25*400*g

theorem table_facts {r : Row} (h : r ∈ rows) : rowFacts r := by
  simp only [rows, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> unfold rowFacts <;> decide +kernel

/-- An explicit witness showing that the rounded upper bound is attained. -/
theorem table_witness {r : Row} (h : r ∈ rows) :
    ∃ x y z, x < 120 ∧ y ≤ x ∧ z ≤ y ∧ cost400 r x y z ≤ r.E ∧
      lastInequality r x y z r.upper := by
  simp only [rows, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl
  · refine ⟨23,19,19,?_⟩
    unfold lastInequality
    decide +kernel
  · refine ⟨23,19,19,?_⟩
    unfold lastInequality
    decide +kernel
  · refine ⟨47,7,0,?_⟩
    unfold lastInequality
    decide +kernel
  · refine ⟨67,7,0,?_⟩
    unfold lastInequality
    decide +kernel
  · refine ⟨84,7,0,?_⟩
    unfold lastInequality
    decide +kernel
  · refine ⟨97,7,0,?_⟩
    unfold lastInequality
    decide +kernel

theorem table_strict {r : Row} (hr : r ∈ rows) : r.upper < r.required :=
  (table_facts hr).1

/-- The six finite rows cannot satisfy the inequalities in the last step
of the proof. Here the positive input size has been lowered to
its minimal value `289·δ²+1` as in the paper. The preceding analytic
estimates, including the deduction of these inequalities from an extremal
instance, are separate mathematical obligations. -/
theorem finite_cases {δ : Nat} (h1 : 1 ≤ δ) (h5 : δ ≤ 5) (b : Bool)
    {x y z a : Nat} (hx : x < 120) (hy : y ≤ x) (hz : z ≤ y)
    (hc : cost400 (row δ b) x y z ≤ (row δ b).E)
    (ha : lastInequality (row δ b) x y z a)
    (hl : 289*δ*δ+1 - primeCount (2*(289*δ*δ+1)) + (row δ b).excluded ≤ a) :
    False := by
  have hr := row_mem (δ := δ) b
  have hu := table_upper hr hx hy hz hc ha
  have hlo := table_lower hr
  unfold Row.n₀ at hlo
  rw [row_delta h1 h5 b] at hlo
  exact (Nat.not_le_of_gt (table_strict hr)) (Nat.le_trans (hlo.symm ▸ hl) hu)

end Finite17
