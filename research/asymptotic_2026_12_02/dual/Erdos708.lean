import Std
import Lean

/-!
  Erdős–Surányi problem 708, at-most convention, positive intervals.
  DenseHinge is the open arithmetic comparison. Theorems below use it
  explicitly as a hypothesis.
-/
namespace Erdos708

/-- The M positive integers immediately after shift. -/
def interval (shift M : Nat) : List Nat :=
  (List.range M).map fun i => shift + i + 1

def source (A : List Nat) (M : Nat) : Prop :=
  A.Sublist (interval 0 M) ∧ M ∈ A ∧ 1 ∉ A

def product (A : List Nat) : Nat := A.foldr (· * ·) 1

def covers (A B : List Nat) : Prop := product A ∣ product B

def CoverWithin (A : List Nat) (shift M k : Nat) : Prop :=
  ∃ B : List Nat, B.Sublist (interval shift M) ∧ covers A B ∧
    k * B.length ≤ (2*k+1) * A.length

/-- For every k > 0, eventually every instance admits a cover of size
    at most (2 + 1/k) times the source size. -/
def Asymptotic708 : Prop :=
  ∀ k : Nat, 0 < k → ∃ n₀ : Nat, ∀ (A : List Nat) (M shift : Nat),
    source A M → n₀ ≤ A.length → CoverWithin A shift M k

/-- Pointwise primal constraints from the sparse part of the research chain. -/
def SparseCover : Prop :=
  ∀ k : Nat, 0 < k → ∃ C n₀ : Nat, ∀ (A : List Nat) (M shift : Nat),
    source A M → n₀ ≤ A.length → C * A.length ≤ M → CoverWithin A shift M k

/-- A sequential sufficient version of the sparse result. The indices
    force the source size to grow and its density to tend to zero. -/
def SparseSequential : Prop :=
  ∀ (A : Nat → List Nat) (M shift : Nat → Nat),
    (∀ j, source (A j) (M j)) →
    (∀ j, j ≤ (A j).length) →
    (∀ j, j * (A j).length ≤ M j) →
    ∀ k : Nat, 0 < k → ∃ j : Nat, CoverWithin (A j) (shift j) (M j) k

theorem sparse_cover_of_sequential (h : SparseSequential) : SparseCover := by
  intro k hk
  apply Classical.byContradiction
  intro noUniformCutoff
  have failures (j : Nat) : ∃ data : List Nat × Nat × Nat,
      source data.1 data.2.1 ∧ j ≤ data.1.length ∧
      j * data.1.length ≤ data.2.1 ∧
      ¬ CoverWithin data.1 data.2.2 data.2.1 k := by
    apply Classical.byContradiction
    intro noFailure
    apply noUniformCutoff
    refine ⟨j, j, ?_⟩
    intro A M shift hA hSize hSmallDensity
    apply Classical.byContradiction
    intro hFail
    exact noFailure ⟨(A,M,shift), hA, hSize, hSmallDensity, hFail⟩
  let data (j : Nat) := Classical.choose (failures j)
  have hData (j : Nat) := Classical.choose_spec (failures j)
  obtain ⟨j, hj⟩ := h (fun j => (data j).1) (fun j => (data j).2.1)
    (fun j => (data j).2.2) (fun j => (hData j).1)
    (fun j => (hData j).2.1) (fun j => (hData j).2.2.1) k hk
  exact (hData j).2.2.2 hj

/-- Primal target at every fixed positive lower density 1/C. -/
def DenseCover : Prop :=
  ∀ k C : Nat, 0 < k → 0 < C → ∃ n₀ : Nat, ∀ (A : List Nat) (M shift : Nat),
    source A M → n₀ ≤ A.length → M ≤ C * A.length → CoverWithin A shift M k

theorem asymptotic_of_density_cases (sparse : SparseCover) (dense : DenseCover) :
    Asymptotic708 := by
  intro k hk
  obtain ⟨C, ns, hs⟩ := sparse k hk
  obtain ⟨nd, hd⟩ := dense k (C + 1) hk (by omega)
  refine ⟨max ns nd, ?_⟩
  intro A M shift hA hn
  by_cases h : C * A.length ≤ M
  · exact hs A M shift hA (by omega) h
  · exact hd A M shift hA (by omega) (by simp [Nat.add_mul]; omega)

def isPrime (p : Nat) : Bool :=
  decide (2 ≤ p) && (List.range (p - 2)).all (fun i => p % (i + 2) != 0)

theorem isPrime_spec (p : Nat) :
    isPrime p = true ↔ 2 ≤ p ∧ ∀ d : Nat, 2 ≤ d → d < p → ¬ d ∣ p := by
  simp only [isPrime, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range, bne_iff_ne, Nat.dvd_iff_mod_eq_zero]
  constructor
  · rintro ⟨hp, h⟩
    refine ⟨hp, ?_⟩
    intro d hd hdp
    have hi : d - 2 < p - 2 := by omega
    simpa only [show d - 2 + 2 = d by omega] using h (d - 2) hi
  · rintro ⟨hp, h⟩
    refine ⟨hp, ?_⟩
    intro i hi
    exact h (i + 2) (by omega) (by omega)

def primesUpTo (M : Nat) : List Nat := (interval 0 M).filter isPrime

/-- For p prime and b positive, count all positive j with p^j dividing b.
    No valuation on zero is needed. -/
def vp (p b : Nat) : Nat :=
  (List.range b).countP fun j => b % p^(j+1) == 0

private theorem exponent_bound {p : Nat} (hp : 2 ≤ p) (j : Nat) :
    j + 1 ≤ p^j := by
  induction j with
  | zero => simp
  | succ j ih =>
    calc
      j + 1 + 1 ≤ 2 * (j + 1) := by omega
      _ ≤ 2 * p^j := Nat.mul_le_mul_left 2 ih
      _ ≤ p^(j+1) := by
        rw [Nat.pow_succ, Nat.mul_comm 2]
        exact Nat.mul_le_mul_left _ hp

theorem counted_prime_powers {p b j : Nat} (hp : 2 ≤ p) (hb : 0 < b) :
    ((j ∈ List.range b) ∧ b % p^(j+1) == 0) ↔ p^(j+1) ∣ b := by
  constructor
  · intro h
    exact Nat.dvd_iff_mod_eq_zero.mpr (beq_iff_eq.mp h.2)
  · intro h
    have hle := Nat.le_trans (exponent_bound hp (j+1)) (Nat.le_of_dvd hb h)
    exact ⟨List.mem_range.mpr (by omega),
      beq_iff_eq.mpr (Nat.dvd_iff_mod_eq_zero.mp h)⟩

def sumOn (values : List Nat) (f : Nat → Rat) : Rat := (values.map f).sum

def load (M : Nat) (w : Nat → Rat) (b : Nat) : Rat :=
  sumOn (primesUpTo M) (fun p => w p * (vp p b : Rat))

def pos (x : Rat) : Rat := max x 0

def hinge (values : List Nat) (f : Nat → Rat) (t : Rat) : Rat :=
  sumOn values (fun b => pos (f b - t))

def boxPrices (M : Nat) (w : Nat → Rat) : Prop :=
  ∀ p ∈ primesUpTo M, 0 ≤ w p ∧ w p ≤ 1

/-- Open problem for this approach: the error is uniform in shift and prices. -/
def DenseHinge : Prop :=
  ∀ k : Nat, 0 < k → ∃ M₀ : Nat, ∀ (M shift : Nat) (w : Nat → Rat),
    M₀ ≤ M → boxPrices M w →
    hinge (interval 0 M) (load M w) 2 ≤
      hinge (interval shift M) (load M w) 1 + (M : Rat) / (k : Rat)

def dual (A : List Nat) (M shift : Nat) (w : Nat → Rat) : Rat :=
  sumOn A (load M w) - hinge (interval shift M) (load M w) 1

theorem sumOn_mono (L : List Nat) (f g : Nat → Rat)
    (h : ∀ b ∈ L, f b ≤ g b) : sumOn L f ≤ sumOn L g := by
  induction L with
  | nil => simp [sumOn]
  | cons a L ih =>
    have h₁ : f a ≤ g a := h a (by simp)
    have h₂ := ih (fun b hb => h b (by simp [hb]))
    simp only [sumOn, List.map_cons, List.sum_cons] at h₂ ⊢
    grind

theorem sumOn_sublist {A J : List Nat} (hA : A.Sublist J) (f : Nat → Rat)
    (hf : ∀ a, 0 ≤ f a) : sumOn A f ≤ sumOn J f := by
  induction hA with
  | slnil => simp [sumOn]
  | cons a h ih =>
    have ha := hf a
    simp only [sumOn, List.map_cons, List.sum_cons] at ih ⊢
    grind
  | cons_cons a h ih =>
    simp only [sumOn, List.map_cons, List.sum_cons] at ih ⊢
    grind

theorem sumOn_two_plus (A : List Nat) (f : Nat → Rat) :
    sumOn A (fun a => 2 + f a) = 2 * (A.length : Rat) + sumOn A f := by
  induction A with
  | nil => simp [sumOn, Rat.add_zero]
  | cons a A ih =>
    change (2 + f a) + sumOn A (fun b => 2 + f b) =
      2 * ((A.length + 1 : Nat) : Rat) + (f a + sumOn A f)
    rw [ih]
    grind

theorem dual_bound_from_hinge {A : List Nat} {M shift : Nat} {w : Nat → Rat}
    {err : Rat} (hA : source A M)
    (h : hinge (interval 0 M) (load M w) 2 ≤
        hinge (interval shift M) (load M w) 1 + err) :
    dual A M shift w ≤ 2 * (A.length : Rat) + err := by
  let f := load M w
  have h₁ := sumOn_mono A f (fun a => 2 + pos (f a - 2)) (by
    intro a _
    unfold pos
    grind)
  rw [sumOn_two_plus] at h₁
  have h₂ := sumOn_sublist hA.1 (fun a => pos (f a - 2)) (by
    intro a
    unfold pos
    grind)
  unfold dual
  change sumOn A f - hinge (interval shift M) f 1 ≤ 2 * (A.length : Rat) + err
  change sumOn A (fun a => pos (f a - 2)) ≤ hinge (interval 0 M) f 2 at h₂
  change hinge (interval 0 M) f 2 ≤ hinge (interval shift M) f 1 + err at h
  grind

/-- Analytic input. Strong duality and rounding of an LP vertex upward. -/
def VertexRounding : Prop :=
  ∀ (A : List Nat) (M shift : Nat) (budget : Rat), source A M →
    (∀ w, boxPrices M w → dual A M shift w ≤ budget) →
    ∃ B : List Nat, B.Sublist (interval shift M) ∧ covers A B ∧
      (B.length : Rat) ≤ budget + ((primesUpTo M).length : Rat)

/-- Analytic input. The prime count is o(M). -/
def SublinearPrimeCount : Prop :=
  ∀ k : Nat, 0 < k → ∃ M₀ : Nat, ∀ M : Nat, M₀ ≤ M →
    ((primesUpTo M).length : Rat) ≤ (M : Rat) / (k : Rat)


theorem dense_of_hinge (hingeTrue : DenseHinge) (rounding : VertexRounding)
    (primeCount : SublinearPrimeCount) : DenseCover := by
  intro k C hk hC
  let d := 2 * k * C
  have hd : 0 < d := Nat.mul_pos (Nat.mul_pos (by decide) hk) hC
  have hdR : 0 < (d : Rat) := Rat.natCast_pos.mpr hd
  have hdNZ : (d : Rat) ≠ 0 := Rat.ne_of_gt hdR
  obtain ⟨Mh, hM⟩ := hingeTrue d hd
  obtain ⟨Mp, hp⟩ := primeCount d hd
  refine ⟨max Mh Mp, ?_⟩
  intro A M shift hA hAmin hDense
  have hAM := hA.1.length_le
  simp [interval] at hAM
  have hMh : Mh ≤ M := by omega
  have hMp : Mp ≤ M := by omega
  have hBound := rounding A M shift (2 * (A.length : Rat) + (M : Rat) / (d : Rat)) hA
    (fun w hw => dual_bound_from_hinge hA (hM M shift w hMh hw))
  obtain ⟨B, hB, hCover, hSize⟩ := hBound
  refine ⟨B, hB, hCover, ?_⟩
  have hSize' : (B.length : Rat) ≤ 2 * (A.length : Rat) + 2 * ((M : Rat) / (d : Rat)) := by
    have := hp M hMp
    grind
  have hSize'' := Rat.mul_le_mul_of_nonneg_right hSize' (Rat.le_of_lt hdR)
  rw [Rat.add_mul, Rat.mul_assoc 2, Rat.mul_assoc 2, Rat.div_mul_cancel hdNZ] at hSize''
  have hDenseR : (M : Rat) ≤ (C : Rat) * (A.length : Rat) := by
    simpa only [Rat.natCast_mul] using (Rat.natCast_le_natCast.mpr hDense)
  have hDExpand : (d : Rat) = (2 * (C : Rat)) * (k : Rat) := by
    simp only [d, Rat.natCast_mul, Rat.natCast_ofNat]
    grind
  have hScaled : (B.length : Rat) * ((2 * (C : Rat)) * (k : Rat)) ≤
      (2 * (C : Rat)) * ((2 * (k : Rat) + 1) * (A.length : Rat)) := by
    rw [hDExpand] at hSize''
    have hMul := Rat.mul_le_mul_of_nonneg_left hDenseR (by decide : (0 : Rat) ≤ 2)
    grind
  have hScaledNat :
      (2 * C) * (k * B.length) ≤ (2 * C) * ((2 * k + 1) * A.length) := by
    apply Rat.natCast_le_natCast.mp
    simp only [Rat.natCast_add, Rat.natCast_mul, Rat.natCast_ofNat]
    grind
  exact Nat.le_of_mul_le_mul_left hScaledNat (Nat.mul_pos (by decide) hC)

theorem asymptotic_of_hinge (sparse : SparseCover) (hingeTrue : DenseHinge)
    (rounding : VertexRounding) (primeCount : SublinearPrimeCount) :
    Asymptotic708 :=
  asymptotic_of_density_cases sparse (dense_of_hinge hingeTrue rounding primeCount)


/-- Reflected negative intervals are enumerated in decreasing order. -/
def signedInterval (shift : Int) (M : Nat) : List Int :=
  if 0 ≤ shift then
    (interval shift.toNat M).map (fun (b : Nat) => (b : Int))
  else if shift + (M : Int) < 0 then
    (interval (-shift - (M : Int) - 1).toNat M).map (fun (b : Nat) => -(b : Int))
  else
    (List.range M).map (fun (i : Nat) => shift + (i : Int) + 1)

theorem mem_interval {b shift M : Nat} :
    b ∈ interval shift M ↔ shift < b ∧ b ≤ shift + M := by
  unfold interval
  simp only [List.mem_map, List.mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩
    omega
  · intro hb
    exact ⟨b - shift - 1, by omega, by omega⟩

theorem mem_signed_interval {b shift : Int} {M : Nat} :
    b ∈ signedInterval shift M ↔ shift < b ∧ b ≤ shift + (M : Int) := by
  unfold signedInterval
  split
  next hs =>
    simp only [List.mem_map, mem_interval]
    have hCast : (shift.toNat : Int) = shift := Int.toNat_of_nonneg hs
    constructor
    · rintro ⟨i, hi, rfl⟩
      omega
    · intro hb
      have hB : 0 ≤ b := by omega
      have hB' : (b.toNat : Int) = b := Int.toNat_of_nonneg hB
      exact ⟨b.toNat, by omega, hB'⟩
  next hs =>
    split
    next hn =>
      simp only [List.mem_map, mem_interval]
      have hL : 0 ≤ -shift - (M : Int) - 1 := by omega
      have hCast : (((-shift - (M : Int) - 1).toNat : Nat) : Int) =
          -shift - (M : Int) - 1 := Int.toNat_of_nonneg hL
      constructor
      · rintro ⟨i, hi, rfl⟩
        omega
      · intro hb
        have hB : 0 ≤ -b := by omega
        have hB' : ((-b).toNat : Int) = -b := Int.toNat_of_nonneg hB
        exact ⟨(-b).toNat, by omega, by omega⟩
    next hn =>
      simp only [List.mem_map, List.mem_range]
      constructor
      · rintro ⟨i, hi, rfl⟩
        omega
      · intro hb
        have hI : 0 ≤ b - shift - 1 := by omega
        have hI' := Int.toNat_of_nonneg hI
        exact ⟨(b - shift - 1).toNat, by omega, by omega⟩


theorem nodup_interval (shift M : Nat) : (interval shift M).Nodup := by
  simp only [interval, List.nodup_iff_pairwise_ne, List.pairwise_map]
  exact (List.nodup_range (n := M)).imp (by intro a b hab he; exact hab (by omega))

theorem nodup_signed_interval (shift : Int) (M : Nat) : (signedInterval shift M).Nodup := by
  unfold signedInterval
  split
  next h =>
    simp only [List.nodup_iff_pairwise_ne, List.pairwise_map]
    exact (nodup_interval shift.toNat M).imp (by intro a b hab he; exact hab (by omega))
  next h =>
    split
    next hn =>
      simp only [List.nodup_iff_pairwise_ne, List.pairwise_map]
      exact (nodup_interval (-shift - (M : Int) - 1).toNat M).imp
        (by intro a b hab he; exact hab (by omega))
    next hn =>
      simp only [List.nodup_iff_pairwise_ne, List.pairwise_map]
      exact (List.nodup_range (n := M)).imp (by intro a b hab he; exact hab (by omega))

def signedProduct (B : List Int) : Int := B.foldr (· * ·) 1

theorem product_abs (B : List Int) :
    product (B.map Int.natAbs) = (signedProduct B).natAbs := by
  induction B with
  | nil => rfl
  | cons b B ih =>
    simp only [List.map_cons, product, signedProduct, List.foldr_cons, Int.natAbs_mul] at ih ⊢
    rw [ih]

theorem signed_covers_iff_dvd (A : List Nat) (B : List Int) :
    covers A (B.map Int.natAbs) ↔ (product A : Int) ∣ signedProduct B := by
  unfold covers
  rw [product_abs]
  simpa only [Int.natAbs_natCast] using
    (Int.natAbs_dvd_natAbs (a := (product A : Int)) (b := signedProduct B))

/-- For integer products, comparing divisibility of absolute values is equivalent. -/
def SignedCoverWithin (A : List Nat) (shift : Int) (M k : Nat) : Prop :=
  ∃ B : List Int, B.Sublist (signedInterval shift M) ∧
    covers A (B.map Int.natAbs) ∧ k * B.length ≤ (2*k+1) * A.length

def SignedAsymptotic708 : Prop :=
  ∀ k : Nat, 0 < k → ∃ n₀ : Nat, ∀ (A : List Nat) (M : Nat) (shift : Int),
    source A M → n₀ ≤ A.length → SignedCoverWithin A shift M k

theorem signed_of_positive (positive : Asymptotic708) : SignedAsymptotic708 := by
  intro k hk
  obtain ⟨N, hp⟩ := positive k hk
  refine ⟨max N 1, ?_⟩
  intro A M shift hA hn
  have hnN : N ≤ A.length := by omega
  by_cases hs : 0 ≤ shift
  · obtain ⟨B, hB, hdiv, hsize⟩ := hp A M shift.toNat hA hnN
    refine ⟨B.map (fun (b : Nat) => (b : Int)), ?_, ?_, ?_⟩
    · simpa [signedInterval, hs] using hB.map (fun (b : Nat) => (b : Int))
    · simpa [List.map_map, Function.comp_def, Int.natAbs_natCast] using hdiv
    · simpa using hsize
  · by_cases hn' : shift + (M : Int) < 0
    · let start := (-shift - (M : Int) - 1).toNat
      obtain ⟨B, hB, hdiv, hsize⟩ := hp A M start hA hnN
      refine ⟨B.map (fun (b : Nat) => -(b : Int)), ?_, ?_, ?_⟩
      · simpa [signedInterval, hs, hn', start] using hB.map (fun (b : Nat) => -(b : Int))
      · simpa [List.map_map, Function.comp_def, Int.natAbs_neg, Int.natAbs_natCast] using hdiv
      · simpa using hsize
    · have hz : (0 : Int) ∈ signedInterval shift M := mem_signed_interval.mpr (by omega)
      refine ⟨[0], List.singleton_sublist.mpr hz, ?_, ?_⟩
      · simp [covers, product]
      · simp only [List.length_cons, List.length_nil, Nat.zero_add, Nat.mul_one]
        have ha : 1 ≤ A.length := by omega
        have h₁ := Nat.mul_le_mul_left (2*k+1) ha
        omega

theorem signed_asymptotic_of_hinge (sparse : SparseCover) (hingeTrue : DenseHinge)
    (rounding : VertexRounding) (primeCount : SublinearPrimeCount) :
    SignedAsymptotic708 :=
  signed_of_positive (asymptotic_of_hinge sparse hingeTrue rounding primeCount)


theorem signed_asymptotic_of_sequential_and_hinge (sparse : SparseSequential)
    (hingeTrue : DenseHinge) (rounding : VertexRounding)
    (primeCount : SublinearPrimeCount) : SignedAsymptotic708 :=
  signed_asymptotic_of_hinge (sparse_cover_of_sequential sparse)
    hingeTrue rounding primeCount

#print axioms dual_bound_from_hinge
#print axioms signed_asymptotic_of_sequential_and_hinge

end Erdos708
