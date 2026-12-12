import RootSmall

namespace Erdos708.IntegralBound.Root
open Finset
noncomputable section

def charge (M T : ℕ) (D : ℤ) (u : ℕ → ℕ) (p : ℕ) :=
  (residual D (ledgerEntry M D (primesOf T) u p):ℝ) / D

def middle (T B : ℕ) := T.primeFactors.filter fun p => 2 ≤ T.factorization p ∧ T.factorization p < B

def share (M T : ℕ) (D : ℤ) (u : ℕ → ℕ) (p : ℕ) :=
  charge M T D u p / T.factorization p

variable {C n M s T : ℕ} {A : Finset ℕ} {b : ℕ → ℕ} {z : ℕ → ℝ} {D : ℤ} {u : ℕ → ℕ}

theorem Data.up (a : Data n A M s T b z D u) (p : ℕ) (m : p ∈ primesOf T) : (u p:ℤ) ≤ D := by
  have h := mem_toList.mp m
  have l : (u p:ℝ) ≤ D := by
    rw [← a.scale p h]
    exact mul_le_of_le_one_right (by exact_mod_cast a.pos.le) (a.prices.unit p h).2
  exact_mod_cast l

theorem Data.charge_le (a : Data n A M s T b z D u) (p : ℕ) (m : p ∈ T.primeFactors) :
    charge M T D u p ≤ 1 - z p := by
  let e := ledgerEntry M D (primesOf T) u p
  have g : good D e := actual_good a.up e (List.mem_map_of_mem (mem_toList.mpr m))
  have l : residual D e ≤ D - (u p:ℤ) := by
    change _ ≤ D - e.z
    unfold good at g
    unfold residual fee
    omega
  apply (div_le_iff₀ (by exact_mod_cast a.pos : 0 < (D:ℝ))).mpr
  rw [mul_comm,mul_sub,mul_one,a.scale p m]
  exact_mod_cast l

theorem Data.charge_row (a : Data n A M s T b z D u) (p x : ℕ)
    (m : p ∈ T.primeFactors) (dv : p ∣ x) (xp : 0 < x) (fit : x ≤ M) (dx : x ∣ T) :
    charge M T D u p ≤ max (2 - mass T.primeFactors z x) 0 := by
  let e := ledgerEntry M D (primesOf T) u p
  let c := fun q => (residual D (ledgerEntry M D (primesOf T) u q)).toNat
  have h : LedgerBounds M D (entries M D (primesOf T) u) u c (fun _ => 1) :=
    actual_ledger c _ T.primeFactors.nodup_toList
      (fun q l => (Nat.mem_primeFactors.mp (mem_toList.mp l)).1) a.up (by
        intro q _
        rw [one_mul]
        exact Int.toNat_of_nonneg (le_max_right _ _))
  have mem : e ∈ entries M D (primesOf T) u := List.mem_map_of_mem (mem_toList.mpr m)
  have g := actual_good a.up e mem
  obtain ⟨y,rfl⟩ := dv
  have yp := Nat.pos_of_mul_pos_left xp
  have sub : y.primeFactorsList ⊆ primesOf T := by
    intro q hq
    obtain ⟨pr,d⟩ := (Nat.mem_primeFactorsList yp.ne').mp hq
    exact mem_toList.mpr (Nat.mem_primeFactors.mpr ⟨pr,d.trans ((dvd_mul_left _ _).trans dx),a.demand.pos.ne'⟩)
  obtain ⟨V,h1,h2⟩ := h.cofactor e mem y.primeFactorsList (by rw [entry_labels];exact sub)
    (by rw [factor_prod y yp]; exact fit)
  have q := residual_test D _ V e g h1 h2
  have t := (Int.cast_le (R := ℝ)).mpr q
  have dp : 0 < (D:ℝ) := by exact_mod_cast a.pos
  have pr := (Nat.mem_primeFactors.mp m).1
  apply (div_le_iff₀ dp).mpr
  rw [mass_mul _ _ pr.ne_zero yp.ne',prime_mass _ _ pr,if_pos m,mul_comm,
    mul_max_of_nonneg _ _ dp.le,mul_sub,mul_add,mul_zero,a.scale p m,mul_comm (D:ℝ) 2]
  simp only [Int.cast_max,Int.cast_mul,Int.cast_ofNat,Int.cast_zero,Int.cast_sub,
    Int.cast_natCast, factor_price T.primeFactors y sub u z D a.scale] at t
  change (residual D e:ℝ) ≤ max (2*D - (e.z:ℝ) - _) 0 at t
  rw [← sub_sub]
  exact t

theorem Data.half (a : Data n A M s T b z D u) {B p : ℕ} (m : p ∈ middle T B) :
    2 * share M T D u p ≤ charge M T D u p := by
  have l : (2:ℝ) ≤ T.factorization p := by exact_mod_cast (mem_filter.mp m).2.1
  have nn : 0 ≤ charge M T D u p := by
    have dp : 0 < (D:ℝ) := by exact_mod_cast a.pos
    unfold charge
    apply div_nonneg _ dp.le
    exact_mod_cast (show 0 ≤ residual D (ledgerEntry M D (primesOf T) u p) from le_max_right _ _)
  rw [share,← mul_div_assoc,div_le_iff₀ (by linarith : (0:ℝ) < T.factorization p),mul_comm 2]
  exact mul_le_mul_of_nonneg_left l nn

end
end Erdos708.IntegralBound.Root
