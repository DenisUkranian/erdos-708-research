import HighPower
import PriceReduction
import StockSaving
import StockIndex

namespace Erdos708.IntegralBound

/-- Extend the actual witness by zero off the prime list. -/
def primeWitness (M : Nat) (D : Int) (ps : List Nat) (z : Nat → Nat) (q : Nat) : Int :=
  if q ∈ ps then witness D (ledgerEntry M D ps z q) else 0

/-- The pure-power surplus, enlarged when the two small primes are active
and four times the maximal power still fits. -/
def bonus (M : Nat) (D : Int) (ps : List Nat) (z : Nat → Nat) (p : Nat) : Int :=
  let k := Nat.log p M
  let K := min ((k : Int) * z p) (2*D)
  let X := M / p^k
  let E := K-D + max (K-D-z p) 0 - (D-z p)
  if 0 < min (primeWitness M D ps z 2) (primeWitness M D ps z 3) ∧ 4 ≤ X
  then max E (min (D-2*(z 2 : Int)) (K-D)) else E

private theorem witness_bounds (M : Nat) (D : Int) (ps : List Nat) (z : Nat → Nat)
    (pos : 0 < D) (zp : ∀ q ∈ ps, (z q : Int) ≤ D) (q : Nat) :
    0 ≤ primeWitness M D ps z q ∧ primeWitness M D ps z q ≤ D := by
  unfold primeWitness
  split
  · next h =>
      have goodq := actual_good (M := M) zp _ (List.mem_map_of_mem h)
      unfold good at goodq
      unfold witness fee
      omega
  · omega

private theorem active_witness {M : Nat} {D : Int} {ps : List Nat} {z : Nat → Nat} {q : Nat}
    (hw : 0 < primeWitness M D ps z q) :
    q ∈ ps ∧ primeWitness M D ps z q ≤ D - z q - stockSum M D ps z q := by
  unfold primeWitness at *
  split at hw
  · next h =>
      rw [if_pos h]
      simp only [witness, fee, ledgerEntry] at hw ⊢
      exact ⟨h, by omega⟩
  · omega

private theorem active_two_price {M : Nat} {D : Int} {ps : List Nat} {z : Nat → Nat}
    (big : 2401 ≤ M) (nd : ps.Nodup) (lo : ∀ q ∈ ps, 2 ≤ q)
    (zp : ∀ q ∈ ps, (z q : Int) ≤ D) (hw : 0 < primeWitness M D ps z 2) :
    6 * (z 2 : Int) < D := by
  obtain ⟨mem, left⟩ := active_witness hw
  have stock := stock_power M D ps z 2 11 nd lo zp mem (by decide)
    (le_trans (by decide : (2:Nat)^11 ≤ 2401) big)
  unfold capped hinge at stock
  omega

private theorem active_two_ne {M p k : Nat} {D : Int} {ps : List Nat} {z : Nat → Nat}
    (nd : ps.Nodup) (lo : ∀ q ∈ ps, 2 ≤ q) (zp : ∀ q ∈ ps, (z q : Int) ≤ D)
    (hp : p ∈ ps) (hk : 2 ≤ k) (fit : p^k ≤ M)
    (highK : 2*D < min ((k : Int) * z p) (2*D) + z p)
    (hw : 0 < primeWitness M D ps z 2) : p ≠ 2 := by
  have stock := stock_power M D ps z p k nd lo zp hp hk fit
  unfold capped hinge at stock
  have paid : D - z p < stockSum M D ps z p := by omega
  intro he
  rw [he] at paid
  have left := (active_witness hw).2
  omega

/-- A high price provides every numerical and witness inequality needed
in the strict-surplus argument. -/
theorem actual_power (M : Nat) (D : Int) (ps : List Nat) (z : Nat → Nat) (p : Nat)
    (big : 2401 ≤ M) (pos : 0 < D) (nd : ps.Nodup) (pr : ∀ q ∈ ps, Nat.Prime q)
    (zp : ∀ q ∈ ps, (z q : Int) ≤ D) (hp : p ∈ ps) (high : p^(2*D.toNat) < M^(z p)) :
    Nonempty (PowerData D (primeWitness M D ps z 2) (primeWitness M D ps z 3)
      (bonus M D ps z p)) := by
  let k := Nat.log p M
  let K := min ((k : Int) * z p) (2*D)
  let X := M / p^k
  have lo : ∀ q ∈ ps, 2 ≤ q := fun q hq => (pr q hq).two_le
  have pp := zp p hp
  have fit : p^k ≤ M := Nat.pow_log_le_self p (by omega)
  obtain ⟨hk, hx, htop, hthird, hsmall, hmid⟩ :=
    high_power M p (z p) D.toNat big (lo p hp) (by omega) (by omega) high
  simp only [show Nat.log p M = k from rfl] at hk hx htop hthird hsmall hmid
  have highK : 2*D < K + z p := by omega
  refine ⟨⟨X, K, z p, z 2, by omega, ⟨by omega, pp⟩, min_le_right _ _, highK, by omega,
    ?_, ?_, witness_bounds M D ps z pos zp 2, witness_bounds M D ps z pos zp 3, ?_, ?_, ?_, ?_⟩⟩
  · intro h
    have := hsmall (by omega)
    omega
  · intro h h'
    have := hmid (by omega) (by omega)
    omega
  · exact active_two_price big nd lo zp
  · intro both room
    have hw : 0 < primeWitness M D ps z 2 := lt_of_lt_of_le both (min_le_left _ _)
    obtain ⟨mem, left⟩ := active_witness hw
    have ne := active_two_ne nd lo zp hp hk fit highK hw
    have fit2 : p^k * 2 ≤ M := by
      rw [Nat.mul_comm]
      apply (Nat.le_div_iff_mul_le (Nat.pow_pos (pr p hp).pos)).mp
      omega
    have mixed := (base_parts M D z 2 p (zp 2 mem)).2 k
      (mem_stock_range (lo p hp) hk fit)
    have stock := mixed.trans ((stock_parts_le M D ps z 2 (zp 2 mem)).2 p hp)
    rw [stockTerm, if_neg ne, if_pos fit2, hinge] at stock
    omega
  · dsimp only [bonus]
    split
    · exact le_max_left _ _
    · exact le_rfl
  · intro both room
    have hx4 : 4 ≤ X := by omega
    dsimp only [bonus]
    rw [if_pos ⟨both, hx4⟩]
    exact le_max_right _ _

/-- After the first charges the pure bonus is paid by the stock savings.
The larger mixed bonus uses the extra gap at the site 4 times the power. -/
theorem bonus_paid (M : Nat) (D : Int) (ps : List Nat) (z : Nat → Nat) (p : Nat)
    (big : 2401 ≤ M) (pos : 0 < D) (nd : ps.Nodup) (pr : ∀ q ∈ ps, Nat.Prime q)
    (zp : ∀ q ∈ ps, (z q : Int) ≤ D) (hp : p ∈ ps) (high : p^(2*D.toNat) < M^(z p))
    (plain : (ps.map (stockSum M D ps z)).sum ≤ ((List.range' 1 M).map (priceGap D ps z)).sum)
    (extra : ∀ k : Nat, 2 ≤ k → 4*p^k ≤ M → 2 ∈ ps → p ≠ 2 → 2*(z 2 : Int) ≤ D →
      D ≤ (k : Int)*z p → (ps.map (stockSum M D ps z)).sum +
        min (D-2*(z 2 : Int)) (min ((k : Int)*z p) (2*D)-D) ≤
          ((List.range' 1 M).map (priceGap D ps z)).sum) :
    ((entries M D ps z).map (first D)).sum + bonus M D ps z p ≤
      ((List.range' 1 M).map (priceGap D ps z)).sum := by
  have lo : ∀ q ∈ ps, 2 ≤ q := fun q hq => (pr q hq).two_le
  have pp := zp p hp
  obtain ⟨hk, _, htop, _⟩ :=
    high_power M p (z p) D.toNat big (lo p hp) (by omega) (by omega) high
  have purePaid := (stock_saving M D ps z p pos nd pr zp hp hk).trans plain
  dsimp only [bonus]
  split
  · next h =>
      have hw : 0 < primeWitness M D ps z 2 := lt_of_lt_of_le h.1 (min_le_left _ _)
      have price := active_two_price big nd lo zp hw
      have fit := (Nat.le_div_iff_mul_le (Nat.pow_pos (pr p hp).pos)).mp h.2
      have ne := active_two_ne nd lo zp hp hk (Nat.pow_log_le_self p (by omega)) (by omega) hw
      have mixed := extra _ hk fit (active_witness hw).1 ne (by omega) (by omega)
      have first_le : ((entries M D ps z).map (first D)).sum ≤
          (ps.map (stockSum M D ps z)).sum := by
        rw [entries, List.map_map]
        exact sum_le ps _ _ (fun q _ => min_le_right (D - (z q : Int)) (stockSum M D ps z q))
      omega
  · exact purePaid

#print axioms actual_power
#print axioms bonus_paid
end Erdos708.IntegralBound
