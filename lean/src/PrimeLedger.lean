import PrimeRowTests
import StockBound
import ValuationFactors
import WitnessMultiples

/-! Actual prime ledger. Maximize over all positive cofactor values,
including a zero sentinel if the interval of permissible cofactors is empty.
The bound on the number of witnesses follows from the attaining divisor. -/
namespace Erdos708.IntegralBound

def siteCap (D : Int) (ps : List Nat) (z : Nat → Nat) (i : Nat) : Int :=
  (ps.map (fun p => min D ((i.factorization p : Int) * z p))).sum

def siteWeight (D : Int) (ps : List Nat) (z : Nat → Nat) (i : Nat) : Int :=
  capped D (siteCap D ps z i)

def deltaMax (M : Nat) (D : Int) (ps : List Nat) (z : Nat → Nat) (q : Nat) : Int :=
  (0 :: (List.range' 1 (M/q)).map (siteWeight D ps z)).max (by simp)

def ledgerEntry (M : Nat) (D : Int) (ps : List Nat) (z : Nat → Nat) (q : Nat) : Entry :=
  ⟨q, z q, stockSum M D ps z q, deltaMax M D ps z q⟩

def entries (M : Nat) (D : Int) (ps : List Nat) (z : Nat → Nat) : List Entry :=
  ps.map (ledgerEntry M D ps z)

@[simp] theorem entry_labels (M : Nat) (D : Int) (ps : List Nat) (z : Nat → Nat) :
    (entries M D ps z).map Entry.p = ps := by
  simp [entries, Function.comp_def, ledgerEntry]

variable {M : Nat} {D : Int} {ps : List Nat} {z : Nat → Nat}

theorem actual_good (zp : ∀ p ∈ ps, (z p : Int) ≤ D) :
    ∀ e ∈ entries M D ps z, good D e := by
  intro e he
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp he
  refine ⟨Int.natCast_nonneg _, zp q hq, (stock_parts_le M D ps z q (zp q hq)).1, ?_⟩
  change 0 ≤ deltaMax M D ps z q
  exact List.le_max_of_mem (by simp)

private theorem cap_mono (D : Int) (ps : List Nat) (z : Nat → Nat)
    {d i : Nat} (hd : 0 < d) (hi : 0 < i) (div : d ∣ i) :
    siteWeight D ps z d ≤ siteWeight D ps z i := by
  have h : siteCap D ps z d ≤ siteCap D ps z i := by
    apply sum_le
    intro p _
    have hle := (Nat.factorization_le_iff_dvd hd.ne' hi.ne').mpr div p
    exact min_le_min_left D (Int.mul_le_mul_of_nonneg_right
      (Int.ofNat_le.mpr hle) (Int.natCast_nonneg _))
  unfold siteWeight capped hinge
  omega

theorem actual_witnesses (start : Nat) (w2 w3 : Int)
    (nd : ps.Nodup) (pr : ∀ p ∈ ps, Nat.Prime p)
    (two : ∀ e ∈ entries M D ps z, e.p = 2 → witness D e ≤ w2)
    (three : ∀ e ∈ entries M D ps z, e.p = 3 → witness D e ≤ w3) :
    WitnessOK D (entries M D ps z)
      ((List.range' (start+1) M).map (siteWeight D ps z)) w2 w3 := by
  refine ⟨by simpa, ?_, ?_, two, three⟩
  · intro e he
    have hp := pr e.p (by rw [← entry_labels M D ps z]; exact List.mem_map_of_mem he)
    exact ⟨hp.two_le, hp.eq_two_or_odd⟩
  · intro e he t ht hw
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp he
    have hδ : t ≤ deltaMax M D ps z q := le_trans hw (min_le_left _ _)
    have mem := List.max_mem (l := 0 :: (List.range' 1 (M/q)).map (siteWeight D ps z)) (by simp)
    change deltaMax M D ps z q ∈ _ at mem
    rcases List.mem_cons.mp mem with hz | hd
    · omega
    obtain ⟨d,hdr,eq⟩ := List.mem_map.mp hd
    obtain ⟨j,hj,hjd⟩ := List.mem_range'.mp hdr
    have dpos : 0 < d := by omega
    have fit : q * d ≤ M := by
      rw [Nat.mul_comm]
      exact (Nat.le_div_iff_mul_le (pr q hq).pos).mp (by omega)
    apply witness_multiples M start q d _ t dpos fit
    intro i hi hdi
    obtain ⟨k,_,hik⟩ := List.mem_range'.mp hi
    rw [← eq] at hδ
    exact hδ.trans (cap_mono _ _ _ dpos (by omega) hdi)

theorem actual_ledger (c E : Nat → Nat) (nd : ps.Nodup) (pr : ∀ p ∈ ps, Nat.Prime p)
    (zp : ∀ p ∈ ps, (z p : Int) ≤ D)
    (share : ∀ p ∈ ps, (↑(E p * c p) : Int) = residual D (ledgerEntry M D ps z p)) :
    LedgerBounds M D (entries M D ps z) z c E := by
  have lo : ∀ p ∈ ps, 2 ≤ p := fun p hp => (pr p hp).two_le
  constructor
  · intro e he
    obtain ⟨q,_,rfl⟩ := List.mem_map.mp he
    rfl
  · intro e he
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp he
    exact share q hq
  · intro e he j hj hm
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp he
    exact stock_power M D ps z q j nd lo zp hq hj hm
  · intro e he ys sub hm
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp he
    rw [entry_labels] at sub
    change q * product ys ≤ M at hm
    refine ⟨cappedPrice D ps z ys, stock_cofactor M D ps z q ys nd lo zp hq sub hm, ?_⟩
    have py : ∀ p ∈ ys, Nat.Prime p := fun p hp => pr p (sub hp)
    have hy : 0 < product ys := by
      clear sub hm
      induction ys with
      | nil => decide
      | cons y ys ih =>
        exact Nat.mul_pos (py y (by simp)).pos (ih (fun a ha => py a (by simp [ha])))
    have hd : product ys ≤ M / q := (Nat.le_div_iff_mul_le (pr q hq).pos).mpr
      (by rwa [Nat.mul_comm])
    have hmem : product ys ∈ List.range' 1 (M/q) :=
      List.mem_range'.mpr ⟨product ys - 1, by omega, by omega⟩
    have hv : cappedPrice D ps z ys = siteCap D ps z (product ys) := by
      unfold cappedPrice siteCap
      simp only [count_valuation ys py]
    rw [hv]
    change siteWeight D ps z (product ys) ≤ deltaMax M D ps z q
    exact List.le_max_of_mem (List.mem_cons_of_mem _ (List.mem_map_of_mem hmem))

#print axioms actual_witnesses
#print axioms actual_ledger
end Erdos708.IntegralBound
