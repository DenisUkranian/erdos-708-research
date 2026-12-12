import StockIndex

namespace Erdos708.IntegralBound

theorem gap_nonneg (D : Int) (ps : List Nat) (z : Nat → Nat) (i : Nat) :
    0 ≤ priceGap D ps z i := by
  have le : siteCap D ps z i ≤ totalPrice ps z i := by
    apply sum_le
    exact fun _ _ => min_le_right _ _
  unfold priceGap siteWeight capped hinge
  omega

private theorem power_sum (ps : List Nat) (z : Nat → Nat) (p j : Nat)
    (nd : ps.Nodup) (pr : Nat.Prime p) (hp : p ∈ ps)
    (f : Int → Int) (zero : f 0 = 0) :
    (ps.map (fun a => f ((((p^j).factorization a) : Int) * z a))).sum =
      f ((j : Int) * z p) := by
  rw [← List.sum_toFinset _ nd, Finset.sum_eq_single_of_mem p (List.mem_toFinset.mpr hp)]
  · simp [pr.factorization_pow]
  · intro a _ ha
    simp [pr.factorization_pow, Ne.symm ha, zero]

private theorem pair_sum (ps : List Nat) (z : Nat → Nat) (p j q k : Nat)
    (nd : ps.Nodup) (pp : Nat.Prime p) (pq : Nat.Prime q)
    (hp : p ∈ ps) (hq : q ∈ ps) (ne : p ≠ q)
    (f : Int → Int) (zero : f 0 = 0) :
    (ps.map (fun a => f ((((p^j*q^k).factorization a) : Int) * z a))).sum =
      f ((j : Int) * z p) + f ((k : Int) * z q) := by
  have sub : ({p,q} : Finset Nat) ⊆ ps.toFinset := by
    intro a ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl <;> simp [hp, hq]
  rw [← List.sum_toFinset _ nd, ← Finset.sum_subset sub]
  · simp [Nat.factorization_mul (pow_ne_zero j pp.ne_zero) (pow_ne_zero k pq.ne_zero),
      pp.factorization_pow, pq.factorization_pow, Finsupp.single_apply, ne, Ne.symm ne]
  · intro a _ ha
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha
    simp [Nat.factorization_mul (pow_ne_zero j pp.ne_zero) (pow_ne_zero k pq.ne_zero),
      pp.factorization_pow, pq.factorization_pow,
      Ne.symm ha.1, Ne.symm ha.2, zero]

private theorem pair_gap (D : Int) (ps : List Nat) (z : Nat → Nat) (p j q k : Nat)
    (pos : 0 < D) (nd : ps.Nodup) (pr : ∀ a ∈ ps, Nat.Prime a)
    (hp : p ∈ ps) (hq : q ∈ ps) (ne : p ≠ q) (low : (k : Int) * z q ≤ D) :
    priceGap D ps z (p^j*q^k) = min (D - (k : Int)*z q) (hinge D ((j : Int)*z p)) := by
  have formula := pair_sum ps z p j q k nd (pr p hp) (pr q hq) hp hq ne
  have raw := formula (fun x => x) rfl
  dsimp only at raw
  have full := formula (min D) (min_eq_right pos.le)
  have nonneg := Int.mul_nonneg (Int.natCast_nonneg k) (Int.natCast_nonneg (z q))
  unfold priceGap totalPrice siteWeight siteCap
  rw [raw, full]
  unfold capped hinge
  omega

theorem stock_value (M : Nat) (D : Int) (ps : List Nat) (z : Nat → Nat) (q p j : Nat)
    (pos : 0 < D) (nd : ps.Nodup) (pr : ∀ a ∈ ps, Nat.Prime a)
    (zp : ∀ a ∈ ps, (z a : Int) ≤ D) (hq : q ∈ ps) (hp : p ∈ ps) (_hj : 2 ≤ j) :
    stockTerm M D z q p j =
      if stockIndex q p j ≤ M then priceGap D ps z (stockIndex q p j) else 0 := by
  -- The value formula also holds below the stock range.
  by_cases ne : p = q
  · simp only [stockTerm, stockIndex, if_pos ne]
    split
    · have formula := power_sum ps z p j nd (pr p hp) hp
      have raw := formula (fun x => x) rfl
      dsimp only at raw
      have full := formula (min D) (min_eq_right pos.le)
      unfold priceGap totalPrice siteWeight siteCap
      rw [raw, full]
      unfold capped hinge
      omega
    · rfl
  · have pair := pair_gap D ps z p j q 1 pos nd pr hp hq ne (by simpa using zp q hq)
    simp only [pow_one, Int.natCast_one, one_mul] at pair
    simp only [stockTerm, stockIndex, if_neg ne, pair]

theorem four_value (D : Int) (ps : List Nat) (z : Nat → Nat) (p k : Nat)
    (pos : 0 < D) (nd : ps.Nodup) (pr : ∀ a ∈ ps, Nat.Prime a)
    (h2 : 2 ∈ ps) (hp : p ∈ ps) (hne : p ≠ 2)
    (z2 : 2 * (z 2 : Int) ≤ D) (hz : D ≤ (k : Int) * z p) :
    min (D-2*(z 2 : Int)) (min ((k : Int)*z p) (2*D)-D) ≤ priceGap D ps z (4*p^k) := by
  rw [Nat.mul_comm 4, show 4 = (2 : Nat)^2 by rfl,
    pair_gap D ps z p k 2 2 pos nd pr hp h2 hne (by simpa using z2)]
  unfold hinge
  omega

end Erdos708.IntegralBound
