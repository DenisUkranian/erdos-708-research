import DenseWeakPrices

namespace Erdos708.LargeMean

open Finset DivisorIntervalTransfer OversizedPartner DenseVariance HalfSample

/-- The square identity whose average pays the whole loss from capping at two. -/
theorem cap_two_scaled (μ x : ℝ) :
    (2 - min 2 x) * (4 * (μ - 2)) ≤ (x - μ)^2 := by
  by_cases high : 2 ≤ x
  · rw [min_eq_left high,sub_self,zero_mul]
    exact sq_nonneg _
  · rw [min_eq_right (le_of_not_ge high)]
    nlinarith only [sq_nonneg (x + μ - 4)]

/-- A weighted variance bound and monotone total load imply the exact hinge comparison. -/
theorem hinge_transfer_of_variance (f w : ℕ → ℝ) (s M : ℕ) (μ : ℝ)
    (large : 11/3 ≤ μ)
    (dominates : ∀ k < M, f (k+1) ≤ w (k+1))
    (var : block (fun t => (f t - μ)^2) 0 M ≤ M*(μ+3))
    (linear : block w 0 M ≤ block w s M) :
    block (fun t => hinge 2 (w t)) 0 M ≤ block (fun t => hinge 1 (w t)) s M := by
  let c := 4*(μ-2)
  have positive : 0<c := by dsimp [c]; linarith
  have gain : μ+3≤c := by dsimp [c]; linarith
  have loss (x y : ℝ) (le : x≤y) :
      hinge 2 y*c ≤ (y-2)*c+(x-μ)^2 := by
    by_cases high : 2≤y
    · rw [hinge,max_eq_left (sub_nonneg.mpr high)]
      linarith only [sq_nonneg (x-μ)]
    · have cap := cap_two_scaled μ x
      rw [min_eq_right (by linarith only [le, le_of_not_ge high])] at cap
      have down : (2-y)*c ≤ (2-x)*c :=
        mul_le_mul_of_nonneg_right (by linarith only [le]) positive.le
      rw [hinge,max_eq_right (by linarith only [le_of_not_ge high])]
      change (2-x)*c ≤ _ at cap
      linarith only [down,cap]
  have balance : block (fun t => hinge 2 (w t)) 0 M * c ≤ (block w 0 M - M) * c := by
    have h := sum_le_sum (s:=range M) (fun k hk => loss (f (0+k+1)) (w (0+k+1))
      (by simpa using dominates k (mem_range.mp hk)))
    simp only [block] at var ⊢
    simp only [sub_mul,sum_add_distrib,←sum_mul,sum_sub_distrib,sum_const,nsmul_eq_mul,card_range] at h
    linarith only [h,var,mul_le_mul_of_nonneg_left gain (Nat.cast_nonneg M)]
  have target : block w s M - M ≤ block (fun t => hinge 1 (w t)) s M := by
    have h := sum_le_sum (s:=range M) (fun k _ => le_max_left (w (s+k+1)-1) 0)
    simpa [block,hinge,sum_sub_distrib] using h
  exact (le_of_mul_le_mul_right balance positive).trans ((sub_le_sub_right linear _).trans target)

/-- The exact comparison for capped prime prices already holds at mean eleven thirds. -/
theorem large_mean (P Q : Finset ℕ) (z : ℕ → ℝ) (s M : ℕ) (sub : Q ⊆ P)
    (prime : ∀ p ∈ P, Nat.Prime p) (hz : ∀ p ∈ P, 0 ≤ z p ∧ z p ≤ 1)
    (short : Q.card^2 ≤ M) (large : 11/3 ≤ mean Q z) :
    block (fun t => hinge 2 (price P z t)) 0 M ≤ block (fun t => hinge 1 (price P z t)) s M := by
  have qp := fun p h => prime p (sub h)
  have variance_bound := variance Q z 0 M 1 qp (fun p h => hz p (sub h)) short
  refine hinge_transfer_of_variance (distinctPrice Q z) (price P z) s M (mean Q z) large ?_ ?_ ?_
  · intro k _
    exact DenseWeakPrices.distinct_le_price P Q z (k+1) (by omega) sub qp (fun p h => (hz p h).1)
  · simpa using variance_bound
  · unfold block price
    rw [sum_comm,Finset.sum_comm (s:=range M)]
    apply sum_le_sum
    intro p hp
    simp only [←mul_sum,Nat.zero_add]
    exact mul_le_mul_of_nonneg_left (CoverDuality.valuation_capacity (range M) s M p (prime p hp) Subset.rfl) (hz p hp).1

section CanonicalMoments

open SparsePairTransfer

private theorem block_finite_sum (P : Finset ℕ) (f : ℕ → ℕ → ℝ) (M : ℕ) :
    block (fun t => ∑ p ∈ P, f p t) 0 M = ∑ p ∈ P, block (f p) 0 M := by
  unfold block
  rw [sum_comm]

private theorem block_scalar (f : ℕ → ℝ) (a : ℝ) (M : ℕ) :
    block (fun t => a * f t) 0 M = a * block f 0 M := by
  simp [block,Finset.mul_sum]

/-- On the canonical interval each first-hit probability loses at most one floor unit. -/
theorem canonical_first (Q : Finset ℕ) (z : ℕ → ℝ) (M : ℕ)
    (prime : ∀ p ∈ Q, Nat.Prime p) (hz : ∀ p ∈ Q, 0 ≤ z p ∧ z p ≤ 1) :
    M * mean Q z - Q.card ≤ block (distinctPrice Q z) 0 M := by
  have term (p : ℕ) (hp : p ∈ Q) :
      (M:ℝ)*(z p*(1/(p:ℝ)))-1 ≤ block (fun t => z p * mult p t) 0 M := by
    have lo := (abs_le.mp (mult_mean p 0 M (prime p hp).pos)).1
    have below : (M:ℝ)/p-1 ≤ block (mult p) 0 M := by linarith
    have scaled := mul_le_mul_of_nonneg_left below (hz p hp).1
    rw [block_scalar]
    linarith only [scaled,(hz p hp).2,show z p*((M:ℝ)/p-1)=M*(z p*(1/(p:ℝ)))-z p by ring]
  have h := sum_le_sum term
  simp only [sum_sub_distrib,←mul_sum,sum_const,nsmul_eq_mul,mul_one] at h
  change M*(∑ p ∈ Q,z p*(1/(p:ℝ)))-Q.card ≤ block (fun t => ∑ p ∈ Q,z p*mult p t) 0 M
  simpa only [block_finite_sum] using h

private theorem canonical_joint (p q M : ℕ) (hp : Nat.Prime p) (hq : Nat.Prime q) :
    block (fun t => mult p t * mult q t) 0 M ≤
      M*(1/(p:ℝ))*(1/(q:ℝ)) + if p=q then (M:ℝ)/p else 0 := by
  have upper (d : ℕ) : block (mult d) 0 M ≤ (M:ℝ)/d := by
    change block (fun t => if d ∣ t then 1 else 0) 0 M ≤ _
    rw [initial_block,mul_one]
    exact Nat.cast_div_le
  by_cases eq : p=q
  · subst q
    have idn (t : ℕ) : mult p t * mult p t = mult p t := by unfold mult; split <;> simp
    simp only [idn,if_true]
    linarith only [upper p,show 0 ≤ (M:ℝ)*(1/(p:ℝ))*(1/(p:ℝ)) by positivity]
  · have cop := (Nat.coprime_primes hp hq).mpr eq
    have idn (t : ℕ) : mult p t * mult q t = mult (p*q) t := by
      by_cases pp : p ∣ t <;> by_cases qq : q ∣ t
      · simp [mult,pp,qq,cop.mul_dvd_of_dvd_of_dvd pp qq]
      · simp [mult,pp,qq,show ¬p*q ∣ t from fun h => qq (dvd_trans (dvd_mul_left q p) h)]
      · simp [mult,pp,qq,show ¬p*q ∣ t from fun h => pp (dvd_trans (dvd_mul_right p q) h)]
      · simp [mult,pp,qq,show ¬p*q ∣ t from fun h => pp (dvd_trans (dvd_mul_right p q) h)]
    simp only [idn,if_neg eq,add_zero]
    convert upper (p*q) using 1
    push_cast
    ring

/-- Unlike shifted counts, canonical pair counts have no positive floor error. -/
theorem canonical_second (Q : Finset ℕ) (z : ℕ → ℝ) (M : ℕ)
    (prime : ∀ p ∈ Q, Nat.Prime p) (hz : ∀ p ∈ Q, 0 ≤ z p ∧ z p ≤ 1) :
    block (fun t => (distinctPrice Q z t)^2) 0 M ≤ M*((mean Q z)^2+mean Q z) := by
  classical
  let a := fun p : ℕ => z p*(1/(p:ℝ))
  have expr (t : ℕ) : (distinctPrice Q z t)^2 =
      ∑ p ∈ Q, ∑ q ∈ Q, (z p*z q)*(mult p t * mult q t) := by
    simp only [distinctPrice,sq,sum_mul,mul_sum]
    apply sum_congr rfl
    intro p _
    apply sum_congr rfl
    intro q _
    ring
  have term (p : ℕ) (hp : p ∈ Q) (q : ℕ) (hq : q ∈ Q) :
      block (fun t => (z p*z q)*(mult p t * mult q t)) 0 M ≤
      M*a p*a q + if p=q then M*a p else 0 := by
    rw [block_scalar]
    have h := mul_le_mul_of_nonneg_left (canonical_joint p q M (prime p hp) (prime q hq))
      (mul_nonneg (hz p hp).1 (hz q hq).1)
    refine h.trans ?_
    by_cases eq : p=q
    · subst q
      simp only [if_true]
      have down : z p*z p ≤ z p := by
        simpa using mul_le_mul_of_nonneg_left (hz p hp).2 (hz p hp).1
      have scaled := mul_le_mul_of_nonneg_right down (show 0 ≤ (M:ℝ)/p by positivity)
      dsimp [a]
      linarith only [scaled,show (M:ℝ)*z p*(1/(p:ℝ))=z p*(M/p) by ring]
    · simp only [if_neg eq,add_zero]
      dsimp [a]
      ring_nf
      exact le_rfl
  have h := sum_le_sum (s:=Q) (fun p hp => sum_le_sum (s:=Q) (fun q hq => term p hp q hq))
  have evaluate (p : ℕ) (hp : p ∈ Q) :
      (∑ q ∈ Q, (M*a p*a q + if p=q then M*a p else 0)) =
      M*a p*(∑ q ∈ Q, a q) + M*a p := by
    simp [sum_add_distrib,mul_sum,hp]
  have rhs :
      (∑ p ∈ Q, ∑ q ∈ Q, (M*a p*a q + if p=q then M*a p else 0)) = 
      M*((mean Q z)^2+mean Q z) := by
    rw [sum_congr rfl evaluate,sum_add_distrib,←sum_mul,←mul_sum]
    change (M*mean Q z)*mean Q z+M*mean Q z=_
    ring
  rw [show (fun t => (distinctPrice Q z t)^2) = (fun t => ∑ p ∈ Q, ∑ q ∈ Q,
    (z p*z q)*(mult p t * mult q t)) from funext expr,block_finite_sum]
  simp_rw [block_finite_sum]
  exact h.trans_eq rhs

/-- With reference mean two, the two raw moments pay the canonical cap. -/
theorem hinge_transfer_of_two_moments (f w : ℕ → ℝ) (s M : ℕ) (N : ℝ)
    (width : 4*N ≤ M)
    (dominates : ∀ k < M, f (k+1) ≤ w (k+1))
    (first : 2*M-N ≤ block f 0 M)
    (second : block (fun t => (f t)^2) 0 M ≤ 6*M)
    (linear : block w 0 M ≤ block w s M) :
    block (fun t => hinge 2 (w t)) 0 M ≤ block (fun t => hinge 1 (w t)) s M := by
  have loss (x y : ℝ) (le : x ≤ y) : hinge 2 y ≤ y-x+x^2/8 := by
    unfold hinge
    apply max_le
    · nlinarith only [sq_nonneg (x-4)]
    · linarith only [le,sq_nonneg x]
  have bal : block (fun t => hinge 2 (w t)) 0 M ≤ block w 0 M-M := by
    have h := sum_le_sum (s:=range M) (fun k hk => loss (f (0+k+1)) (w (0+k+1))
      (by simpa using dominates k (mem_range.mp hk)))
    simp only [block] at first second ⊢
    simp only [sum_add_distrib,sum_sub_distrib,←sum_div] at h
    linarith only [h,first,second,width]
  have target : block w s M-M ≤ block (fun t => hinge 1 (w t)) s M := by
    have h := sum_le_sum (s:=range M) (fun k _ => le_max_left (w (s+k+1)-1) 0)
    simpa [block,hinge,sum_sub_distrib] using h
  exact bal.trans ((sub_le_sub_right linear _).trans target)

/-- The exact dense comparison already holds above mean two with canonical raw moments. -/
theorem large_mean_two (P Q : Finset ℕ) (z : ℕ → ℝ) (s M : ℕ) (sub : Q ⊆ P)
    (prime : ∀ p ∈ P, Nat.Prime p) (hz : ∀ p ∈ P, 0 ≤ z p ∧ z p ≤ 1)
    (short : Q.card^2 ≤ M) (large : 2 ≤ mean Q z) :
    block (fun t => hinge 2 (price P z t)) 0 M ≤ block (fun t => hinge 1 (price P z t)) s M := by
  let μ := mean Q z
  let v := fun p : ℕ => (2/μ)*z p
  have μpos : 0 < μ := by dsimp [μ]; linarith
  have ratio : 2/μ ≤ 1 := (div_le_one μpos).mpr large
  have qPrime (p : ℕ) (hp : p ∈ Q) := prime p (sub hp)
  have weight (p : ℕ) (hp : p ∈ Q) :
      0 ≤ v p ∧ v p ≤ z p := by
    refine ⟨mul_nonneg (by positivity) (hz p (sub hp)).1,?_⟩
    simpa [v] using mul_le_mul_of_nonneg_right ratio (hz p (sub hp)).1
  have cap (p : ℕ) (hp : p ∈ Q) : 0 ≤ v p ∧ v p ≤ 1 :=
    ⟨(weight p hp).1,(weight p hp).2.trans (hz p (sub hp)).2⟩
  have normalized : mean Q v = 2 := by
    simp only [mean,v,mul_assoc,←mul_sum]
    change (2/μ)*μ=2
    field_simp
  have count : 4 ≤ (Q.card:ℝ) := by
    have mass := sum_le_sum (s:=Q) (fun p hp => calc
      v p*(1/(p:ℝ)) ≤ 1*(1/(p:ℝ)) := mul_le_mul_of_nonneg_right (cap p hp).2 (by positivity)
      _ ≤ 1/2 := by
        rw [one_mul]
        exact (div_le_div_iff_of_pos_left (by norm_num) (by exact_mod_cast (qPrime p hp).pos) (by norm_num)).mpr
          (by exact_mod_cast (qPrime p hp).two_le))
    simp only [sum_const,nsmul_eq_mul] at mass
    change mean Q v ≤ _ at mass
    rw [normalized] at mass
    linarith
  have short' : (Q.card:ℝ)^2 ≤ M := by exact_mod_cast short
  have width : 4*(Q.card:ℝ) ≤ M := by nlinarith only [count,short',mul_nonneg (sub_nonneg.mpr count) (Nat.cast_nonneg Q.card)]
  have first := canonical_first Q v M qPrime cap
  have second := canonical_second Q v M qPrime cap
  rw [normalized] at first second
  refine hinge_transfer_of_two_moments (distinctPrice Q v) (price P z) s M Q.card width ?_ ?_ ?_ ?_
  · intro k _
    refine le_trans (sum_le_sum (fun p hp => mul_le_mul_of_nonneg_right (weight p hp).2 ?_)) ?_
    · unfold mult
      split <;> positivity
    · exact DenseWeakPrices.distinct_le_price P Q z (k+1) (by omega) sub qPrime (fun p hp => (hz p hp).1)
  · simpa [mul_comm] using first
  · norm_num at second
    simpa [mul_comm] using second
  · unfold block price
    rw [sum_comm,Finset.sum_comm (s:=range M)]
    apply sum_le_sum
    intro p hp
    simp only [←mul_sum,Nat.zero_add]
    exact mul_le_mul_of_nonneg_left (CoverDuality.valuation_capacity (range M) s M p (prime p hp) Subset.rfl) (hz p hp).1

end CanonicalMoments

#print axioms cap_two_scaled
#print axioms hinge_transfer_of_variance
#print axioms large_mean
#print axioms canonical_first
#print axioms canonical_second
#print axioms hinge_transfer_of_two_moments
#print axioms large_mean_two
end Erdos708.LargeMean
