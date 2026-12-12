import RootWindow

namespace Erdos708.IntegralBound.Root
open Finset
open scoped Classical
noncomputable section

def bright (P : Finset ℕ) (z : ℕ → ℝ) (M : ℕ) :=
  (small P M).filter fun p => 0.85 ≤ z p

def SmallMass (P : Finset ℕ) (z : ℕ → ℝ) (M : ℕ) :=
  ∀ d : ℕ, 0 < d → d*d ≤ M → mass P z d ≤ 1.01

theorem bright_sum (P : Finset ℕ) (z : ℕ → ℝ) (M : ℕ) (big : 4 ≤ M.sqrt)
    (pr : ∀ q ∈ P, Nat.Prime q) (unit : ∀ q ∈ P, 0 ≤ z q ∧ z q ≤ 1)
    (sm : SmallMass P z M) :
    (M.sqrt:ℝ) * (∑ p ∈ bright P z M, (1:ℝ)/p) ≤
      8 * extraLoss P z M + 14 * remainder P z M := by
  let R := M.sqrt
  let U := bright P z M
  let S := fun p : ℕ => (Ioc 0 (R/(4*p))).image (fun i => p^2*(4*i))
  have info (p) (h : p ∈ U) : p ∈ P ∧ p.Prime ∧ 2 < p ∧ R < p^2 ∧ 0.85 ≤ z p := by
    obtain ⟨m,l⟩ := mem_filter.mp h
    obtain ⟨i,_⟩ := mem_filter.mp m
    have pp := pr _ i
    have t : R < p^2 := by
      by_contra! no
      have b := sm (p^2) (pow_pos pp.pos _)
        ((Nat.mul_self_le_mul_self no).trans (Nat.sqrt_le M))
      rw [mass_power _ _ _ _ pp.pos,prime_mass P z pp,if_pos i] at b
      push_cast at b
      linarith
    have a := pp.two_le
    have pl : 2 < p := by
      by_contra! lo
      have w := Nat.pow_le_pow_left lo 2
      unfold R at t
      omega
    exact ⟨i,pp,pl,t,l⟩
  have fact (p) (h : p ∈ U) (x) (m : x ∈ S p) :
      x ∈ twiceRepeated M ∧ 1/2 ≤ loss P z x := by
    obtain ⟨i,pp,l,gt,price⟩ := info p h
    obtain ⟨v,hv,rfl⟩ := mem_image.mp m
    obtain ⟨vp,fit⟩ := mem_Ioc.mp hv
    have b : p*(4*v) ≤ R := by
      rw [show p*(4*v) = v*(4*p) by ring]
      exact (Nat.le_div_iff_mul_le (by omega : 0 < 4*p)).mp fit
    have a := Nat.mul_pos (by decide : 0 < 4) vp
    have lt : 4*v < p := Nat.lt_of_mul_lt_mul_left (by simpa only [sq] using b.trans_lt gt)
    have xp := Nat.mul_pos (pow_pos pp.pos 2) a
    have le : p^2*(4*v) ≤ M := by
      apply le_trans _ (Nat.sqrt_le M)
      rw [show p^2*(4*v) = p*(p*(4*v)) by ring]
      exact Nat.mul_le_mul ((Nat.le_mul_of_pos_right p a).trans b) b
    have f : (p^2*(4*v)).factorization p = 2 := by
      rw [Nat.factorization_mul (pow_pos pp.pos 2).ne' a.ne',pp.factorization_pow,Finsupp.add_apply,
        Nat.factorization_eq_zero_of_not_dvd (fun d => lt.not_ge (Nat.le_of_dvd a d))]
      simp
    have h2 : 2 ≤ (p^2*(4*v)).factorization 2 :=
      (Nat.prime_two.pow_dvd_iff_le_factorization xp.ne').mp
        ((dvd_mul_right 4 v).trans (dvd_mul_left _ _))
    refine ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨xp,le⟩,p,2,by omega,f.ge,h2⟩,?_⟩
    have w := sm (p*(4*v)) (Nat.mul_pos pp.pos a)
      ((Nat.mul_self_le_mul_self b).trans (Nat.sqrt_le M))
    rw [mass_mul _ _ pp.ne_zero a.ne',prime_mass P z pp,if_pos i] at w
    have raw : 1.7 ≤ mass P z (p^2*(4*v)) := by
      rw [mass_mul _ _ (pow_pos pp.pos 2).ne' a.ne',mass_power _ _ _ _ pp.pos,prime_mass _ _ pp,if_pos i]
      have nn : 0 ≤ mass P z (4*v) :=
        sum_nonneg fun q hq => mul_nonneg (unit q hq).1 (by positivity)
      push_cast
      linarith
    have cap : hotCapped P z (p^2*(4*v)) ≤ 1.2 := by
      have away : mass (P.erase p) z (p^2*(4*v)) = mass (P.erase p) z (4*v) := by
        apply sum_congr rfl
        intro q hq
        simp [Nat.factorization_mul (pow_pos pp.pos 2).ne' a.ne',pp.factorization_pow,
          Ne.symm (mem_erase.mp hq).1]
      have u := capped_le (P.erase p) z (p^2*(4*v))
      rw [away] at u
      unfold hotCapped at u ⊢
      unfold mass at u
      unfold mass at w
      rw [← sum_erase_add _ _ i] at w ⊢
      have nn := mul_nonneg (unit p i).1 (Nat.cast_nonneg (α := ℝ) ((4*v).factorization p))
      linarith [min_le_left (1:ℝ) (z p * ((p^2*(4*v)).factorization p:ℝ))]
    have floor : 0.7 ≤ layer (mass P z (p^2*(4*v))) :=
      le_min (by norm_num) ((show 0.7 ≤ mass P z (p^2*(4*v))-1 by linarith).trans (le_max_left _ _))
    have ceil : layer (hotCapped P z (p^2*(4*v))) ≤ 0.2 :=
      (min_le_right _ _).trans (max_le (by linarith) (by norm_num))
    unfold loss
    linarith
  have dis : Set.PairwiseDisjoint (↑U : Set ℕ) S := by
    intro p hp q hq ne
    obtain ⟨_,pp,_,gt,_⟩ := info p hp
    obtain ⟨_,pq,_,_,_⟩ := info q hq
    apply disjoint_left.mpr
    intro x m n
    obtain ⟨v,hv,rfl⟩ := mem_image.mp m
    obtain ⟨j,hj,eq⟩ := mem_image.mp n
    have dv : p^2 ∣ q^2*(4*j) := eq.symm ▸ dvd_mul_right _ _
    have cp := ((Nat.coprime_primes pp pq).mpr ne).pow 2 2
    have d := cp.dvd_of_dvd_mul_left dv
    obtain ⟨jp,jl⟩ := mem_Ioc.mp hj
    have h := (Nat.le_div_iff_mul_le (by have := pq.pos; omega : 0 < 4*q)).mp jl
    have l := Nat.le_of_dvd (by omega : 0 < 4*j) d
    have c := Nat.mul_le_mul_left (4*j) pq.pos
    nlinarith
  have inc : U.biUnion S ⊆ twiceRepeated M := by
    intro x m
    obtain ⟨p,hp,h⟩ := mem_biUnion.mp m
    exact (fact p hp x h).1
  have cnt : ∑ _x ∈ U.biUnion S, (1/2:ℝ) ≤ extraLoss P z M := by
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg (f := loss P z) inc (fun i _ _ => loss_nonneg P z i))
    apply sum_le_sum
    intro x m
    obtain ⟨p,hp,h⟩ := mem_biUnion.mp m
    exact (fact p hp x h).2
  rw [sum_const,nsmul_eq_mul,card_biUnion dis,Nat.cast_sum] at cnt
  have sub : U ⊆ powers P z M := by
    intro p h
    obtain ⟨m,l⟩ := mem_filter.mp h
    obtain ⟨i,f⟩ := mem_filter.mp m
    exact mem_filter.mpr ⟨i,2,by rw [sq];exact f,by push_cast;linarith⟩
  have card := (Nat.cast_le (α := ℝ) |>.mpr (card_le_card sub))
  have pay := charge_count P z M pr (fun p h => (unit p h).2)
  have b (p) (hp : p ∈ U) : (R:ℝ)*(1/(p:ℝ)) ≤ 4*((S p).card:ℝ) + 4 := by
    have pp := (info p hp).2.1.pos
    have inj : Function.Injective (fun i : ℕ => p^2*(4*i)) := fun _ _ h =>
      Nat.eq_of_mul_eq_mul_left (by decide) (Nat.eq_of_mul_eq_mul_left (pow_pos pp 2) h)
    rw [show (S p).card = R/(4*p) by simp [S,card_image_of_injective _ inj],
      mul_one_div,div_le_iff₀ (by exact_mod_cast pp : 0 < (p:ℝ))]
    have l := (Nat.div_lt_iff_lt_mul (by omega : 0 < 4*p)).mp (Nat.lt_succ_self (R/(4*p)))
    have c := Nat.cast_le (α := ℝ) |>.mpr l.le
    push_cast at c
    linarith
  have sum := sum_le_sum b
  rw [← mul_sum,sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul] at sum
  change (R:ℝ)*(∑ p ∈ U, (1:ℝ)/p) ≤ _
  linarith [Nat.cast_nonneg (α := ℝ) (powers P z M).card]

end
end Erdos708.IntegralBound.Root
