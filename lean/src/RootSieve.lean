import RootWidth

/-!
# Bright primes and the two sieve estimates
-/

/-! ## Root Window -/

namespace Erdos708.IntegralBound.Root
open Finset Filter Real
noncomputable section

variable {C n M s T : ℕ} {A : Finset ℕ} {b : ℕ → ℕ} {z : ℕ → ℝ} {D : ℤ} {u : ℕ → ℕ}

def window (n R d : ℕ) :=
  (Nat.primesLE R).filter fun (p : ℕ) => (R:ℝ) - (p:ℝ) ≤ 20 * (d:ℝ) * log (2*n)

theorem Data.in_window (a : Data n A M s T b z D u) (r : Record C n A M s)
    (hc : 600 ≤ C) (p : ℕ) (hp : p ∈ fringe T M) :
    M.sqrt ≤ 4*n ∧ p ∈ window n M.sqrt (deficit n) := by
  obtain ⟨m,ep,le⟩ := mem_filter.mp hp
  have pr := (Nat.mem_primeFactors.mp m).1
  have mp := (r.bound M r.top).1
  have v := a.demand.window r hc p m
  rw [ep,mul_one] at v
  obtain ⟨gn,h⟩ := r.margin hc
  have np := r.pos
  have mn : 1 ≤ M^(deficit n+1) := Nat.one_le_pow _ _ (by omega)
  have f := (Nat.pow_le_pow_right mn (show 1 ≤ 19 by decide)).trans h
  rw [pow_one] at f
  have gg := v.trans_le (Nat.mul_le_mul_left _ f)
  rw [← mul_pow] at gg
  have ps := Nat.le_sqrt.mpr le
  have fit : M.sqrt ≤ 4*n := by
    have low : M < p^2*2 := lt_of_not_ge (fun no => gg.not_ge (Nat.pow_le_pow_left no _))
    have up := a.private_le r (by omega) p m ep
    have sqt := Nat.sqrt_le M
    nlinarith
  refine ⟨fit,mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨ps,pr⟩,?_⟩⟩
  have rp : (0:ℝ) < M.sqrt := by exact_mod_cast pr.pos.trans_le ps
  have pp : (0:ℝ) < p := by exact_mod_cast pr.pos
  have pm : (0:ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have step := Real.log_le_sub_one_of_pos (div_pos pp rp)
  rw [log_div pp.ne' rp.ne'] at step
  have l := (le_div_iff₀ rp).mp (show log (p:ℝ)-log (M.sqrt:ℝ)+1 ≤ (p:ℝ)/M.sqrt by linarith)
  have vs : (M:ℝ)^(g n-1) < ((p:ℝ)^2)^(g n-1) * (M:ℝ)^(deficit n+1) := by exact_mod_cast v
  have vl := Real.log_lt_log (by positivity) vs
  rw [log_mul (by positivity) (by positivity),log_pow,log_pow,log_pow,log_pow] at vl
  have top := log_le_log pm (show (M:ℝ) ≤ (2*(n:ℝ))^5 by exact_mod_cast (r.narrow (by omega)).le)
  rw [log_pow] at top
  have bot := log_le_log (mul_pos rp rp) (show (M.sqrt:ℝ)*M.sqrt ≤ M by exact_mod_cast Nat.sqrt_le M)
  rw [log_mul rp.ne' rp.ne'] at bot
  have diff := sub_nonneg.mpr (log_le_log pp (by exact_mod_cast ps : (p:ℝ) ≤ M.sqrt))
  have dp := deficit_pos n np
  have hh : ((deficit n+1:ℕ):ℝ) ≤ 2*(deficit n:ℝ) := by exact_mod_cast (by omega : deficit n+1 ≤ 2*deficit n)
  have posn : 0 < (n:ℝ) := by exact_mod_cast np
  have high := mul_le_mul_of_nonneg_left bot (Nat.cast_nonneg (α := ℝ) (g n-1))
  have mid := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr gn) diff
  have maxLog := mul_le_mul hh top (log_nonneg (by exact_mod_cast (by omega : 1 ≤ M))) (by positivity)
  have upper := mul_le_mul_of_nonneg_right
    (show (M.sqrt:ℝ) ≤ 4*(n:ℝ) by exact_mod_cast fit) diff
  norm_num only [Nat.cast_ofNat] at vl maxLog
  linarith

end
end Erdos708.IntegralBound.Root

/-! ## Root Bright -/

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

/-! ## Root Sieve -/

namespace Erdos708.IntegralBound.Root
open Finset Filter
noncomputable section

/-- A short-interval prime count, independent of the product problem. -/
def ShortIntervals : Prop :=
  ∀ K : ℕ, ∀ᶠ C : ℕ in atTop, ∀ n R d : ℕ, C^2 < n → R ≤ 4*n →
    C*d ≤ n.sqrt → K * (window n R d).card ≤ n.sqrt

/-- Only a lower bound on the number of eligible quotients is needed.
The bound on list overlap has already been proved. -/
def RoughQuotients : Prop :=
  ∃ L : ℕ, 1 ≤ L ∧ ∀ (P : Finset ℕ) (z : ℕ → ℝ) (M s : ℕ), L ≤ M.sqrt →
    (∀ p ∈ P, p.Prime) → (∀ p ∈ P, 0 ≤ z p ∧ z p ≤ 1) → SmallMass P z M →
    L * (∑ p ∈ bright P z M, (1:ℝ)/p) ≤ 1 →
    ∃ w : Windows, width w ≤ L ∧ Abundant w P z M s L

theorem error_small (short : ShortIntervals) (K : ℕ) :
    ∀ᶠ C : ℕ in atTop, ∀ n A M s T b z D u, Record C n A M s →
      Data n A M s T b z D u → K * errorSize n M T ≤ (n.sqrt:ℝ) := by
  filter_upwards [short (6*K),eventually_ge_atTop (6*K),eventually_ge_atTop 600] with C h k hc
  intro n A M s T b z D u r a
  have v : C * deficit n ≤ n.sqrt := Nat.le_sqrt.mpr (by rw [← sq]; exact r.fails.le)
  have f : 6*K*(fringe T M).card ≤ n.sqrt := by
    by_cases e : (fringe T M).Nonempty
    · obtain ⟨p,hp⟩ := e
      have sub : fringe T M ⊆ window n M.sqrt (deficit n) :=
        fun q m => (a.in_window r hc q m).2
      exact (Nat.mul_le_mul_left _ (card_le_card sub)).trans
        (h n _ _ r.big (a.in_window r hc p hp).1 v)
    · simp [not_nonempty_iff_eq_empty.mp e]
  have v' := (Nat.mul_le_mul_right _ k).trans v
  have t : K*(deficit n+2+3*(fringe T M).card) ≤ n.sqrt := by
    have l := Nat.mul_le_mul_left K (deficit_pos n r.pos)
    nlinarith
  unfold errorSize
  exact_mod_cast t

theorem residual_of_sieves (short : ShortIntervals) (rough : RoughQuotients) :
    ResidualEstimates := by
  obtain ⟨L,lp,lists⟩ := rough
  obtain ⟨H,bound⟩ := uniform_width
  unfold ResidualEstimates
  filter_upwards [allowance_small,error_small short 2000000000,error_small short (22*L),
    error_small short (1200*(1+L^2)),eventually_ge_atTop 3000,
    eventually_ge_atTop (200*H),eventually_ge_atTop L] with C al e0 e1 e2 hc hH hL
  intro n A M s r _ T b z D u a
  have sub : A ⊆ Ioc 0 M := fun i m => mem_Ioc.mpr
    ⟨(show 0 < 2 by decide).trans_le (r.bound i m).1,(r.bound i m).2⟩
  have nm := card_le_card sub
  rw [r.size,Nat.card_Ioc,Nat.sub_zero] at nm
  have cr : C ≤ n.sqrt := Nat.le_sqrt.mpr (by rw [← sq]; exact r.big.le)
  have sr := Nat.sqrt_le_sqrt nm
  have nr := Nat.sqrt_le_self n
  have hm : 2401 ≤ M := by omega
  have pr : ∀ p ∈ T.primeFactors, Nat.Prime p := fun _ m => (Nat.mem_primeFactors.mp m).1
  obtain ⟨costLe,_,remLe,exLe⟩ := a.remainders r (by omega) hm
  specialize e0 n A M s T b z D u r a
  specialize e1 n A M s T b z D u r a
  specialize e2 n A M s T b z D u r a
  push_cast at e0 e1 e2
  have l := Nat.cast_le (α := ℝ) |>.mpr (hH.trans cr)
  push_cast at l
  have sr' := Nat.cast_le (α := ℝ) |>.mpr sr
  have nn : 0 ≤ errorSize n M T := by unfold errorSize; positivity
  let k := n.sqrt / 100
  have loc : Local T.primeFactors z M k := by
    intro p m j h
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 100)).mpr
    have a1 := bound _ z M s p j pr a.prices.unit m h
    have a2 : ((M/p^j:ℕ):ℝ)*100 ≤ n.sqrt := by linarith
    exact_mod_cast a2
  have small : k < M.sqrt := by unfold k;omega
  have cheap : 1000 * cost T.primeFactors z M s ≤ (M.sqrt:ℝ) := by linarith
  have cap : SmallMass T.primeFactors z M := fun d dp f =>
    small_mass_bound _ z M s k d pr (fun p m => (a.prices.unit p m).1) loc dp f small cheap
  have bsum := bright_sum _ z M (by omega) pr a.prices.unit cap
  have sp : 0 < (M.sqrt:ℝ) := by exact_mod_cast (by omega : 0 < M.sqrt)
  obtain ⟨w,hw,ab⟩ := lists _ z M s (by omega) pr a.prices.unit cap (by
    apply le_of_mul_le_mul_left _ sp
    have v := mul_le_mul_of_nonneg_left (bsum.trans (show _ ≤ 22 * errorSize n M T by linarith))
      (Nat.cast_nonneg (α := ℝ) L)
    linarith)
  have ls := build_lists ab
  rw [max_eq_left hw] at ls
  refine ⟨k,L,sites w M s,by unfold k;omega,fun p m j _ h => loc p m j (by linarith),ls,
    al n A M s T b z D u k r a loc small cheap,?_⟩
  have er : allowance n M T D u - shortfall A T.primeFactors z b ≤ errorSize n M T := by
    unfold allowance errorSize
    linarith [a.residual_bound r (by omega) hm]
  exact (mul_le_mul_of_nonneg_left er (by positivity)).trans e2

theorem squareRootLaw_of_sieves (short : ShortIntervals) (rough : RoughQuotients) :
    SquareRootLaw := squareRootLaw_of_balance (residual_of_sieves short rough)

end
end Erdos708.IntegralBound.Root

/-! ## Sift Short -/

namespace Erdos708.IntegralBound.Root
open Finset Filter Real
noncomputable section
open scoped Classical

theorem root_cut (D R : ℕ) (dp : 1 ≤ D) (rp : 1 ≤ R) :
    ∃ z : ℕ, 1 ≤ z ∧ z^D ≤ R ∧ R < (z+1)^D := by
  let z := Nat.findGreatest (fun n => n^D ≤ R) R
  refine ⟨z,Nat.le_findGreatest rp (by simpa using rp),
    Nat.findGreatest_spec (P := fun n => n^D ≤ R) (m := 1) rp (by simpa using rp),?_⟩
  by_contra! h
  have b := (Nat.le_self_pow (by omega : D ≠ 0) (z+1)).trans h
  have e : z+1 ≤ z := Nat.le_findGreatest b h
  omega

theorem log_scale (n L z : ℕ) (lo : 2 ≤ z) (lp : 1 ≤ L)
    (hn : 1 ≤ n) (hi : n.sqrt < (z+1)^(2*L)) :
    log (2*n) ≤ 10*L*log z := by
  have b : n ≤ z^(8*L) := by
    have s := Nat.lt_succ_sqrt n
    refine s.le.trans ((Nat.mul_le_mul hi hi).trans ?_)
    rw [← sq,← pow_mul]
    have a := Nat.pow_le_pow_left (show z+1 ≤ z^2 by nlinarith) (2*L*2)
    rw [← pow_mul,show 2*(2*L*2)=8*L by ring] at a
    exact a
  have l : 2*n ≤ z^(10*L) := by
    have d := (lo.trans (Nat.le_self_pow (by omega : 2*L ≠ 0) z))
    rw [show 10*L=2*L+8*L by omega,pow_add]
    exact Nat.mul_le_mul d b
  have q := log_le_log (by positivity : (0:ℝ) < ↑(2*n:ℕ))
    (by exact_mod_cast l : (↑(2*n:ℕ):ℝ) ≤ (z:ℝ)^(10*L))
  rw [log_pow] at q
  push_cast at q
  exact q

theorem prime_window (L n R d z : ℕ) (sv : SieveRange L) (lp : 1 ≤ L)
    (zp : 2 ≤ z) (np : 1 ≤ n) (hi : n.sqrt < (z+1)^(2*L)) :
    (window n R d).card ≤ 5*z^L + 400*L*d := by
  let x : ℝ := 20*d*log (2*n)
  let N := z^L + ⌊x⌋₊ + 1
  let s := R-N
  have sub : window n R d ⊆ Ioc 0 z ∪ sift z s N := by
    intro p m
    obtain ⟨m,l⟩ := mem_filter.mp m
    obtain ⟨u,pr⟩ := Nat.mem_primesLE.mp m
    by_cases b : p ≤ z
    · exact mem_union.mpr (Or.inl (mem_Ioc.mpr ⟨pr.pos,b⟩))
    have e : (R:ℝ)-p < N := by
      have f : ⌊x⌋₊+1 ≤ N := by unfold N; omega
      exact (l.trans_lt (Nat.lt_floor_add_one x)).trans_le (by exact_mod_cast f)
    have v : R < N+p := by exact_mod_cast (sub_lt_iff_lt_add.mp e)
    refine mem_union.mpr (Or.inr (mem_filter.mpr ⟨mem_Ioc.mpr (by unfold s; have := pr.pos; omega),?_⟩))
    intro q h dv
    obtain ⟨qz,pq⟩ := Nat.mem_primesLE.mp h
    exact b ((((Nat.dvd_prime pr).mp dv).resolve_left pq.ne_one) ▸ qz)
  have h := (card_le_card sub).trans (card_union_le _ _)
  simp only [Nat.card_Ioc,tsub_zero] at h
  have u := (sv z s N (by omega) (by unfold N; omega)).2
  have l := log_scale n L z zp lp np hi
  have v := vol_pos z
  have xp : 0 ≤ x := by
    have e : (1:ℝ) ≤ 2*n := by exact_mod_cast (show 1 ≤ 2*n by omega)
    unfold x
    exact mul_nonneg (by positivity) (log_nonneg e)
  have w : (N:ℝ) ≤ (z:ℝ)^L+20*d*(10*L*log z)+1 := by
    unfold N
    push_cast
    exact add_le_add_left (add_le_add_right ((Nat.floor_le xp).trans
      (mul_le_mul_of_nonneg_left l (by positivity))) _) _
  have b : (z:ℝ) ≤ (z:ℝ)^L := by exact_mod_cast Nat.le_self_pow (by omega : L ≠ 0) z
  have a : (2:ℝ) ≤ z := by exact_mod_cast zp
  have f : ((window n R d).card:ℝ) ≤ z+(↑(sift z s N).card:ℝ) := by exact_mod_cast h
  suffices ((window n R d).card:ℝ) ≤ 5*(z:ℝ)^L+400*L*d by exact_mod_cast this
  linarith [mul_le_mul_of_nonneg_right w v.le,vol_one z,
    mul_le_mul_of_nonneg_left (vol_one z) (by positivity : (0:ℝ) ≤ (z:ℝ)^L),
    mul_le_mul_of_nonneg_left (vol_log z (by omega)) (by positivity : (0:ℝ) ≤ (L:ℝ)*d)]



theorem short_intervals : ShortIntervals := by
  obtain ⟨L,lp,sv⟩ := sieve_range
  intro K
  filter_upwards [eventually_ge_atTop (2^(2*L)),eventually_ge_atTop ((10*K)^2),
    eventually_ge_atTop (800*K*L)] with C c1 c2 c3
  intro n R d cn _ cd
  have cr := Nat.le_sqrt.mpr (show C*C ≤ n by rw [← sq]; exact cn.le)
  have np : 1 ≤ n := by omega
  obtain ⟨z,_,lo,hi⟩ := root_cut (2*L) n.sqrt (by omega) (by have := Nat.two_pow_pos (2*L); omega)
  have zp : 2 ≤ z := by
    by_contra! bad
    exact hi.not_ge ((Nat.pow_le_pow_left bad (2*L)).trans (c1.trans cr))
  have l := prime_window L n R d z sv lp zp np hi
  have o : 10*K*z^L ≤ n.sqrt := by
    rw [mul_comm 2 L,pow_mul] at lo
    rcases le_total (10*K) (z^L) with a|a
    · exact (Nat.mul_le_mul_right _ a).trans (by rw [← sq]; exact lo)
    exact (Nat.mul_le_mul_left _ a).trans (by rw [← sq]; exact c2.trans cr)
  have p := (Nat.mul_le_mul_right d c3).trans cd
  exact (Nat.mul_le_mul_left K l).trans (by linarith)

theorem squareRootLaw_of_rough (rough : RoughQuotients) : SquareRootLaw :=
  squareRootLaw_of_sieves short_intervals rough

end
end Erdos708.IntegralBound.Root
