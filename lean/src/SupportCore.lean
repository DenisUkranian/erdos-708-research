import SPResult

/-!
# Equivalent core bounds and the distinct-prime range
-/

/-! ## Prime Drop -/

/-! A prime row can be deleted while reducing the interval length to the
new source maximum. The same left endpoint is used for both intervals. -/
namespace Erdos708.IntegralBound
open Finset

theorem drop_prime_row (A : Finset ℕ) (M s p : ℕ) (hn : 2 ≤ A.card)
    (hp : p ∈ A) (pp : p.Prime) (bound : ∀ a ∈ A, 2 ≤ a ∧ a ≤ M) :
    ∃ (A' : Finset ℕ) (M' : ℕ), A'.card+1 = A.card ∧ M' ∈ A' ∧
      (∀ a ∈ A', 2 ≤ a ∧ a ≤ M') ∧ M' ≤ M ∧ tau A M s ≤ tau A' M' s + 1 := by
  let T := A.erase p
  have sub : T ⊆ A := erase_subset _ _
  have size : T.card + 1 = A.card := card_erase_add_one hp
  have ne : T.Nonempty := card_pos.mp (by omega)
  let m := T.max' ne
  have top : m ∈ T := T.max'_mem ne
  have small : m ≤ M := (bound m (sub top)).2
  have src : ∀ a ∈ T, 2 ≤ a ∧ a ≤ m := fun a h =>
    ⟨(bound a (sub h)).1, T.le_max' a h⟩
  refine ⟨T,m,size,top,src,small,?_⟩
  obtain ⟨C,ci,cs,d⟩ := tau_attained T m s src
  have wide : C ⊆ Ioc s (s+M) := ci.trans (Ioc_subset_Ioc_right (Nat.add_le_add_left small _))
  have nz : ∀ b ∈ Ioc s (s+M), b ≠ 0 := fun b h =>
    (Nat.zero_le s |>.trans_lt (mem_Ioc.mp h).1).ne'
  obtain ⟨B,bi,d',bs⟩ := pay_remaining _ _ _ _ nz wide (full_supply_finset A M s bound)
    (prod_dvd_prod_of_subset T A (fun a => a) sub) d
  have tn : (∏ a ∈ T, a) ≠ 0 := prod_ne_zero_iff.mpr
    (fun a h => by have := (src a h).1; omega)
  have prod : p * (∏ a ∈ T, a) = ∏ a ∈ A, a := mul_prod_erase A (fun a => a) hp
  have unit : p.primeFactorsList.length = 1 := ArithmeticFunction.cardFactors_apply_prime pp
  rw [← prod,mul_omega pp.ne_zero tn,unit] at bs
  dsimp only at bs
  exact (Nat.sInf_le (s := coverSizes A M s) (m := B.card) ⟨B,bi,rfl,d'⟩).trans (by omega)

#print axioms drop_prime_row
end Erdos708.IntegralBound

/-! ## Common Prime -/

/-! A common prime factor can be removed from all composite source
numbers. To lift a cover, first enlarge it to at least the source size,
then multiply its sites by that prime. -/
namespace Erdos708.IntegralBound
open Finset

theorem common_prime_reduction (A : Finset ℕ) (M s p : ℕ) (hM : M ∈ A)
    (bound : ∀ a ∈ A, 2 ≤ a ∧ a ≤ M) (hp : p.Prime) (div : ∀ a ∈ A, p ∣ a)
    (comp : ∀ a ∈ A, ¬ a.Prime) :
    ∃ (A' : Finset ℕ) (M' s' : ℕ), A'.card = A.card ∧ M' ∈ A' ∧
      (∀ a ∈ A', 2 ≤ a ∧ a ≤ M') ∧ M' < M ∧
      tau A M s ≤ max A.card (tau A' M' s') := by
  let A' := A.image (fun a => a/p)
  have inj : Set.InjOn (fun a => a/p) ↑A := by
    intro a ha b hb eq
    exact (Nat.mul_div_cancel' (div a ha)).symm.trans
      ((congrArg (p * ·) eq).trans (Nat.mul_div_cancel' (div b hb)))
  have card : A'.card = A.card := card_image_of_injOn inj
  have bound' (b : ℕ) (hb : b ∈ A') : 2 ≤ b ∧ b ≤ M/p := by
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hb
    obtain ⟨lo,hi⟩ := bound a ha
    refine ⟨?_,Nat.div_le_div_right hi⟩
    have pos := Nat.div_pos (Nat.le_of_dvd (show 0 < a by omega) (div a ha)) hp.pos
    by_contra! h
    have eq := Nat.mul_div_cancel' (div a ha)
    rw [show a/p = 1 by omega,mul_one] at eq
    exact comp a ha (eq ▸ hp)
  have smaller := Nat.div_lt_self (show 0 < M by have := bound M hM; omega) hp.one_lt
  refine ⟨A',M/p,s/p,card,mem_image_of_mem _ hM,bound',smaller,?_⟩
  obtain ⟨B,hB,bcard,cover⟩ := tau_attained A' (M/p) (s/p) bound'
  have size : A.card ≤ (Ioc (s/p) (s/p+M/p)).card := by
    have sub : A' ⊆ Ioc 0 (M/p) := by
      intro a ha
      have := bound' a ha
      exact mem_Ioc.mpr ⟨by omega,this.2⟩
    have n := card_le_card sub
    rw [Nat.card_Ioc,card] at n
    rw [Nat.card_Ioc]
    omega
  obtain ⟨C,hBC,hC,ccard⟩ := exists_subsuperset_card_eq hB (le_max_right A.card B.card)
    (max_le size (card_le_card hB))
  have liftInj : Set.InjOn (fun x => p*x) ↑C :=
    fun _ _ _ _ eq => Nat.eq_of_mul_eq_mul_left hp.pos eq
  have interval : C.image (fun x => p*x) ⊆ Ioc s (s+M) := by
    intro b hb
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hb
    obtain ⟨lo,hi⟩ := mem_Ioc.mp (hC hx)
    rw [mem_Ioc,mul_comm]
    exact ⟨(Nat.div_lt_iff_lt_mul hp.pos).mp lo,
      (Nat.le_div_iff_mul_le hp.pos).mp (hi.trans Nat.div_add_div_le_add_div)⟩
  have source : (∏ a ∈ A, a) = p^A.card * ∏ b ∈ A', b := by
    calc
      _ = ∏ a ∈ A, p*(a/p) := prod_congr rfl fun a ha => (Nat.mul_div_cancel' (div a ha)).symm
      _ = _ := by unfold A'; rw [prod_mul_distrib,prod_const,prod_image inj]
  apply Nat.sInf_le (s := coverSizes A M s)
  refine ⟨_,interval,?_,?_⟩
  · rw [card_image_of_injOn liftInj,ccard,bcard]
  · rw [source,prod_image liftInj,prod_mul_distrib,prod_const]
    have cnt : A.card ≤ C.card := ccard.symm ▸ le_max_left _ _
    exact Nat.mul_dvd_mul (Nat.pow_dvd_pow p cnt)
      (cover.trans (prod_dvd_prod_of_subset B C id hBC))

#print axioms common_prime_reduction
end Erdos708.IntegralBound

/-! ## Shift Tau -/

/-! Translation by a multiple of the source product preserves each
cover size. Thus the starting point can be reduced to one period. -/
namespace Erdos708.IntegralBound
open Finset

private theorem shift_prod (Z : ℕ) (B : Finset ℕ) (f : ℕ → ℕ)
    (h : ∀ b ∈ B, b ≡ f b [MOD Z]) :
    (∏ b ∈ B, b) ≡ (∏ b ∈ B, f b) [MOD Z] := by
  induction B using Finset.induction_on with
  | empty => rw [prod_empty,prod_empty]
  | @insert b B hb ih =>
    rw [prod_insert hb, prod_insert hb]
    exact (h b (mem_insert_self _ _)).mul (ih fun x hx => h x (mem_insert_of_mem hx))

private theorem tau_translate (A : Finset ℕ) (M s t : ℕ)
    (bound : ∀ a ∈ A, 2 ≤ a ∧ a ≤ M)
    (eq : s ≡ t [MOD ∏ a ∈ A, a]) : tau A M t ≤ tau A M s := by
  obtain ⟨B,sub,size,dv⟩ := tau_attained A M s bound
  let f := fun x : ℕ => t + (x-s)
  have inj : Set.InjOn f (B : Set ℕ) := by
    intro x hx y hy same
    have bx := (mem_Ioc.mp (sub hx)).1
    have by' := (mem_Ioc.mp (sub hy)).1
    unfold f at same
    omega
  apply Nat.sInf_le (s := coverSizes A M t)
  refine ⟨B.image f,?_,(card_image_of_injOn inj).trans size,?_⟩
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    have bx := mem_Ioc.mp (sub hx)
    rw [mem_Ioc]
    unfold f
    omega
  · rw [prod_image inj]
    have congr := shift_prod (∏ a ∈ A, a) B f (fun b hb => by
      have lo := (mem_Ioc.mp (sub hb)).1
      simpa only [f, Nat.add_sub_of_le lo.le] using eq.add_right (b-s))
    exact (congr.dvd_iff dvd_rfl).mp dv

theorem tau_residue (A : Finset ℕ) (M s : ℕ) (bound : ∀ a ∈ A, 2 ≤ a ∧ a ≤ M) :
    tau A M s = tau A M (s % (∏ a ∈ A, a)) := by
  have eq := Nat.mod_modEq s (∏ a ∈ A, a)
  exact le_antisymm (tau_translate A M _ _ bound eq) (tau_translate A M _ _ bound eq.symm)

#print axioms tau_residue
end Erdos708.IntegralBound

/-! ## Root Core -/

/-!
Equivalent formulations of the saving on restricted input families.
-/
namespace Erdos708.IntegralBound
open Finset Filter

/-- All source rows are composite, with no prime dividing every row.
The interval and shift are bounded in terms of n and the source product. -/
def CoreInstance (A : Finset ℕ) (M s : ℕ) : Prop :=
  M ∈ A ∧ (∀ a ∈ A, 2 ≤ a ∧ a ≤ M) ∧
  (∀ a ∈ A, ¬ a.Prime) ∧ (¬ ∃ p : ℕ, p.Prime ∧ ∀ a ∈ A, p ∣ a) ∧
  2*A.card < M + sqrtSaving A.card ∧ M < (2*A.card)^5 ∧
  2*A.card + 2*A.card.sqrt < totalOmega A ∧ s < ∏ a ∈ A, a

def CoreBound (K : ℕ) : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ (A : Finset ℕ) (M s : ℕ), A.card = n →
    CoreInstance A M s → tau A M s + n.sqrt/K ≤ 2*n

private def target (K N n : ℕ) := min (n-N) (n.sqrt/K)

private theorem target_step (K N n : ℕ) (hk : 8 ≤ K) :
    target K N (n+1) ≤ target K N n + 1 := by
  have kp : 0 < K := by omega
  have h : (n+1).sqrt ≤ n.sqrt+1 := by
    have a := Nat.lt_succ_sqrt n
    simp only [Nat.succ_eq_add_one] at a
    by_contra! b
    have := Nat.mul_self_lt_mul_self b
    have := Nat.sqrt_le (n+1)
    omega
  have step : (n+1).sqrt / K ≤ n.sqrt / K + 1 := by
    apply Nat.le_of_lt_succ
    apply (Nat.div_lt_iff_lt_mul kp).mpr
    have h1 := (Nat.div_lt_iff_lt_mul kp).mp (Nat.lt_succ_self (n.sqrt/K))
    simp only [Nat.succ_eq_add_one] at h1
    rw [Nat.succ_mul]
    omega
  unfold target
  omega

private theorem target_bound (K N n : ℕ) (hk : 8 ≤ K) (hn : 0 < n) :
    target K N n ≤ sqrtSaving n := by
  have h : n ≤ 64 * (sqrtSaving n)^2 :=
    (sqrtSaving_spec n hn _).mp le_rfl
  have hl : n.sqrt ≤ 8 * sqrtSaving n := by
    by_contra! bad
    nlinarith [Nat.mul_self_lt_mul_self bad, Nat.sqrt_le n]
  have hdiv : n.sqrt / K ≤ n.sqrt / 8 := Nat.div_le_div_left hk (by decide)
  unfold target
  omega

theorem core_lift (K N : ℕ) (hk : 8 ≤ K) (hN : 4096 ≤ N)
    (core : ∀ n ≥ N, ∀ (A : Finset ℕ) (M s : ℕ), A.card = n →
      CoreInstance A M s → tau A M s + n.sqrt/K ≤ 2*n)
    (A : Finset ℕ) (M s : ℕ) (hM : M ∈ A) (bound : ∀ a ∈ A, 2 ≤ a ∧ a ≤ M) :
    tau A M s + min (A.card-N) (A.card.sqrt/K) ≤ 2*A.card := by
  have hn := card_pos.mpr (show A.Nonempty from ⟨M,hM⟩)
  change tau A M s + target K N A.card ≤ 2*A.card
  by_cases low : A.card ≤ N
  · have up : tau A M s ≤ g A.card := (g_isGreatest _ hn).2 ⟨A,M,s,rfl,hM,bound,rfl⟩
    have := g_lt_two_mul_unconditional A.card hn
    unfold target
    omega
  by_cases ready : KnownRange A M
  · have := tau_known A M s hn bound ready
    have := target_bound K N A.card hk hn
    omega
  by_cases few : totalOmega A ≤ 2*A.card + 2*A.card.sqrt
  · have := sqrt_omega_extended A M s (by omega) bound few
    have := target_bound K N A.card hk hn
    omega
  by_cases comp : ∀ a ∈ A, ¬ a.Prime
  case neg =>
    push Not at comp
    obtain ⟨p,hp,pp⟩ := comp
    obtain ⟨A',M',c,hm,b,le,up⟩ := drop_prime_row A M s p (by omega) hp pp bound
    have prev := core_lift K N hk hN core A' M' s hm b
    change tau A' M' s + target K N A'.card ≤ 2*A'.card at prev
    have step := target_step K N A'.card hk
    rw [c] at step
    omega
  by_cases common : ∃ p : ℕ, p.Prime ∧ ∀ a ∈ A, p ∣ a
  · obtain ⟨p,pp,d⟩ := common
    obtain ⟨A',M',s',c,hm,b,lt,up⟩ := common_prime_reduction A M s p hM bound pp d comp
    have prev := core_lift K N hk hN core A' M' s' hm b
    rw [c] at prev
    unfold target
    omega
  have pos := prod_pos (s := A) (f := fun i => i) (fun a ha => show 0 < a by
    have := bound a ha
    omega)
  rw [tau_residue A M s bound]
  have inst : CoreInstance A M (s % ∏ a ∈ A, a) := by
    unfold KnownRange at ready
    push Not at ready
    exact ⟨hM,bound,comp,common,by omega,by omega,by omega,Nat.mod_lt _ pos⟩
  have := core A.card (by omega) A M _ rfl inst
  unfold target
  omega
termination_by A.card + M
decreasing_by all_goals omega

theorem core_iff_eventual (K : ℕ) (hk : 8 ≤ K) :
    CoreBound K ↔ ∀ᶠ n : ℕ in atTop, g n + n.sqrt/K ≤ 2*n := by
  constructor
  · intro h
    obtain ⟨N,hN⟩ := eventually_atTop.mp h
    filter_upwards [eventually_ge_atTop (2*(max N 4096))] with n hn
    have hp : 0 < n := by omega
    obtain ⟨A,M,s,c,m,b,e⟩ := (g_isGreatest n hp).1
    have cl := core_lift K (max N 4096) hk (le_max_right _ _)
      (fun i hi => hN i ((le_max_left _ _).trans hi)) A M s m b
    rw [c,e] at cl
    have sml : n.sqrt ≤ n := by nlinarith [Nat.sqrt_le n]
    have : n.sqrt/K ≤ n.sqrt/8 := Nat.div_le_div_left hk (by decide)
    omega
  · intro h
    filter_upwards [h,eventually_ge_atTop 1] with n hn hp
    intro A M s c ins
    have up : tau A M s ≤ g n := (g_isGreatest n hp).2 ⟨A,M,s,c,ins.1,ins.2.1,rfl⟩
    exact (Nat.add_le_add_right up _).trans hn

theorem requested_iff_core : RequestedBound ↔ CoreBound 20000000 := by
  rw [core_iff_eventual _ (by decide)]
  constructor
  · intro h
    filter_upwards [h] with n hn
    unfold requestedSaving at hn
    omega
  · intro h
    filter_upwards [h,eventually_ge_atTop (40000000*40000000)] with n hn lo
    have t : 40000000 ≤ n.sqrt := Nat.le_sqrt.mpr lo
    unfold requestedSaving
    omega

theorem squareRootLaw_iff_core : SquareRootLaw ↔ ∃ K : ℕ, 8 ≤ K ∧ CoreBound K := by
  rw [squareRootLaw_iff]
  constructor
  · rintro ⟨C,hC⟩
    refine ⟨C+8,by omega,(core_iff_eventual _ (by omega)).mpr ?_⟩
    filter_upwards [eventually_ge_atTop 1] with n hn
    have h : n.sqrt ≤ (C+8)*deficit n := by
      by_contra! bad
      have a := Nat.mul_self_lt_mul_self bad
      have b : C*(deficit n)^2 ≤ ((C+8)*deficit n)^2 := by
        rw [mul_pow]
        exact Nat.mul_le_mul_right _ (by nlinarith)
      nlinarith [Nat.sqrt_le n,hC n hn]
    have d : n.sqrt / (C+8) ≤ deficit n := by
      have : n.sqrt / (C+8) ≤ (C+8)*deficit n/(C+8) := Nat.div_le_div_right h
      rwa [Nat.mul_div_cancel_left _ (by omega)] at this
    have := g_lt_two_mul_unconditional n hn
    unfold deficit at d
    omega
  · rintro ⟨K,hk,core⟩
    obtain ⟨N,hN⟩ := eventually_atTop.mp ((core_iff_eventual _ hk).mp core)
    refine ⟨max N ((2*K)^2), fun n hn => ?_⟩
    have dp := deficit_pos n hn
    by_cases big : N ≤ n
    · have ub : n.sqrt/K ≤ deficit n := by
        have := hN n big
        unfold deficit
        omega
      have s : n.sqrt < (deficit n+1)*K :=
        (Nat.div_lt_iff_lt_mul (by omega : 0 < K)).mp (by omega)
      have up : n.sqrt+1 ≤ (2*K)*deficit n := by
        have t := Nat.mul_le_mul_right K (show deficit n+1 ≤ 2*deficit n by omega)
        nlinarith
      calc
        n ≤ (n.sqrt+1)^2 := by rw [pow_two]; exact (Nat.lt_succ_sqrt n).le
        _ ≤ ((2*K)*deficit n)^2 := Nat.pow_le_pow_left up 2
        _ ≤ _ := by rw [mul_pow]; exact Nat.mul_le_mul_right _ (le_max_right _ _)
    · exact le_trans ((le_of_not_ge big).trans (le_max_left _ _))
        (Nat.le_mul_of_pos_right _ (pow_pos dp _))

#print axioms requested_iff_core
#print axioms squareRootLaw_iff_core
end Erdos708.IntegralBound

/-! ## Power Labels -/

/-! A label stores a prime and its full exponent in a source row.
Adding the value one allows the same pair count for prime powers. -/
namespace Erdos708.IntegralBound
open Finset

def powerLabels (P : Finset ℕ) (M : ℕ) :=
  (P ×ˢ Icc 1 (Nat.log 2 M)).filter (fun x => x.1^x.2 ≤ M)

theorem power_labels (R : Finset ℕ) (M : ℕ)
    (bound : ∀ a ∈ R, 2 ≤ a ∧ a ≤ M) (rank : ∀ a ∈ R, a.primeFactors.card ≤ 2) :
    R.card ≤ ((powerLabels (R.biUnion Nat.primeFactors) M).card + 1) ^ 2 := by
  let L := powerLabels (R.biUnion Nat.primeFactors) M
  let val := fun x : ℕ × ℕ => x.1 ^ x.2
  let W := insert 1 (L.image val)
  have sub : R ⊆ (W ×ˢ W).image (fun x => x.1 * x.2) := by
    intro a ha
    obtain ⟨lo,hi⟩ := bound a ha
    have nz : a ≠ 0 := by omega
    have label (p : ℕ) (hp : p ∈ a.primeFactors) : p ^ a.factorization p ∈ W := by
      obtain ⟨pr,dvd,_⟩ := Nat.mem_primeFactors.mp hp
      have size : p ^ a.factorization p ≤ M :=
        (Nat.le_of_dvd (Nat.pos_of_ne_zero nz)
          ((pr.pow_dvd_iff_le_factorization nz).mpr le_rfl)).trans hi
      have exp : a.factorization p ≤ Nat.log 2 M :=
        Nat.le_log_of_pow_le (by decide) ((Nat.pow_le_pow_left pr.two_le _).trans size)
      apply mem_insert_of_mem
      refine mem_image.mpr ⟨(p,a.factorization p),?_,rfl⟩
      exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_biUnion.mpr ⟨a,ha,hp⟩,
        mem_Icc.mpr ⟨pr.factorization_pos_of_dvd nz dvd,exp⟩⟩,size⟩
    have prod := Nat.prod_factorization_pow_eq_self nz
    rw [Nat.prod_factorization_eq_prod_primeFactors] at prod
    have cases : a.primeFactors.card = 0 ∨ a.primeFactors.card = 1 ∨
        a.primeFactors.card = 2 := by have := rank a ha; omega
    rcases cases with h|h|h
    · rw [card_eq_zero.mp h,prod_empty] at prod
      omega
    · obtain ⟨p,eq⟩ := card_eq_one.mp h
      rw [eq,prod_singleton] at prod
      exact mem_image.mpr ⟨(p ^ a.factorization p,1),
        mem_product.mpr ⟨label p (by simp [eq]),mem_insert_self _ _⟩,
        (mul_one _).trans prod⟩
    · obtain ⟨p,q,ne,eq⟩ := card_eq_two.mp h
      rw [eq,prod_pair ne] at prod
      exact mem_image.mpr ⟨(p ^ a.factorization p,q ^ a.factorization q),
        mem_product.mpr ⟨label p (by simp [eq]),label q (by simp [eq])⟩,prod⟩
  have size : W.card ≤ L.card + 1 :=
    (card_insert_le _ _).trans (Nat.add_le_add_right card_image_le 1)
  refine (card_le_card sub).trans (card_image_le.trans ?_)
  rw [card_product,pow_two]
  exact Nat.mul_le_mul size size

#print axioms power_labels
end Erdos708.IntegralBound

/-! ## Power Log -/

/-! An explicit dyadic estimate for a fourth root times a logarithm. -/
namespace Erdos708.IntegralBound
open Finset Filter

private theorem dyadic_fourth_power (j : ℕ) (hj : 128 ≤ j) :
    4*(80*(j+1))^4 ≤ 2^j := by
  induction j, hj using Nat.le_induction with
  | base => decide
  | succ j hj ih =>
    have factor : (80*(j+1+1))^4 ≤ 2*(80*(j+1))^4 := by
      have h := Nat.pow_le_pow_left (show 8*(80*(j+1+1)) ≤ 9*(80*(j+1)) by omega) 4
      rw [mul_pow,mul_pow 9] at h
      omega
    rw [pow_succ 2 j]
    omega

theorem power_log_small (n M : ℕ) (hn : 2^128 ≤ n) (hM : M < (2*n)^5) :
    16 * (2*n).sqrt.sqrt * (Nat.log 2 M) ≤ n.sqrt := by
  let j := Nat.log 2 (2*n)
  have pos : 2*n ≠ 0 := by omega
  have hj : 128 ≤ j := (Nat.le_log_iff_pow_le (by decide : 1 < 2) pos).mpr (by omega)
  have hm : Nat.log 2 M ≤ 5*(j+1) := by
    by_cases z : M = 0
    · simp [z]
    apply le_of_lt
    rw [Nat.log_lt_iff_lt_pow (by decide : 1 < 2) z,Nat.mul_comm 5,pow_mul]
    exact hM.trans_le (Nat.pow_le_pow_left
      (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (2*n)).le 5)
  have small : 2*(16*Nat.log 2 M)^4 ≤ n := by
    have low := Nat.pow_le_pow_left (show 16*Nat.log 2 M ≤ 80*(j+1) by omega) 4
    have hi := (dyadic_fourth_power j hj).trans (Nat.pow_log_le_self 2 pos)
    omega
  have root : (2*n).sqrt.sqrt^4 ≤ 2*n := by
    rw [show (4 : ℕ) = 2*2 by decide,pow_mul]
    exact (Nat.pow_le_pow_left (show (2*n).sqrt.sqrt^2 ≤ (2*n).sqrt from
      by rw [pow_two]; exact Nat.sqrt_le _) 2).trans (by rw [pow_two]; exact Nat.sqrt_le _)
  rw [Nat.le_sqrt,← pow_two]
  apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
  calc
    _ = (16 * Nat.log 2 M)^4 * (2*n).sqrt.sqrt^4 := by ring
    _ ≤ (16 * Nat.log 2 M)^4 * (2*n) := Nat.mul_le_mul_left _ root
    _ = 2*(16 * Nat.log 2 M)^4 * n := by ring
    _ ≤ n^2 := by rw [pow_two]; exact Nat.mul_le_mul_right n small

#print axioms power_log_small
end Erdos708.IntegralBound

/-! ## Power Bound -/

/-! Count rows with at most two distinct prime factors in terms of
the number of available prime bases. -/
namespace Erdos708.IntegralBound
open Finset

theorem label_bound (P : Finset ℕ) (M n : ℕ) (hM : M < (2*n)^5)
    (hp : ∀ p ∈ P, p.Prime) :
    (powerLabels P M).card ≤ 19*P.card + (2*n).sqrt.sqrt * Nat.log 2 M := by
  let X := P ×ˢ Icc 1 19
  let Y := Icc 1 (2*n).sqrt.sqrt ×ˢ Icc 1 (Nat.log 2 M)
  have sub : powerLabels P M ⊆ X ∪ Y := by
    rintro ⟨p,j⟩ hx
    obtain ⟨h,v⟩ := mem_filter.mp hx
    obtain ⟨ph,jh⟩ := mem_product.mp h
    dsimp at ph jh v
    by_cases small : j ≤ 19
    · exact mem_union_left _ (mem_product.mpr ⟨ph,mem_Icc.mpr ⟨(mem_Icc.mp jh).1,small⟩⟩)
    have pos := (hp p ph).pos
    have w : (p^4)^5 ≤ (2*n)^5 := by
      rw [← pow_mul]
      exact (Nat.pow_le_pow_right pos (by omega : 4*5 ≤ j)).trans (v.trans hM.le)
    have z := (Nat.pow_le_pow_iff_left (by decide : 5 ≠ 0)).mp w
    have le : p ≤ (2*n).sqrt.sqrt := by
      rw [Nat.le_sqrt,Nat.le_sqrt]
      convert z using 1
      ring
    exact mem_union_right _ (mem_product.mpr ⟨mem_Icc.mpr ⟨pos,le⟩,jh⟩)
  have card := (card_le_card sub).trans (card_union_le X Y)
  simp only [X,Y,card_product,Nat.card_Icc,Nat.add_sub_cancel] at card
  simpa [Nat.mul_comm 19] using card

theorem rank_two_few (B P : Finset ℕ) (M n : ℕ) (hn : 256 ≤ n.sqrt)
    (bound : ∀ a ∈ B, 2 ≤ a ∧ a ≤ M) (hM : M < (2*n)^5)
    (hlog : 16*(2*n).sqrt.sqrt * Nat.log 2 M ≤ n.sqrt)
    (rank : ∀ a ∈ B, a.primeFactors.card ≤ 2)
    (sub : B.biUnion Nat.primeFactors ⊆ P) (few : P.card ≤ 4*(n.sqrt/256)) :
    4 * B.card ≤ n := by
  have hp : ∀ p ∈ B.biUnion Nat.primeFactors, p.Prime := by
    intro p ph
    obtain ⟨a,_,ha⟩ := mem_biUnion.mp ph
    exact Nat.prime_of_mem_primeFactors ha
  have small : 2*((powerLabels (B.biUnion Nat.primeFactors) M).card + 1) ≤ n.sqrt := by
    have := label_bound _ M n hM hp
    have := card_le_card sub
    rw [Nat.mul_assoc] at hlog
    omega
  calc
    4*B.card ≤ 4*((powerLabels (B.biUnion Nat.primeFactors) M).card+1)^2 :=
      Nat.mul_le_mul_left 4 (power_labels B M bound rank)
    _ = (2*((powerLabels (B.biUnion Nat.primeFactors) M).card+1))^2 := by ring
    _ ≤ n.sqrt^2 := Nat.pow_le_pow_left small 2
    _ ≤ n := by rw [pow_two]; exact Nat.sqrt_le _

#print axioms rank_two_few
end Erdos708.IntegralBound

/-! ## Power Split -/

/-! Separate prime powers supported outside the rows with at least two prime bases. -/
namespace Erdos708.IntegralBound
open Finset

theorem power_split (A : Finset ℕ) (M : ℕ) (bound : ∀ a ∈ A, 2 ≤ a ∧ a ≤ M) :
    ∃ (L R B : Finset ℕ),
      L ⊆ A ∧ (∀ a ∈ L, a.primeFactors.card ≤ 1) ∧
      (∀ a ∈ L, ∀ b ∈ A \ L, Nat.Coprime a b) ∧
      R ⊆ A ∧ (∀ a ∈ R, 2 ≤ a.primeFactors.card) ∧
      B ⊆ A ∧ (∀ a ∈ B, a.primeFactors.card ≤ 2) ∧
      B.biUnion Nat.primeFactors ⊆ R.biUnion Nat.primeFactors ∧
      3*A.card ≤ (∑ a ∈ A, a.primeFactors.card) + 3*(L.card+B.card) := by
  classical
  let R := A.filter (fun a => 2 ≤ a.primeFactors.card)
  let P := R.biUnion Nat.primeFactors
  let L := A.filter (fun a => a.primeFactors.card ≤ 1 ∧ Disjoint a.primeFactors P)
  let B := A.filter (fun a => a ∉ L ∧ a.primeFactors.card ≤ 2)
  have ls : L ⊆ A := filter_subset _ _
  have bs : B ⊆ A := filter_subset _ _
  have nz (a : ℕ) (ha : a ∈ A) : a ≠ 0 := by have := (bound a ha).1; omega
  -- If a row outside L has only one prime base, membership of any
  -- one of its prime bases in P forces all of them into P.
  have supported (a : ℕ) (ha : a ∈ A) (outside : a ∉ L) : a.primeFactors ⊆ P := by
    intro p hp
    by_cases high : 2 ≤ a.primeFactors.card
    · exact mem_biUnion.mpr ⟨a,mem_filter.mpr ⟨ha,high⟩,hp⟩
    have low : a.primeFactors.card ≤ 1 := by omega
    have meet : ¬Disjoint a.primeFactors P :=
      fun h => outside (mem_filter.mpr ⟨ha,low,h⟩)
    obtain ⟨q,hq,mem⟩ := not_disjoint_iff.mp meet
    rwa [card_le_one.mp low p hp q hq]
  refine ⟨L,R,B,ls,fun _ h => (mem_filter.mp h).2.1,?_,filter_subset _ _,
    fun _ h => (mem_filter.mp h).2,bs,fun _ h => (mem_filter.mp h).2.2,?_,?_⟩
  · intro a ha b hb
    obtain ⟨hb,nb⟩ := mem_sdiff.mp hb
    apply Nat.coprime_of_dvd
    intro p prime pa pb
    exact disjoint_left.mp (mem_filter.mp ha).2.2
      ((Nat.mem_primeFactors_of_ne_zero (nz a (ls ha))).mpr ⟨prime,pa⟩)
      (supported b hb nb ((Nat.mem_primeFactors_of_ne_zero (nz b hb)).mpr ⟨prime,pb⟩))
  · intro p hp
    obtain ⟨a,ha,mem⟩ := mem_biUnion.mp hp
    exact supported a (bs ha) (mem_filter.mp ha).2.1 mem
  · have each (a : ℕ) (ha : a ∈ A) :
        3 ≤ a.primeFactors.card + 3*((if a ∈ L then 1 else 0) + (if a ∈ B then 1 else 0)) := by
      by_cases l : a ∈ L
      · simp only [if_pos l]; omega
      by_cases low : a.primeFactors.card ≤ 2
      · have b : a ∈ B := mem_filter.mpr ⟨ha,l,low⟩
        simp only [if_pos b]; omega
      omega
    have sum := sum_le_sum each
    have l : A.filter (fun a => a ∈ L) = L := by
      ext a
      exact mem_filter.trans ⟨And.right,fun h => ⟨ls h,h⟩⟩
    have b : A.filter (fun a => a ∈ B) = B := by
      ext a
      exact mem_filter.trans ⟨And.right,fun h => ⟨bs h,h⟩⟩
    rw [sum_const, smul_eq_mul, mul_comm A.card, sum_add_distrib, ← mul_sum,
      sum_add_distrib, sum_boole, sum_boole, l, b, Nat.cast_id, Nat.cast_id] at sum
    exact sum

#print axioms power_split
end Erdos708.IntegralBound

/-! ## Isolated Powers -/

/-! Each row in a family of prime powers costs at most one site on
average. When the prime bases of the family are disjoint from those
of all remaining rows, the two covers may overlap freely. -/
namespace Erdos708.IntegralBound
open Finset

theorem isolated_saving (A L : Finset ℕ) (M s : ℕ)
    (bound : ∀ a ∈ A, 2 ≤ a ∧ a ≤ M) (sub : L ⊆ A)
    (low : ∀ a ∈ L, a.primeFactors.card ≤ 1)
    (sep : ∀ a ∈ L, ∀ b ∈ A \ L, Nat.Coprime a b) :
    tau A M s + L.card ≤ 2*A.card := by
  have hL : L ⊆ Ioc 0 M := by
    intro a ha
    obtain ⟨lo,hi⟩ := bound a (sub ha)
    exact mem_Ioc.mpr ⟨by omega,hi⟩
  obtain ⟨C,csub,ccard,_,cdiv⟩ :=
    Erdos708.IntervalLevelCover.coverByDistinctPrimeFactors L s M hL
  have small : C.card ≤ L.card := by
    simpa using ccard.trans (sum_le_sum low)
  have rest : ∃ B ⊆ Ioc s (s+M), B.card ≤ 2*(A \ L).card ∧
      (∏ b ∈ A \ L, b) ∣ (∏ x ∈ B, x) := by
    by_cases empty : A \ L = ∅
    · exact ⟨∅,empty_subset _,by simp,by simp [empty]⟩
    obtain ⟨B,hB,sz,dv⟩ := strict_cover (A \ L) M s
      (card_pos.mpr (nonempty_iff_ne_empty.mpr empty))
      (fun b hb => bound b (mem_sdiff.mp hb).1)
    exact ⟨B,hB,sz.le,dv⟩
  obtain ⟨B,bsub,bcard,bdiv⟩ := rest
  have cop : Nat.Coprime (∏ a ∈ L, a) (∏ b ∈ A \ L, b) :=
    Nat.Coprime.prod_left fun a ha => Nat.Coprime.prod_right (sep a ha)
  have cover : (∏ a ∈ A, a) ∣ (∏ x ∈ B ∪ C, x) := by
    rw [← prod_sdiff sub]
    exact cop.symm.mul_dvd_of_dvd_of_dvd
      (bdiv.trans (prod_dvd_prod_of_subset _ _ _ subset_union_left))
      (cdiv.trans (prod_dvd_prod_of_subset _ _ _ subset_union_right))
  have pay : tau A M s ≤ (B ∪ C).card := Nat.sInf_le (s := coverSizes A M s)
    ⟨B ∪ C,union_subset bsub csub,rfl,cover⟩
  have := card_union_le B C
  have := card_sdiff_add_card_eq_card sub
  omega

#print axioms isolated_saving
end Erdos708.IntegralBound

/-! ## Atom Lift -/

/-! A partial assignment of source-prime pairs can be extended at a cost of
at most one site per unassigned pair. -/
namespace Erdos708.IntegralBound
open Finset Erdos708.IntervalLevelCover Erdos708.PairCoverPipeline

theorem atom_lift (A : Finset ℕ) (M s : ℕ) (bound : ∀ a ∈ A, 2 ≤ a ∧ a ≤ M)
    (paid : Finset (ℕ × ℕ)) (sub : paid ⊆ atoms A) (f : ℕ × ℕ → ℕ)
    (site : ∀ x ∈ paid, f x ∈ Ioc s (s+M) ∧ x.1 ∣ f x)
    (inj : Set.InjOn (fun x => (f x, x.2)) ↑paid) :
    ∃ B ⊆ Ioc s (s+M), B.card + paid.card ≤ (paid.image f).card + (atoms A).card ∧
      (∏ a ∈ A, a) ∣ ∏ b ∈ B, b := by
  let bases := ((atoms A).image Prod.snd).filter Nat.Prime
  have hA : A ⊆ Ioc 0 M := by
    intro a ha
    have := bound a ha
    exact mem_Ioc.mpr (by omega)
  have hB : paid.image f ⊆ Ioc s (s+M) := by
    intro b hb
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hb
    exact (site x hx).1
  have pos : ∀ b ∈ Ioc s (s+M), b ≠ 0 := by
    intro b hb
    have := mem_Ioc.mp hb
    omega
  have credit (p : ℕ) (_ : p ∈ bases) (j : ℕ) :
      chargeCount paid Prod.snd (fun x => x.1.factorization x.2) p j ≤
        level (paid.image f) (fun b => b.factorization p) j := by
    unfold chargeCount level
    apply card_le_card_of_injOn f
    · intro x hx
      obtain ⟨hx,eq,level⟩ := mem_filter.mp hx
      have nz := pos _ (site _ hx).1
      have dvd := (site _ hx).2
      have le := (Nat.factorization_le_iff_dvd (ne_zero_of_dvd_ne_zero nz dvd) nz).mpr dvd
      refine mem_filter.mpr ⟨mem_image_of_mem _ hx,?_⟩
      rw [← eq]
      exact level.trans (le _)
    · intro x hx y hy eq
      obtain ⟨hx,px,_⟩ := mem_filter.mp hx
      obtain ⟨hy,py,_⟩ := mem_filter.mp hy
      exact inj hx hy (Prod.ext eq (px.trans py.symm))
  obtain ⟨B,hI,_,size,levels⟩ := coverFromCredits bases _ _ hB _ _ sub
    (fun p b => b.factorization p) Prod.snd (fun x => x.1.factorization x.2)
    (fun p hp j => atomCapacity hA s p j (mem_filter.mp hp).2) credit
  refine ⟨B,hI,?_,productOfLevelCover A B (fun a ha => (mem_Ioc.mp (hA ha)).1.ne')
    (fun b hb => pos _ (hI hb)) ?_⟩
  · rw [card_sdiff_of_subset sub] at size
    have := card_le_card sub
    omega
  · intro p hp j hj
    rw [← charge_eq_level A p j hj]
    by_cases h : p ∈ bases
    · exact levels p h j
    unfold chargeCount
    apply le_trans _ (Nat.zero_le _)
    apply Nat.le_of_eq
    apply card_eq_zero.mpr
    apply filter_false_of_mem
    intro x hx he
    exact h (mem_filter.mpr ⟨mem_image.mpr ⟨x,hx,he.1⟩,hp⟩)

#print axioms atom_lift
end Erdos708.IntegralBound

/-! ## Atom Sites -/

/-! Retain one representative per pair of a site and a prime label.
Every site reached by a row with two distinct prime factors has at least
two retained labels, even if several rows choose the same site. -/
namespace Erdos708.IntegralBound
open Finset Erdos708.IntervalLevelCover

private theorem atom_iff {A : Finset ℕ} {a p : ℕ} :
    (a,p) ∈ atoms A ↔ a ∈ A ∧ p ∈ a.primeFactors := by
  simp [atoms,mem_biUnion,mem_image]

private theorem representatives (R : Finset (ℕ × ℕ)) (k : ℕ × ℕ → ℕ × ℕ) :
    ∃ P ⊆ R, Set.InjOn k ↑P ∧ ∀ x ∈ R, ∃ y ∈ P, k y = k x := by
  have exists_rep : ∀ z ∈ R.image k, ∃ y ∈ R, k y = z := fun _ h => mem_image.mp h
  choose! rep hr eq using exists_rep
  refine ⟨(R.image k).image rep, ?_, ?_, ?_⟩
  · intro y hy
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
    exact hr z hz
  · intro a ha b hb h
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
    exact congrArg rep ((eq x hx).symm.trans (h.trans (eq y hy)))
  · intro x hx
    have h := mem_image_of_mem k hx
    exact ⟨_,mem_image_of_mem rep h,eq _ h⟩

theorem atom_sites (A R : Finset ℕ) (M s : ℕ)
    (bound : ∀ a ∈ A, 2 ≤ a ∧ a ≤ M) (sub : R ⊆ A)
    (rank : ∀ a ∈ R, 2 ≤ a.primeFactors.card) :
    ∃ (paid : Finset (ℕ × ℕ)) (f : ℕ × ℕ → ℕ), paid ⊆ atoms A ∧
      (∀ x ∈ paid, f x ∈ Ioc s (s+M) ∧ x.1 ∣ f x) ∧
      Set.InjOn (fun x => (f x, x.2)) ↑paid ∧
      (R.biUnion Nat.primeFactors).card + 2*(paid.image f).card ≤ 2*paid.card := by
  let f (x : ℕ × ℕ) := (s/x.1+1)*x.1
  let k (x : ℕ × ℕ) := (f x,x.2)
  obtain ⟨paid,inc,inj,sur⟩ := representatives (atoms R) k
  have label (a p : ℕ) (ha : a ∈ R) (hp : p ∈ a.primeFactors) :
      ∃ y ∈ paid, f y = f (a,p) ∧ y.2 = p := by
    obtain ⟨y,hy,e⟩ := sur (a,p) (atom_iff.mpr ⟨ha,hp⟩)
    exact ⟨y,hy,Prod.mk.inj e⟩
  refine ⟨paid,f,?_,?_,inj,?_⟩
  · rintro ⟨a,p⟩ h
    obtain ⟨ha,hp⟩ := atom_iff.mp (inc h)
    exact atom_iff.mpr ⟨sub ha,hp⟩
  · rintro ⟨a,p⟩ h
    obtain ⟨lo,hi⟩ := bound a (sub (atom_iff.mp (inc h)).1)
    refine ⟨mem_Ioc.mpr ⟨(Nat.div_lt_iff_lt_mul (by omega : 0 < a)).mp
      (Nat.lt_succ_self _),?_⟩,dvd_mul_left _ _⟩
    change (s/a+1)*a ≤ s+M
    rw [Nat.succ_mul]
    exact Nat.add_le_add (Nat.div_mul_le_self _ _) hi
  · have all : (R.biUnion Nat.primeFactors).card ≤ paid.card := by
      apply card_le_card_of_surjOn Prod.snd
      intro p hp
      obtain ⟨a,ha,hp⟩ := mem_biUnion.mp hp
      obtain ⟨y,hy,_,e⟩ := label a p ha hp
      exact ⟨y,hy,e⟩
    have two (t : ℕ) (ht : t ∈ paid.image f) :
        2 ≤ (paid.filter (fun x => f x = t)).card := by
      obtain ⟨⟨a,p⟩,h,rfl⟩ := mem_image.mp ht
      have ha := (atom_iff.mp (inc h)).1
      apply (rank a ha).trans
      apply card_le_card_of_surjOn Prod.snd
      intro q hq
      obtain ⟨y,hy,e,eq⟩ := label a q ha hq
      exact ⟨y,mem_filter.mpr ⟨hy,e⟩,eq⟩
    have cnt := sum_le_sum two
    have mp : Set.MapsTo f ↑paid ↑(paid.image f) := fun _ h => mem_image_of_mem f h
    rw [sum_const,smul_eq_mul,← card_eq_sum_card_fiberwise mp] at cnt
    omega

#print axioms atom_sites
end Erdos708.IntegralBound

/-! ## Support Saving -/

/-! A square-root saving that counts only distinct prime bases per source.
Large exponents cost no additional sites in this estimate. -/
namespace Erdos708.IntegralBound
open Finset Erdos708.IntervalLevelCover

def totalDistinct (A : Finset ℕ) := ∑ a ∈ A, a.primeFactors.card

def mixedPrimes (A : Finset ℕ) :=
  (A.filter fun a => 2 ≤ a.primeFactors.card).biUnion Nat.primeFactors

theorem support_credits (A R : Finset ℕ) (M s : ℕ)
    (bound : ∀ a ∈ A, 2 ≤ a ∧ a ≤ M) (sub : R ⊆ A)
    (rank : ∀ a ∈ R, 2 ≤ a.primeFactors.card) :
    2*tau A M s + (R.biUnion Nat.primeFactors).card ≤ 2*totalDistinct A := by
  obtain ⟨T,f,t,w,i,k⟩ := atom_sites A R M s bound sub rank
  obtain ⟨B,hB,c,d⟩ := atom_lift A M s bound T t f w i
  have u : tau A M s ≤ B.card :=
    Nat.sInf_le (s := coverSizes A M s) (m := B.card) ⟨B,hB,rfl,d⟩
  rw [card_atoms] at c
  unfold totalDistinct
  omega

theorem mixed_credit (A : Finset ℕ) (M s : ℕ) (bound : ∀ a ∈ A, 2 ≤ a ∧ a ≤ M) :
    2*tau A M s + (mixedPrimes A).card ≤ 2*totalDistinct A :=
  support_credits A _ M s bound (filter_subset _ _) (fun _ ha => (mem_filter.mp ha).2)

theorem saving256 (n : ℕ) (hn : 0 < n) : n.sqrt/256 ≤ sqrtSaving n := by
  have h : n ≤ 64 * (sqrtSaving n)^2 := (sqrtSaving_spec n hn _).mp le_rfl
  have hl : n.sqrt ≤ 8 * sqrtSaving n := by
    by_contra! bad
    nlinarith [Nat.mul_self_lt_mul_self bad, Nat.sqrt_le n]
  omega

theorem sqrt_distinct (A : Finset ℕ) (M s : ℕ) (hn : 2^128 ≤ A.card)
    (bound : ∀ a ∈ A, 2 ≤ a ∧ a ≤ M)
    (budget : totalDistinct A ≤ 2*A.card + A.card.sqrt/256) :
    tau A M s + A.card.sqrt/256 ≤ 2*A.card := by
  by_cases wide : (2*A.card)^5 ≤ M
  · have u := tau_known A M s (by omega) bound (Or.inl wide)
    have := saving256 A.card (by omega)
    omega
  obtain ⟨L,R,B,l,lo,sep,r,hi,b,rank,sub,count⟩ := power_split A M bound
  have alone := isolated_saving A L M s bound l lo sep
  have gain := support_credits A R M s bound r hi
  by_contra! bad
  have few : (R.biUnion Nat.primeFactors).card ≤ 4*(A.card.sqrt/256) := by omega
  have sm := rank_two_few B _ M A.card (Nat.le_sqrt.mpr (by omega))
    (fun a ha => bound a (b ha)) (lt_of_not_ge wide)
    (power_log_small _ _ hn (lt_of_not_ge wide)) rank sub few
  have := Nat.sqrt_le_self A.card
  change 3*A.card ≤ totalDistinct A + 3*(L.card+B.card) at count
  omega

#print axioms mixed_credit
#print axioms sqrt_distinct
end Erdos708.IntegralBound

/-! ## Support Range -/

/-! Combine the distinct-prime budget and the earlier ranges. -/
namespace Erdos708.IntegralBound
open Finset

def SupportRange (A : Finset ℕ) (M : ℕ) : Prop :=
  KnownRange A M ∨ totalOmega A ≤ 2*A.card + 2*A.card.sqrt ∨
  totalDistinct A ≤ 2*A.card + A.card.sqrt/256 ∨
  2*totalDistinct A + 2*(A.card.sqrt/256) ≤ 4*A.card + (mixedPrimes A).card

theorem tau_support (A : Finset ℕ) (M s : ℕ) (hn : 2^128 ≤ A.card)
    (bound : ∀ a ∈ A, 2 ≤ a ∧ a ≤ M) (ok : SupportRange A M) :
    tau A M s + A.card.sqrt/256 ≤ 2*A.card := by
  have h := saving256 A.card (by omega)
  rcases ok with a | b | c | d
  · have := tau_known A M s (by omega) bound a
    omega
  · have := sqrt_omega_extended A M s (by omega) bound b
    omega
  · exact sqrt_distinct A M s hn bound c
  · have := mixed_credit A M s bound
    omega

theorem requested_support (A : Finset ℕ) (M s : ℕ) (hn : 2^128 ≤ A.card)
    (bound : ∀ a ∈ A, 2 ≤ a ∧ a ≤ M) (ok : SupportRange A M) :
    tau A M s + requestedSaving A.card ≤ 2*A.card := by
  have := tau_support A M s hn bound ok
  have : 512 ≤ A.card.sqrt := Nat.le_sqrt.mpr (by omega)
  unfold requestedSaving
  omega

theorem sqrt_two_bases (A : Finset ℕ) (M s : ℕ) (hn : 2^128 ≤ A.card)
    (bound : ∀ a ∈ A, 2 ≤ a ∧ a ≤ M) (rank : ∀ a ∈ A, a.primeFactors.card ≤ 2) :
    tau A M s + A.card.sqrt/256 ≤ 2*A.card := by
  apply sqrt_distinct A M s hn bound
  have h : totalDistinct A ≤ ∑ _a ∈ A, 2 := sum_le_sum rank
  rw [sum_const, smul_eq_mul, Nat.mul_comm] at h
  omega

#print axioms tau_support
#print axioms requested_support
#print axioms sqrt_two_bases
end Erdos708.IntegralBound

/-! ## Support Core -/

/-! An equivalent residual family after removing the new ranges. -/
namespace Erdos708.IntegralBound
open Finset Filter

def ResidualInstance (A : Finset ℕ) (M s : ℕ) : Prop :=
  CoreInstance A M s ∧
  2*A.card + A.card.sqrt/256 < totalDistinct A ∧
  4*A.card + (mixedPrimes A).card < 2*totalDistinct A + 2*(A.card.sqrt/256)

def ResidualBound (K : ℕ) : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ (A : Finset ℕ) (M s : ℕ), A.card = n →
    ResidualInstance A M s → tau A M s + n.sqrt/K ≤ 2*n

theorem core_iff_residual (K : ℕ) (hk : 256 ≤ K) : CoreBound K ↔ ResidualBound K := by
  constructor
  · intro h
    filter_upwards [h] with n hn
    exact fun A M s c i => hn A M s c i.1
  · intro h
    filter_upwards [h,eventually_ge_atTop (2^128)] with n hn big
    rintro A M s rfl i
    by_cases ok : SupportRange A M
    · have u := tau_support A M s big i.2.1 ok
      have : A.card.sqrt/K ≤ A.card.sqrt/256 := Nat.div_le_div_left hk (by decide)
      omega
    unfold SupportRange at ok
    push Not at ok
    exact hn A M s rfl ⟨i,ok.2.2.1,ok.2.2.2⟩

theorem requested_iff_residual : RequestedBound ↔ ResidualBound 20000000 :=
  requested_iff_core.trans (core_iff_residual _ (by decide))

theorem squareRootLaw_iff_residual : SquareRootLaw ↔ ∃ K : ℕ, 256 ≤ K ∧ ResidualBound K := by
  rw [squareRootLaw_iff_core]
  constructor
  · rintro ⟨K,hK,h⟩
    refine ⟨max K 256, le_max_right _ _, (core_iff_residual _ (le_max_right _ _)).mp ?_⟩
    filter_upwards [h] with n hn
    intro A M s c i
    have hsmall : n.sqrt / max K 256 ≤ n.sqrt / K :=
      Nat.div_le_div_left (le_max_left _ _) (by omega)
    exact (Nat.add_le_add_left hsmall _).trans (hn A M s c i)
  · rintro ⟨K,hk,h⟩
    exact ⟨K,by omega,(core_iff_residual K hk).mpr h⟩

#print axioms requested_iff_residual
#print axioms squareRootLaw_iff_residual
end Erdos708.IntegralBound

/-! ## Support Law -/

/-! The square-root law for the support conditions. The lower witnesses
are inherited from KnownRange, and the upper bound uses tau_support. -/
namespace Erdos708.IntegralBound
open Finset Asymptotics Filter Real

theorem support_bounds (n : ℕ) (hn : 2^128 ≤ n) :
    2*(n:ℝ) - √(6*(n:ℝ)) + 1/2 < (gOn SupportRange n:ℝ) ∧
      gOn SupportRange n + n.sqrt/256 ≤ 2*n := by
  have hu : 2*n - n.sqrt/256 ∈ upperBounds (valuesOn SupportRange n) := by
    rintro k ⟨A,M,s,c,_,b,h,rfl⟩
    have cost := tau_support A M s (c.symm ▸ hn) b h
    rw [c] at cost
    change tau A M s ≤ 2*n - n.sqrt/256
    omega
  have hi : gOn SupportRange n ≤ 2*n - n.sqrt/256 := csSup_le' hu
  have mono : gOn KnownRange n ≤ gOn SupportRange n := by
    apply csSup_le'
    rintro k ⟨A,M,s,c,m,b,h,rfl⟩
    exact le_csSup (s := valuesOn SupportRange n) ⟨_,hu⟩
      ⟨A,M,s,c,m,b,Or.inl h,rfl⟩
  refine ⟨(known_bounds n (by omega)).1.trans_le (Nat.cast_le.mpr mono),?_⟩
  have := Nat.sqrt_le_self n
  omega

theorem squareRootLaw_support : SquareRootLawOn SupportRange := by
  have two (n : ℕ) (hn : 2^128 ≤ n) :
      √(n:ℝ) ≤ 512 * ‖2*(n:ℝ) - (gOn SupportRange n:ℝ)‖ ∧
      ‖2*(n:ℝ) - (gOn SupportRange n:ℝ)‖ ≤ √6 * √(n:ℝ) := by
    obtain ⟨lo,hi⟩ := support_bounds n hn
    have hs : 256 ≤ n.sqrt := Nat.le_sqrt.mpr (by omega)
    have fit : n.sqrt.succ ≤ 512*(n.sqrt/256) := by omega
    have sq : n ≤ (512*(n.sqrt/256))^2 :=
      ((Nat.lt_succ_sqrt n).le.trans (Nat.mul_le_mul fit fit)).trans_eq (pow_two _).symm
    let t := n.sqrt/256
    have cost : (gOn SupportRange n:ℝ) + t ≤ 2*(n:ℝ) := by exact_mod_cast hi
    have root : √(n:ℝ) ≤ 512*(t:ℝ) :=
      Real.sqrt_le_iff.mpr ⟨by positivity,by exact_mod_cast sq⟩
    rw [Real.norm_of_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) t] :
      0 ≤ 2*(n:ℝ) - (gOn SupportRange n:ℝ)), ← Real.sqrt_mul (by norm_num)]
    constructor <;> linarith
  constructor
  · apply IsBigO.of_bound √6
    filter_upwards [eventually_ge_atTop (2^128)] with n hn
    rw [Real.norm_of_nonneg (sqrt_nonneg _)]
    exact (two n hn).2
  · apply IsBigO.of_bound 512
    filter_upwards [eventually_ge_atTop (2^128)] with n hn
    rw [Real.norm_of_nonneg (sqrt_nonneg _)]
    exact (two n hn).1

#print axioms squareRootLaw_support
end Erdos708.IntegralBound
