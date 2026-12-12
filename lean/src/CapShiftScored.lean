import EntropyWeighted
import ScalarBelow

/-!
# Completing the comparison for short quotients
-/

/-! ## Cap Shift Scored Core -/

/-! A second estimate on F accumulated at long lengths. The old estimate
still handles low cutoffs and supplies the induction step for G. -/
namespace Erdos708.IntegralBound.CapShift
open Finset

def Scored : Prop :=
  ∀ (s t p : Nat) (ps : List Nat), ps.Nodup →
    (∀ q, q ∈ ps ↔ Nat.Prime q ∧ q < p) → 13 < p → t < p →
    1 ≤ t → t ≤ 300 → 1 + 2 * score t ≤ G ps s t

def Credited (r : Nat) := ∀ s N, 100000 ≤ N → r ≤ N+1 →
  1 + ((below r).map (tip N)).sum ≤ F (below r) s N

private theorem tip_paid (hc : Scored) (p N s : Nat) (pp : Nat.Prime p) (fit : p ≤ N)
    (hn : 100000 ≤ N) (g : Gained p) :
    tip N p ≤ 1/2 * G (below p) (s/p) (N/p) +
      1/4 * G (below p) (s/(p^2)) (N/(p^2)) - 1/4 := by
  have old := price_paid p N s pp fit g
  by_cases high : N/301 < p
  · have lp : N/p ≤ 300 := by
      have : N/p < 301 := (Nat.div_lt_iff_lt_mul pp.pos).mpr (by omega)
      omega
    have best := hc (s/p) (N/p) p _ (below_nd p) (fun q => mem_below q p) (by omega)
      (by omega) (Nat.div_pos fit pp.pos) lp
    have rest := (gains_zero_or_pos p g (s/(p^2)) (N/(p^2))).1
    simp only [tip,credit,if_pos high,if_neg (show ¬ p ≤ 3 by omega),sub_zero]
    split
    · next cheap =>
      rw [priceTail,if_neg (show ¬ p ≤ 3 by omega),if_neg (show ¬ N < 9 by omega),
        if_pos cheap,neg_zero] at old
      exact max_le old (by linarith)
    · linarith
  · have cheap : p ≤ N/3 := by omega
    apply le_trans _ old
    simp only [tip,credit,if_neg high,priceTail,if_neg (show ¬ N < 9 by omega),if_pos cheap]
    split_ifs <;> norm_num

private theorem credit_step (hc : Scored) (p : Nat) (pp : Nat.Prime p)
    (c : Credited p) (g : Gained p) : Credited (p+1) := by
  intro s N hn fit
  have recu := F_step s N p (s+N+2) (below p) pp
    (by simp [mem_below]) (fun q hq => ((mem_below q p).mp hq).1) (by omega)
  have tail := two_powers (s+N)
    (fun j => G (below p) (s/p^(j+1)) (N/p^(j+1))) 1 (by norm_num)
    (fun _ => (gains_zero_or_pos p g _ _).1)
  have payment := tip_paid hc p N s pp (by omega) hn g
  have old := c s N hn (by omega)
  simp only [below,if_pos pp,List.map_cons,List.sum_cons]
  simp only [Nat.zero_add,pow_one] at tail
  linarith

theorem nonnegative_F_scored (h : SmallArithmetic) (hl : Weighted)
    (s N r : Nat) (f : Paid r) (c : Credited r) : 0 ≤ F (below r) s N := by
  have full := fun p => mem_below p r
  have eq := source_eq (below r) r N full
  by_cases ex : ∃ q, Nat.Prime q ∧ r ≤ q ∧ q ≤ N
  · obtain ⟨q,pq,rq,qn⟩ := ex
    have cut : r ≤ N := rq.trans qn
    by_cases easy : N < 9 ∨ (below r).length < (scalarPrimes (N/3)).card + 2
    · have b : bill N r ≤ 1 := cheap_bill N r _ (below_nd r) full ⟨q,pq,rq,qn⟩ easy
      linarith [f s N (pq.pos.trans_le qn) (by omega)]
    have count : (scalarPrimes (N/3)).card + 2 ≤ (below r).length := by omega
    have lt : N/3 < r := by
      by_contra! small
      have inc : (below r).toFinset ⊆ scalarPrimes (N/3) := by
        intro p hp
        obtain ⟨pp,pr⟩ := (full p).mp (List.mem_toFinset.mp hp)
        exact scalarPrimes_mem.mpr ⟨pp,by omega⟩
      have le := card_le_card inc
      rw [List.toFinset_card_of_nodup (below_nd r)] at le
      omega
    by_cases big : 100000 ≤ N
    · exact (tip_sum hl N r big lt cut).trans (c s N big (by omega))
    have inc : (below r).toFinset ⊆ scalarPrimes N := by
      intro p hp
      obtain ⟨pp,pr⟩ := (full p).mp (List.mem_toFinset.mp hp)
      exact scalarPrimes_mem.mpr ⟨pp,by omega⟩
    have le := card_le_card inc
    rw [List.toFinset_card_of_nodup (below_nd r)] at le
    obtain ⟨k,hk,ok⟩ := h N (by omega) (by omega) (count.trans le)
    have m := line_shift s N r _ k (below_nd r) full (by omega) cut lt
      (scalarLine_mono hk count le ok)
    rw [eq] at m
    change _ ≤ W (below r) s N at m
    unfold F
    linarith
  · have z : (∑ i ∈ Ioc 0 N, mask (large r) (prob (below r)) i) = 0 := by
      apply sum_eq_zero
      intro i hi
      have ni : ¬ large r i := by
        rintro ⟨q,pq,rq,dq⟩
        have b := mem_Ioc.mp hi
        exact ex ⟨q,pq,rq,(Nat.le_of_dvd b.1 dq).trans b.2⟩
      simp [mask,ni]
    rw [eq] at z
    have nn : 0 ≤ W (below r) s N := sum_nonneg fun _ _ => prob_nn _ _
    unfold F
    linarith


theorem scored_induction (h : SmallArithmetic) (hl : Weighted) (hc : Scored) (r : Nat) :
    Paid r ∧ Gained r ∧ Credited r := by
  induction r with
  | zero =>
    refine ⟨?_,?_,?_⟩
    · intro s N hn _
      simp [bill, below, F_empty s N hn]
    · intro s N hn
      simp [below, gain, G_empty s N hn]
    · intro s N hn _
      simp [below, F_empty s N (by omega)]
  | succ p ih =>
    obtain ⟨f,g,c⟩ := ih
    by_cases pp : Nat.Prime p
    · exact ⟨f_induction p pp f g, g_induction p pp f g
        (fun s N => nonnegative_F_scored h hl s N p f c), credit_step hc p pp c g⟩
    have eq : below (p+1) = below p := by simp [below, pp]
    have h2 : p ≠ 2 := fun e => pp (e.symm ▸ Nat.prime_two)
    have h3 : p ≠ 3 := fun e => pp (e.symm ▸ Nat.prime_three)
    refine ⟨?_,?_,?_⟩
    · intro s N hn fit
      simp only [bill,eq]
      exact f s N hn (by omega)
    · intro s N hn
      have same : gain (p+1) N = gain p N := by
        simp only [gain, show 2 < p+1 ↔ 2 < p by omega, show 3 < p+1 ↔ 3 < p by omega]
      rw [same,eq]
      exact g s N hn
    · intro s N hn fit
      rw [eq]
      exact c s N hn (by omega)

theorem cutoff_of_scored (h : SmallArithmetic) (hl : Weighted) (hc : Scored) : Cutoff := by
  intro s N r ps nd full
  have perm := (List.perm_ext_iff_of_nodup nd (below_nd r)).mpr
    (fun p => by rw [mem_below, full])
  have eq : prob ps = prob (below r) := by
    funext i
    exact (perm.map (fun p => (1/2:ℚ)^(i.factorization p))).prod_eq
  rw [eq,source_eq _ r N (fun p => mem_below p r)]
  obtain ⟨f,_,c⟩ := scored_induction h hl hc r
  have pf := nonnegative_F_scored h hl s N r f c
  unfold F at pf
  change _ ≤ W (below r) s N
  linarith

theorem capped_of_scored (h : SmallArithmetic) (hl : Weighted) (hc : Scored) : CappedGap :=
  capped_of_cutoff (cutoff_of_scored h hl hc)

#print axioms capped_of_scored
end Erdos708.IntegralBound.CapShift

/-! ## Cap Shift Trunc -/

namespace Erdos708.IntegralBound.CapShift

def divBit (p x : Nat) : Nat := if x % p = 0 then 1 else 0

def trunc (x : Nat) : Nat :=
  128 / 2 ^ (divBit 2 x + divBit 4 x + divBit 8 x +
             divBit 3 x + divBit 9 x + divBit 5 x + divBit 7 x)

def half (p : Nat) (f : Nat → ℚ) (x : Nat) := if p ∣ x then f x / 2 else f x

end Erdos708.IntegralBound.CapShift

/-! ## Cap Shift Half -/

/-! Summing a halving step removes half the weight of the interval of quotients. -/
namespace Erdos708.IntegralBound.CapShift
open Finset

theorem half_window (s n q : Nat) (f : Nat → ℚ) (pos : 0 < q)
    (mul : ∀ i, f (q*i) = f i) :
    (∑ i ∈ Ioc s (s+n), half q f i) = (∑ i ∈ Ioc s (s+n), f i) -
      (∑ i ∈ Ioc (s/q) ((s+n)/q), f i) / 2 := by
  let J := Ioc (s/q) ((s+n)/q)
  have bij : multiples s n q = J.image (fun i => q*i) := by
    ext y
    simp only [multiples,J,mem_filter,mem_Ioc,mem_image]
    constructor
    · rintro ⟨⟨lo,up⟩,i,rfl⟩
      rw [mul_comm] at lo up
      exact ⟨i,⟨(Nat.div_lt_iff_lt_mul pos).mpr lo,(Nat.le_div_iff_mul_le pos).mpr up⟩,rfl⟩
    · rintro ⟨i,⟨lo,up⟩,rfl⟩
      refine ⟨?_,dvd_mul_right _ _⟩
      rw [mul_comm]
      exact ⟨(Nat.div_lt_iff_lt_mul pos).mp lo,(Nat.le_div_iff_mul_le pos).mp up⟩
  have inj : Set.InjOn (fun i => q*i) ↑J :=
    fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left pos h
  have eq : tally s n q f = ∑ i ∈ Ioc (s/q) ((s+n)/q), f i := by
    rw [tally,bij,sum_image inj]
    exact sum_congr rfl fun i _ => mul i
  rw [← eq,tally,multiples,sum_filter,sum_div,← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  unfold half
  split <;> ring

#print axioms half_window
end Erdos708.IntegralBound.CapShift

/-! ## Cap Shift Trunc Bound -/

/-! Seven prime-power layers with period 2520, followed by the first
layers of 11 and 13, give a pointwise upper bound. -/
namespace Erdos708.IntegralBound.CapShift

private def layers (x : Nat) := divBit 2 x + divBit 4 x + divBit 8 x +
  divBit 3 x + divBit 9 x + divBit 5 x + divBit 7 x

private theorem bit_le (p x : Nat) : divBit p x ≤ 1 := by
  unfold divBit
  split <;> omega

private theorem trunc_eq (x : Nat) : (trunc x : ℚ) / 128 = (1/2:ℚ) ^ layers x := by
  have le : layers x ≤ 7 := by
    unfold layers
    have := bit_le 2 x
    have := bit_le 4 x
    have := bit_le 8 x
    have := bit_le 3 x
    have := bit_le 9 x
    have := bit_le 5 x
    have := bit_le 7 x
    omega
  have eq : trunc x * 2 ^ layers x = 128 := Nat.div_mul_cancel (Nat.pow_dvd_pow 2 le)
  rw [one_div_pow, div_eq_div_iff (by norm_num) (by positivity),one_mul]
  exact_mod_cast eq

private theorem half_eq (p x : Nat) (f : Nat → ℚ) :
    half p f x = (1/2:ℚ)^divBit p x * f x := by
  unfold half divBit
  simp only [Nat.dvd_iff_mod_eq_zero]
  split <;> ring

private theorem prob_sum (ps : List Nat) (x : Nat) :
    prob ps x = (1/2:ℚ)^(ps.map x.factorization).sum := by
  induction ps with
  | nil => simp [prob]
  | cons p ps ih =>
    simp only [prob,List.map_cons,List.prod_cons,List.sum_cons,pow_add] at ih ⊢
    rw [ih]

private theorem layer_count (x : Nat) (hx : 0 < x) :
    divBit 13 x + (divBit 11 x + layers x) ≤
      ([2,3,5,7,11,13].map x.factorization).sum := by
  have h (p k : Nat) (pp : Nat.Prime p) :
      divBit (p^k) x ≤ 1 ∧ (divBit (p^k) x = 0 ∨ k ≤ x.factorization p) := by
    refine ⟨bit_le _ _,?_⟩
    unfold divBit
    split
    · next dv => exact .inr ((pp.pow_dvd_iff_le_factorization hx.ne').mp
        (Nat.dvd_iff_mod_eq_zero.mpr dv))
    · exact .inl rfl
  have h2 := h 2 1 Nat.prime_two
  have h4 := h 2 2 Nat.prime_two
  have h8 := h 2 3 Nat.prime_two
  have l2 : divBit 2 x + divBit 4 x + divBit 8 x ≤ x.factorization 2 := by
    norm_num at h2 h4 h8
    omega
  clear h2 h4 h8
  have h3 := h 3 1 Nat.prime_three
  have h9 := h 3 2 Nat.prime_three
  have l3 : divBit 3 x + divBit 9 x ≤ x.factorization 3 := by
    norm_num at h3 h9
    omega
  clear h3 h9
  have h5 := h 5 1 (by decide)
  have h7 := h 7 1 (by decide)
  have h11 := h 11 1 (by decide)
  have h13 := h 13 1 (by decide)
  norm_num [layers] at *
  omega

theorem trunc_bound (x p : Nat) (ps : List Nat)
    (pr : ∀ q, q ∈ ps ↔ Nat.Prime q ∧ q < p) (lo : 13 < p) (hx : 0 < x) :
    prob ps x ≤ half 13 (half 11 (fun y => (trunc y : ℚ)/128)) x := by
  have sub : [2,3,5,7,11,13] ⊆ ps := by
    intro q hq
    apply (pr q).mpr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> exact ⟨by decide,by omega⟩
  obtain ⟨l,perm,inc⟩ := List.subperm_of_subset (by decide) sub
  rw [prob_sum,half_eq,half_eq,trunc_eq,← pow_add,← pow_add]
  apply pow_le_pow_of_le_one (by norm_num) (by norm_num)
  apply (layer_count x hx).trans
  rw [← (perm.map x.factorization).sum_eq]
  exact (inc.map x.factorization).sum_le_sum (fun _ _ => Nat.zero_le _)

#print axioms trunc_bound
end Erdos708.IntegralBound.CapShift

/-! ## Cap Shift Exact -/

/-! Small initial sums of the multiplicative weights. The 16-bit entries
are prefix sums in units of 1/256. A prime-divisor certificate verifies
the recurrence for their first differences through index 301. -/
namespace Erdos708.IntegralBound.CapShift
open Finset
open scoped Classical

/-- Packed initial sums, scaled by 256. Specified through index 301. -/
def scaledA (t : Nat) : Nat :=
  (100389513929614807271978348723411354812668468550492981754086752801771700999261408506969646566790107287324733038052134278146611796495446964207009991856738352862754173516021643532551606226864367140665163909576812389013350047603783456220664517862656985503290494313510141256698099972441841146069725111700103493081144393555561106422976861382269687721651234074947873443371860974285666329012619110755887177255334544037901110134604955352453026779175343486249531312873055206402963961081587516897413341640630551587561068557183713731136921960788183487850670239973766339538643648100387367515248962693464406293835948074565776921876037486933849026248148887387575046091872858310811345419366683097590178782777504012858078334629991395788171575366203084625537898195276450976745783811932919897403254531561774507576311573730754405448119966896068844252577883120592152192343215913768082068614898419608111996874166975912924493675149568804019172510859359629781585271611265138395457755249261092587121077556802634638798910976978162812963622518315015005496234867580315845712288117188871237528427581343897829855607044133284015785799870117934102636191427062535035236206760148334550981999965169810499817179107325908918473337558579276300767501673535895940990191403282395671556443679692750183468574304204948498970541428270044650839724437762782468230923510331592789248948346687217336317000357737555901431575005238678492473957671505516021230114420781367287892575159969311488273352279195648 >>> (16*t)) % 65536

private def firstDivisor (t : Nat) : Nat :=
  (2165716742312567388022284733460390919035546135392811952623763376417268822756906574485430012541000388856316722575125806036818982534231401385663007166956863911718660928237858295897466567744254701346400155701275519769594332453635715414722968576129885158579831586324451379507043923404127324043900527655232053896324427294838311431960426853203403247489763127504470691707577960512632767632955471025505212997586927249649862963737607718685824635029176509594719328208325651847193261419300475895415461322879997128475762205777367459964378850216454302972191600638274913656902259660430647168509356404522673112571867690616310727455459059849841055954385016763903340395225547545899991053053481363044384549978839741307811001131140701951226839083923756629943327285697475135755067486469139323854035325342981019816725066801954806596894720 >>> (9*t)) % 512

private def firstDiff (t : Nat) : Nat := scaledA t - scaledA (t-1)

private def checkA (t : Nat) : Bool :=
  let d := firstDivisor t
  (primeMask 301).testBit d && t % d == 0 &&
    scaledA t == scaledA (t-1) + firstDiff t &&
    2 * firstDiff t == firstDiff (t/d)

private theorem checkedA : (List.range 300).all (fun i => checkA (i+2)) = true := by
  decide +kernel

private theorem stepA (t : Nat) (lo : 2 ≤ t) (hi : t ≤ 301) :
    ∃ q : Nat, Nat.Prime q ∧ q ∣ t ∧ scaledA t = scaledA (t-1) + firstDiff t ∧
      2 * firstDiff t = firstDiff (t/q) := by
  have h := List.all_eq_true.mp checkedA (t-2) (List.mem_range.mpr (by omega))
  rw [Nat.sub_add_cancel lo] at h
  simp only [checkA,Bool.and_eq_true,beq_iff_eq,primeMask_bit] at h
  exact ⟨_,h.1.1.1.1,Nat.dvd_iff_mod_eq_zero.mpr h.1.1.2,h.1.2,h.2⟩

private theorem exactPrime (ps : List Nat) (nd : ps.Nodup)
    (q : Nat) (hq : Nat.Prime q) (m : q ∈ ps) : prob ps q = 1/2 := by
  have h : prob ps q = (∏ p ∈ ps.toFinset, (1/2 : ℚ) ^ (q.factorization p)) :=
    (List.prod_toFinset _ nd).symm
  rw [h,prod_eq_single_of_mem q (List.mem_toFinset.mpr m)]
  · rw [hq.factorization_self, pow_one]
  · intro p _ ne
    simp [hq.factorization, Ne.symm ne]

private theorem exactDiff (t p : Nat) (ps : List Nat) (nd : ps.Nodup)
    (pr : ∀ q, q ∈ ps ↔ Nat.Prime q ∧ q < p) (ltp : t < p)
    (lo : 1 ≤ t) (hi : t ≤ 301) :
    (firstDiff t : ℚ) / 256 = prob ps t := by
  induction t using Nat.strong_induction_on with
  | h t ih =>
    by_cases ht : t = 1
    · have one : prob ps 1 = 1 := by
        clear ih pr nd
        induction ps with
        | nil => rfl
        | cons a ps ih => simp [prob] at ih ⊢
      rw [ht,one,show firstDiff 1 = 256 by decide +kernel]
      norm_num
    obtain ⟨q,prime,dv,_,eq⟩ := stepA t (by omega) hi
    have m := (pr q).mpr ⟨prime,lt_of_le_of_lt (Nat.le_of_dvd lo dv) ltp⟩
    have ne := Nat.div_lt_self lo prime.one_lt
    have pos := Nat.div_pos (Nat.le_of_dvd lo dv) prime.pos
    have hmul := prob_mul ps q (t/q) prime.pos pos
    rw [Nat.mul_div_cancel' dv,exactPrime ps nd q prime m,
      ← ih (t/q) ne (by omega) pos (by omega),← eq] at hmul
    rw [hmul]
    push_cast
    ring

theorem exactA_eq (t p : Nat) (ps : List Nat) (nd : ps.Nodup)
    (pr : ∀ q, q ∈ ps ↔ Nat.Prime q ∧ q < p) (ltp : t < p) (hu : t ≤ 301) :
    (scaledA t : ℚ) / 256 = W ps 0 t := by
  unfold W
  rw [zero_add]
  induction t with
  | zero => simp [show scaledA 0 = 0 by decide +kernel]
  | succ t ih =>
    have inc : scaledA (t+1) = scaledA t + firstDiff (t+1) := by
      by_cases h : t = 0
      · subst t; decide +kernel
      obtain ⟨q,_,_,eq,_⟩ := stepA (t+1) (by omega) hu
      exact eq
    rw [inc, Nat.cast_add,add_div, ih (by omega) (by omega),
      exactDiff _ p ps nd pr ltp (by omega) hu,sum_Ioc_succ_top (by omega)]

theorem exact_A (t p : Nat) (ps : List Nat) (nd : ps.Nodup)
    (pr : ∀ q, q ∈ ps ↔ Nat.Prime q ∧ q < p) (ltp : t < p) (hu : t ≤ 300) :
    (scaledA t : ℚ) / 256 ≤ W ps 0 t :=
  (exactA_eq t p ps nd pr ltp (by omega)).le

theorem exactB_eq (t p : Nat) (ps : List Nat) (nd : ps.Nodup)
    (pr : ∀ q, q ∈ ps ↔ Nat.Prime q ∧ q < p) (ltp : t < p) (hu : t ≤ 301) :
    (scaledA t : ℚ) / 256 = B ps t := by
  rw [exactA_eq t p ps nd pr ltp hu, W, zero_add, B]
  apply sum_congr rfl
  intro i h
  obtain ⟨lo,hi⟩ := mem_Ioc.mp h
  have sm : smooth ps i :=
    fun q prime dv => (pr q).mpr ⟨prime,lt_of_le_of_lt ((Nat.le_of_dvd lo dv).trans hi) ltp⟩
  exact (if_pos sm).symm

theorem exact_B (t p : Nat) (ps : List Nat) (nd : ps.Nodup)
    (pr : ∀ q, q ∈ ps ↔ Nat.Prime q ∧ q < p) (ltp : t < p) (hu : t ≤ 300) :
    (scaledA t : ℚ) / 256 ≤ B ps t :=
  (exactB_eq t p ps nd pr ltp (by omega)).le

#print axioms exact_A
#print axioms exact_B
end Erdos708.IntegralBound.CapShift

/-! ## Cap Shift Pack -/

/-! Simultaneous verification of interval sums over all shifts of one period.
Each digit has 18 bits. The high bit records comparison with a given bound. -/
namespace Erdos708.IntegralBound.CapShift.Pack

def radix : Nat := 262144
def pad : Nat := 131072

def digit (x i : Nat) := x / radix^i % radix

def pack (w : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => w n * radix^n + pack w n

def mask : Nat := pack (fun _ => 1) 2520

theorem digit_add (x y i : Nat) (fit : ∀ j ≤ i, digit x j + digit y j < radix) :
    digit (x+y) i = digit x i + digit y i := by
  unfold digit at fit
  have div (j : Nat) (h : j ≤ i) : (x+y)/radix^j = x/radix^j + y/radix^j := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul,
        ← Nat.div_div_eq_div_mul, ih (by omega), Nat.add_div (by decide : 0 < radix),
        if_neg (not_le.mpr (fit j (by omega))),add_zero]
  unfold digit
  rw [div i le_rfl, Nat.add_mod, Nat.mod_eq_of_lt (fit i le_rfl)]

theorem digit_one (x i : Nat) (lt : x < radix) : digit (x*radix^i) i = x := by
  have pos : 0 < radix := by decide
  rw [digit,Nat.mul_div_cancel _ (pow_pos pos _),Nat.mod_eq_of_lt lt]

theorem digit_high (x i j : Nat) (lt : j < i) : digit (x*radix^i) j = 0 := by
  apply Nat.mod_eq_zero_of_dvd
  have h : radix^(j+1) ∣ x*radix^i :=
    dvd_mul_of_dvd_right (pow_dvd_pow _ lt) _
  obtain ⟨z,hz⟩ := h
  have pos : 0 < radix := by decide
  rw [hz,pow_succ,mul_assoc,Nat.mul_div_cancel_left _ (pow_pos pos _)]
  exact dvd_mul_right _ _

theorem pack_lt (w : Nat → Nat) (hw : ∀ i, w i < radix) (n : Nat) :
    pack w n < radix^n := by
  induction n with
  | zero => simp [pack]
  | succ n ih =>
    rw [pack,pow_succ,mul_comm (radix^n) radix]
    exact (Nat.add_lt_add_left ih _).trans_le (by
      rw [← Nat.succ_mul]
      exact Nat.mul_le_mul_right _ (hw n))

theorem digit_pack (w : Nat → Nat) (hw : ∀ i, w i < radix) (n i : Nat) (lt : i < n) :
    digit (pack w n) i = w i := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    have d : digit (pack w n) n = 0 := by
      rw [digit,Nat.div_eq_of_lt (pack_lt w hw n),Nat.zero_mod]
    rw [pack,digit_add]
    · by_cases e : i = n
      · rw [e,d,digit_one _ _ (hw n),add_zero]
      · rw [digit_high _ _ _ (by omega),zero_add,ih i (by omega)]
    intro j hj
    by_cases e : j = n
    · rw [e,d,digit_one _ _ (hw n),add_zero]
      exact hw n
    · rw [digit_high _ _ _ (by omega),zero_add,ih j (by omega)]
      exact hw j

theorem digit_mask (x i : Nat) (hx : x < radix) (hi : i < 2520) :
    digit (x*mask) i = x := by
  have hm (n : Nat) : x * pack (fun _ => 1) n = pack (fun _ => x) n := by
    induction n with
    | zero => simp [pack]
    | succ n ih => rw [pack,pack,mul_add,one_mul,ih]
  rw [mask,hm,digit_pack _ (fun _ => hx) _ _ hi]

theorem bit (x i : Nat) :
    x.testBit (17+18*i) = true ↔ pad ≤ digit x i := by
  have h := Nat.testBit_mod_two_pow (x / 2 ^ (18*i)) 18 17
  simp only [show (17:Nat) < 18 by decide,decide_true,Bool.true_and] at h
  rw [Nat.testBit_add,← h]
  · rw [Nat.testBit_eq_decide_div_mod_eq,decide_eq_true_eq]
    rw [pow_mul]
    change digit x i / pad % 2 = 1 ↔ pad ≤ digit x i
    have h := Nat.mod_lt (x/radix^i) (by decide : 0 < radix)
    unfold pad digit radix at *
    omega


theorem bit_indicator (i : Nat) (hi : i < 2520) :
    (pad*mask).testBit (17+18*i) = true := by
  rw [bit,digit_mask _ _ (by decide) hi]

def check (x lo hi : Nat) : Bool :=
  decide (lo ≤ pad ∧ hi < pad) &&
  ((x + (pad-lo)*mask) &&& (pad*mask) == pad*mask) &&
  ((x + (pad-hi-1)*mask) &&& (pad*mask) == 0)

theorem check_sound (x lo hi : Nat) (fit : ∀ i < 2520, digit x i < pad)
    (h : check x lo hi = true) (i : Nat) (ilt : i < 2520) :
    lo ≤ digit x i ∧ digit x i ≤ hi := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  obtain ⟨⟨⟨hl,hu⟩,h₁⟩,h₂⟩ := h
  have e (a : Nat) (ha : a ≤ pad) : digit (x+a*mask) i = digit x i + a := by
    have lt : a < radix := ha.trans_lt (by decide)
    rw [digit_add,digit_mask _ _ lt ilt]
    intro j hj
    rw [digit_mask _ _ lt (hj.trans_lt ilt)]
    have m := fit j (hj.trans_lt ilt)
    unfold pad radix at *
    omega
  have b₁ := congrArg (fun z : Nat => z.testBit (17+18*i)) h₁
  have b₂ := congrArg (fun z : Nat => z.testBit (17+18*i)) h₂
  simp only [Nat.testBit_and,bit_indicator i ilt,Bool.and_true, Nat.zero_testBit] at b₁ b₂
  rw [bit,e _ (Nat.sub_le _ _)] at b₁
  rw [← Bool.not_eq_true,bit,e _ (by omega)] at b₂
  omega

def row (z : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => row z n + z / radix^n

def counts (w : Nat → Nat) (i : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => counts w i n + w (i+n)

theorem counts_le (w : Nat → Nat) (hw : ∀ i, w i ≤ 128) (i n : Nat) :
    counts w i n ≤ 128*n := by
  induction n with
  | zero => simp [counts]
  | succ n ih =>
    rw [counts,Nat.mul_succ]
    exact Nat.add_le_add ih (hw _)

theorem row_digit (w : Nat → Nat) (hw : ∀ i, w i ≤ 128) (n : Nat) (hn : n ≤ 301)
    (i : Nat) (hi : i < 2520) : digit (row (pack w 2820) n) i = counts w i n := by
  induction n generalizing i with
  | zero => simp [digit,row,counts]
  | succ n ih =>
    have e (j : Nat) (hj : j < 2520) :
        digit (pack w 2820 / radix^n) j = w (j+n) := by
      unfold digit
      rw [Nat.div_div_eq_div_mul,← pow_add,Nat.add_comm n j]
      exact digit_pack w (fun k => (hw k).trans_lt (by decide)) _ _ (by omega)
    rw [row,counts,digit_add,e i hi,ih (by omega) _ hi]
    intro j hj
    rw [e j (by omega),ih (by omega) j (by omega)]
    have a := counts_le w hw j n
    have b := hw (j+n)
    unfold radix
    omega

end Erdos708.IntegralBound.CapShift.Pack

/-! ## Cap Shift Window -/

/-! Extremal sums of windows of lengths 0 through 301 for the truncated
2,3,5,7 weight, scaled by 128. The two tables are packed in base 65536.
Their bounds are checked against all shifts in the kernel. -/
namespace Erdos708.IntegralBound.CapShift
open Finset Pack

def winLo (n : Nat) : Nat :=
  0x439c437c430c42d442aa42784238421841ae41984144411c40c840c0405640363fe63fc03f6e3f5c3f0a3ef63e863e623e223e023da83d783d213d113cd43cb43c5a3c1a3bd83baa3b703b5c3aec3abc3a8a3a6a39fc39dc39903962392038fc38ac38a83852381c37c83794374a373436dd36a8367c364435f635e63598356a350034dc34ae347c342033f433aa338a3330332432ca32a83252324031e831c83162314830fd30c63090307e301c2fdc2fa92f7e2f542f342ec42e9c2e442e102dde2dbe2d5e2d342cda2cc22c6e2c5e2c042be42b962b5c2b1c2afc2aa62a822a3a29fe29c6299a2950291e28e628aa2885286a27ea27c62772274a271a26ea26812662263225fe25be25b22538251824b9249a2450243623ee23c0236c233622f022e0227c225c21fc21ea21b0218a2126210820a12076204c20321fbe1f9e1f6a1f4a1ee61ed61e651e501e0a1dca1d8e1d6e1d041cda1c961c6c1c4c1c2c1bcc1b921b4c1b161aea1ace1a661a2619e519bc196c194c18fe18e4187e185e1822180617a21782173c171416c2169c164e161815ec15ac156c155414fa14c8147a145a141a13fa138a136a1330130112c112b1123e121411c811a8114e113810d810b4107010300fe10fd90fa60f6c0f160ee40ea40e840e190df40dbc0d7c0d5c0d3c0cd00ca10c500c300bf10bd00b610b400b080ad90a7e0a6c0a0109e109990982093c091c08c208980839080c07e407c9076c072c06da06c106820664060a05f0058105540522050804a8047c0421040103cc03b00354033002e802a80268025001f001c801880150011000f000a000700040001800010000 / 65536^n % 65536

def winHi (n : Nat) : Nat :=
  0x449e442e441043de43a14368434842d442b842914260420e41dc41884180413240f240b04098402e400e3fba3f9a3f543f343ed63eb63e7c3e563df03dd23d7a3d423d1a3cfa3c983c783c1c3bfc3bd43b943b423b1a3ace3ab03a583a3839de39be3942393a38f838d038903880381537e837b8378637303708369836783658361835e835a93551353a350434d0347c345c340233e233a43366331c330032a832943240322031d83198312c311430ed30c0306430302fd22fa62f802f582f242ee42e8e2e7c2e2c2e082dac2d8c2d302d1a2cc22ca22c602c402bde2bba2b7a2b5a2b0a2ae02a7c2a4a2a1a2a0229962964290228fa28c228882852281227c627a8276a273c26ea26ae265a264e25fe25de25982574250e24fe249e247a2436241623ad238e2354232622e822a82258223221f821d8218e214e20f620d020a2207c200c1fec1fa61f961f3a1f1c1ecc1eac1e441e3a1ddc1dbc1d641d481cde1cc21c821c641c241be81b681b5a1b381af81aba1a9c1a2e1a0c19ce199c196a192a18d018c818841844180017e01782175a171216f2169e16841628161815c015a01546152814b014a01458143a13ea13c813581338130012d812921272121a11f4119a1178113411141094108c104610240fd60fbc0f620f2a0f080ee00e800e540de40dc80da40d640d160cf40ca80c840c500c180bd60b960b340b2c0af80abc0a600a5009d809b409740954092408f4088408700838080c07b807a40724070406c806a80670063005dc05b40570054404f004d4047c0468040c03fc03a403840322031002b402940244022801c801900150012000c000800000 / 65536^n % 65536

def winCheck (n : Nat) : Bool :=
  check (row (pack (fun i => trunc (i+1)) 2820) n) (winLo n) (winHi n)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 4000000 in
theorem all_windows : (List.range 302).all winCheck = true := by decide +kernel

theorem trunc_period (s i : Nat) : trunc (s%2520+i) = trunc (s+i) := by
  have b (d : Nat) (h : d ∣ 2520) : divBit d (s%2520+i) = divBit d (s+i) := by
    unfold divBit
    rw [Nat.add_mod, Nat.mod_mod_of_dvd s h,← Nat.add_mod]
  unfold trunc
  rw [b 2 (by decide),b 4 (by decide),b 8 (by decide),b 3 (by decide),
    b 9 (by decide),b 5 (by decide),b 7 (by decide)]

theorem trunc_mul {q : Nat} (h : Nat.Coprime 2520 q) (i : Nat) :
    trunc (q*i) = trunc i := by
  have b (d : Nat) (hd : d ∣ 2520) : divBit d (q*i) = divBit d i := by
    unfold divBit
    simp only [← Nat.dvd_iff_mod_eq_zero,
      (Nat.Coprime.of_dvd_left hd h).dvd_mul_left]
  unfold trunc
  rw [b 2 (by decide),b 4 (by decide),b 8 (by decide),b 3 (by decide),
    b 9 (by decide),b 5 (by decide),b 7 (by decide)]

def shortWeight (x : Nat) := (trunc x : ℚ) / 128

theorem windows (s n : Nat) (hn : n ≤ 301) :
    (winLo n : ℚ) / 128 ≤ (∑ i ∈ Ioc s (s+n), shortWeight i) ∧
    (∑ i ∈ Ioc s (s+n), shortWeight i) ≤ (winHi n : ℚ) / 128 := by
  let w := fun i => trunc (i+1)
  have hw (i : Nat) : w i ≤ 128 := Nat.div_le_self _ _
  have fit (i : Nat) (hi : i < 2520) : digit (row (pack w 2820) n) i < pad := by
    rw [row_digit _ hw n hn i hi]
    apply (counts_le w hw i n).trans_lt
    unfold pad
    omega
  have h := List.all_eq_true.mp all_windows n (List.mem_range.mpr (by omega))
  have m := Nat.mod_lt s (by decide : 0 < 2520)
  have res := check_sound _ _ _ fit h (s%2520) m
  rw [row_digit _ hw n hn _ m] at res
  have eq (k : Nat) : (∑ i ∈ Ioc s (s+k), shortWeight i) =
      (counts w (s%2520) k : ℚ) / 128 := by
    induction k with
    | zero => simp [counts]
    | succ k ih =>
      rw [← Nat.add_assoc, sum_Ioc_succ_top (by omega),ih,counts,Nat.cast_add,add_div]
      unfold w shortWeight
      rw [Nat.add_assoc,Nat.add_assoc,trunc_period]
  rw [eq]
  exact ⟨div_le_div_of_nonneg_right (Nat.cast_le.mpr res.1) (by norm_num),
    div_le_div_of_nonneg_right (Nat.cast_le.mpr res.2) (by norm_num)⟩

end Erdos708.IntegralBound.CapShift

/-! ## Cap Shift Score -/

namespace Erdos708.IntegralBound.CapShift

/-- The second correction uses the shorter interval of quotients by 13.
It accounts for possible overlap with multiples of 11. -/
def maxWindow (n : Nat) : ℚ :=
  (winHi n : ℚ)/128 - (winLo (n/11) : ℚ)/256 -
    max 0 ((winLo (n/13) : ℚ)/128 - (winHi ((n/13+10)/11) : ℚ)/256) / 2

def scoreTest (t : Nat) : Bool :=
  decide (1 + 2 * score t ≤ (scaledA t : ℚ) / 128 - maxWindow (t+1))

set_option maxRecDepth 32000 in
set_option maxHeartbeats 4000000 in
theorem score_table : (List.range' 1 300).all scoreTest = true := by decide +kernel

theorem score_at (t : Nat) (ht : 1 ≤ t) (hu : t ≤ 300) :
    1 + 2 * score t ≤ (scaledA t : ℚ) / 128 - maxWindow (t+1) := by
  have h : t ∈ List.range' 1 300 := List.mem_range'_1.mpr (by omega)
  exact of_decide_eq_true (List.all_eq_true.mp score_table t h)

end Erdos708.IntegralBound.CapShift

/-! ## Cap Shift Gain Proof -/

/-! Lower bound for the G contribution at each quotient length 1 through 300.
The two extra primes are included by passing to intervals of quotients. -/
namespace Erdos708.IntegralBound.CapShift
open Finset

private theorem short_nn (x : Nat) : 0 ≤ shortWeight x := by
  unfold shortWeight
  positivity

private theorem half_nn (x : Nat) : 0 ≤ half 11 shortWeight x := by
  unfold half
  split
  · exact div_nonneg (short_nn _) (by norm_num)
  · exact short_nn _

private theorem eleven_eq (s n : Nat) :
    (∑ i ∈ Ioc s (s+n), half 11 shortWeight i) =
      (∑ i ∈ Ioc s (s+n), shortWeight i) -
      (∑ i ∈ Ioc (s/11) ((s+n)/11), shortWeight i) / 2 := by
  apply half_window _ _ _ _ (by decide)
  intro i
  unfold shortWeight
  rw [trunc_mul (by decide : Nat.Coprime 2520 11)]

private theorem eleven_hi (s n : Nat) (hn : n ≤ 301) :
    (∑ i ∈ Ioc s (s+n), half 11 shortWeight i) ≤
      (winHi n : ℚ)/128 - (winLo (n/11) : ℚ)/256 := by
  rw [eleven_eq]
  have h : (∑ i ∈ Ioc (s/11) (s/11+n/11), shortWeight i) ≤
      ∑ i ∈ Ioc (s/11) ((s+n)/11), shortWeight i :=
    sum_le_sum_of_subset_of_nonneg
      (Ioc_subset_Ioc le_rfl (by omega)) (fun i _ _ => short_nn i)
  have a := (windows (s/11) (n/11) (by omega)).1.trans h
  linarith [(windows s n hn).2]

private theorem eleven_lo (s n : Nat) (hn : n ≤ 301) :
    max 0 ((winLo n : ℚ)/128 - (winHi ((n+10)/11) : ℚ)/256) ≤
      ∑ i ∈ Ioc s (s+n), half 11 shortWeight i := by
  apply max_le (sum_nonneg (fun i _ => half_nn i))
  rw [eleven_eq]
  have h : (∑ i ∈ Ioc (s/11) ((s+n)/11), shortWeight i) ≤
      ∑ i ∈ Ioc (s/11) (s/11+(n+10)/11), shortWeight i :=
    sum_le_sum_of_subset_of_nonneg
      (Ioc_subset_Ioc le_rfl (by omega)) (fun i _ _ => short_nn i)
  have a := h.trans (windows (s/11) ((n+10)/11) (by omega)).2
  linarith [(windows s n hn).1]

theorem maxWindow_bound (s n p : Nat) (ps : List Nat)
    (pr : ∀ q, q ∈ ps ↔ Nat.Prime q ∧ q < p) (lo : 13 < p) (hn : n ≤ 301) :
    W ps s n ≤ maxWindow n := by
  have mul (i : Nat) : half 11 shortWeight (13*i) = half 11 shortWeight i := by
    simp only [half,shortWeight,trunc_mul (by decide : Nat.Coprime 2520 13),
      (show Nat.Coprime 11 13 by decide).dvd_mul_left]
  have u : W ps s n ≤ ∑ i ∈ Ioc s (s+n), half 13 (half 11 shortWeight) i :=
    sum_le_sum fun i hi => trunc_bound i p ps pr lo ((Nat.zero_le _).trans_lt (mem_Ioc.mp hi).1)
  have v : (∑ i ∈ Ioc (s/13) (s/13+n/13), half 11 shortWeight i) ≤
      ∑ i ∈ Ioc (s/13) ((s+n)/13), half 11 shortWeight i :=
    sum_le_sum_of_subset_of_nonneg
      (Ioc_subset_Ioc le_rfl (by omega)) (fun i _ _ => half_nn i)
  rw [half_window _ _ _ _ (by decide) mul] at u
  exact u.trans (sub_le_sub (eleven_hi s n hn) (div_le_div_of_nonneg_right
    ((eleven_lo (s/13) (n/13) (by omega)).trans v) (by norm_num)))

theorem score_g (s t p : Nat) (ps : List Nat) (nd : ps.Nodup)
    (pr : ∀ q, q ∈ ps ↔ Nat.Prime q ∧ q < p) (lo : 13 < p) (ltp : t < p)
    (ht : 1 ≤ t) (hu : t ≤ 300) :
    1 + 2 * score t ≤ G ps s t := by
  unfold G
  have h := maxWindow_bound s (t+1) p ps pr lo (by omega)
  linarith [score_at t ht hu,exact_A t p ps nd pr ltp hu,exact_B t p ps nd pr ltp hu]

#print axioms score_g
end Erdos708.IntegralBound.CapShift

/-! ## Cap Shift Scored -/

namespace Erdos708.IntegralBound.CapShift

theorem scored_proved : Scored := score_g

#print axioms scored_proved
end Erdos708.IntegralBound.CapShift
