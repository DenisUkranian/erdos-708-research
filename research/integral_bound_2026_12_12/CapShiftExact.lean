import CapShiftFG
import ScalarLargeMask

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
