import BaseHallTable

/-! The demand certificate gives a short prime-power factorization for
each integer. Testing divisibility up to 48 suffices below 2401.
The certificate carries no chosen cofactor labels. They are computed
from the verified prime powers by removing the largest full power. -/
namespace Erdos708.IntegralBound.BaseDemand
open Finset

private def smallPrimes : List Nat :=
  [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47]

private theorem small_ok (p : Nat) (hp : p ∈ smallPrimes) : Nat.Prime p := by
  simp only [smallPrimes, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem small_complete (p : Nat) (hp : Nat.Prime p) (h : p ≤ 48) :
    p ∈ smallPrimes := by
  interval_cases p <;> revert hp <;> decide

def testPrime (p : Nat) : Bool :=
  decide (p ∈ smallPrimes) ||
    (2 ≤ p && p ≤ 2400 && smallPrimes.all (fun q => p % q != 0))

theorem testPrime_sound {p : Nat} (h : testPrime p = true) : Nat.Prime p := by
  simp only [testPrime, Bool.or_eq_true, Bool.and_eq_true,
    decide_eq_true_eq, List.all_eq_true, bne_iff_ne] at h
  rcases h with h | ⟨⟨lo,hi⟩,test⟩
  · exact small_ok p h
  refine Nat.prime_def_le_sqrt.mpr ⟨lo, ?_⟩
  intro m hm hs hd
  have sq := Nat.le_sqrt.mp hs
  have ml : m ≤ 48 := by nlinarith
  have mp := Nat.minFac_prime (show m ≠ 1 by omega)
  have ma := Nat.le_of_dvd (show 0 < m by omega) (Nat.minFac_dvd m)
  exact test _ (small_complete _ mp (ma.trans ml))
    (Nat.dvd_iff_mod_eq_zero.mp ((Nat.minFac_dvd m).trans hd))

abbrev Factors := List (Nat × Nat)

def number : Factors → Nat
  | [] => 1
  | (p,k) :: fs => p^k * number fs

def greatest : Factors → Nat
  | [] => 0
  | (p,k) :: fs => max (p^k) (greatest fs)

def valid : Factors → Bool
  | [] => true
  | (p,k) :: fs => testPrime p && k != 0 && fs.all (fun r => p != r.1) && valid fs

private theorem valid_spec (fs : Factors) (h : valid fs = true) :
    0 < number fs ∧
    (number fs).primeFactors = (fs.map Prod.fst).toFinset ∧
    (number fs).primeFactors.card = fs.length ∧
    (number fs).primeFactors.sup (fun q => q^(number fs).factorization q) = greatest fs := by
  induction fs with
  | nil => simp [number,greatest]
  | cons b fs ih =>
    obtain ⟨p,k⟩ := b
    simp only [valid, Bool.and_eq_true, bne_iff_ne, List.all_eq_true] at h
    obtain ⟨⟨⟨hpr,hk⟩,distinct⟩,ht⟩ := h
    obtain ⟨pos,pr,len,top⟩ := ih ht
    have prime := testPrime_sound hpr
    have nz := (pow_pos prime.pos k).ne'
    have miss : p ∉ (number fs).primeFactors := by
      rw [pr,List.mem_toFinset]
      intro hmem
      obtain ⟨r,hr,eq⟩ := List.mem_map.mp hmem
      exact distinct r hr eq.symm
    have primes : (p^k * number fs).primeFactors = insert p (number fs).primeFactors := by
      rw [Nat.primeFactors_mul nz pos.ne', Nat.primeFactors_prime_pow hk prime,
          singleton_union]
    simp only [number, primes, greatest]
    refine ⟨mul_pos (pow_pos prime.pos k) pos, ?_, ?_, ?_⟩
    · rw [pr, List.map_cons, List.toFinset_cons]
    · rw [card_insert_of_notMem miss, len, List.length_cons]
    · have zero : (number fs).factorization p = 0 :=
        Nat.factorization_eq_zero_of_not_dvd (fun hd =>
          miss ((Nat.mem_primeFactors_of_ne_zero pos.ne').mpr ⟨prime,hd⟩))
      rw [sup_insert, Nat.factorization_mul nz pos.ne', prime.factorization_pow,
          Finsupp.add_apply, Finsupp.single_eq_same, zero, Nat.add_zero, ← top]
      congr 1
      refine sup_congr rfl ?_
      intro q hq
      have ne : p ≠ q := fun h => miss (h.symm ▸ hq)
      simp only [Finsupp.add_apply, Finsupp.single_eq_of_ne ne.symm, Nat.zero_add]

/-- Base 4096 leaves room for every occurrence count through 2400. -/
def score (M : Nat) := ∑ a ∈ baseHard M, 4096 ^ baseLabel a

theorem score_zero : score 0 = 0 := by simp [score,baseHard]

private theorem score_step {n : Nat} {fs : Factors} (v : valid fs = true)
    (eq : number fs = n+1) :
    score (n+1) = score n +
      if 3 ≤ fs.length then 4096^((n+1)/greatest fs) else 0 := by
  obtain ⟨_,_,cnt,top⟩ := valid_spec fs v
  rw [eq] at cnt top
  have grow : Ioc 0 (n+1) = insert (n+1) (Ioc 0 n) := by
    ext
    simp only [mem_Ioc,mem_insert]
    omega
  unfold score baseHard
  rw [grow, filter_insert]
  split
  · next h =>
    rw [sum_insert (by simp), add_comm, if_pos (by omega)]
    rw [baseLabel,top]
  · next h => rw [if_neg (by omega), add_zero]

def block (stop target : Nat) : Nat → Nat → List Factors → Bool
  | n, s, [] => n == stop && s == target
  | n, s, fs :: rows =>
      valid fs && number fs == n+1 &&
        block stop target (n+1)
          (s + if 3 ≤ fs.length then 4096^((n+1)/greatest fs) else 0) rows

theorem extend_score {n s : Nat} (stop target : Nat) (rows : List Factors)
    (start : score n = s) (check : block stop target n s rows = true) :
    score stop = target := by
  induction rows generalizing n s with
  | nil =>
    simp only [block, Bool.and_eq_true, beq_iff_eq] at check
    exact check.1 ▸ check.2 ▸ start
  | cons fs rows ih =>
    simp only [block, Bool.and_eq_true, beq_iff_eq] at check
    obtain ⟨⟨v,eq⟩,rest⟩ := check
    exact ih (by rw [score_step v eq,start]) rest

/-- Lower digits contribute strictly less than one unit in position d
whenever the number of rows is below the radix. -/
private theorem split_score (S : Finset Nat) (d : Nat) :
    ∃ l h : Nat, l * 4096 ≤ S.card * 4096^d ∧
      (∑ a ∈ S, 4096 ^ baseLabel a) =
        l + 4096^d * ((S.filter (fun a => baseLabel a = d)).card + 4096*h) := by
  induction S using Finset.induction_on with
  | empty => exact ⟨0,0,by simp⟩
  | @insert a S miss ih =>
    obtain ⟨l,h,b,e⟩ := ih
    rw [sum_insert miss,e,card_insert_of_notMem miss,add_mul,one_mul,filter_insert]
    have weak : l * 4096 ≤ S.card * 4096^d + 4096^d := b.trans (Nat.le_add_right _ _)
    rcases lt_trichotomy (baseLabel a) d with lt | eq | gt
    · have inc := Nat.pow_le_pow_right (by decide : 0 < 4096)
        (show baseLabel a + 1 ≤ d by omega)
      rw [pow_succ] at inc
      rw [if_neg (ne_of_lt lt)]
      exact ⟨4096^baseLabel a + l,h,by rw [add_mul,add_comm (_ * 4096)]; exact Nat.add_le_add b inc,by rw [add_assoc]⟩
    · rw [if_pos eq, card_insert_of_notMem (by exact fun hx => miss (mem_filter.mp hx).1),eq]
      exact ⟨l,h,weak,by ring⟩
    · rw [if_neg (ne_of_gt gt)]
      obtain ⟨m,hm⟩ := Nat.pow_dvd_pow 4096 (show d + 1 ≤ baseLabel a by omega)
      rw [pow_succ] at hm
      exact ⟨l,m+h,weak,by rw [hm]; ring⟩

theorem read_score (M d : Nat) (small : M ≤ 2400) :
    (score M / 4096^d) % 4096 = baseDemand M d := by
  have size : (baseHard M).card < 4096 := by
    have h := card_le_card (filter_subset (fun a : Nat => 3 ≤ a.primeFactors.card) (Ioc 0 M))
    rw [Nat.card_Ioc] at h
    unfold baseHard
    omega
  obtain ⟨l,h,b,e⟩ := split_score (baseHard M) d
  have pos : 0 < 4096^d := pow_pos (by decide) _
  have lt : l < 4096^d := by
    have t := b.trans_lt (Nat.mul_lt_mul_of_pos_right size pos)
    rw [mul_comm 4096] at t
    exact Nat.lt_of_mul_lt_mul_right t
  have cnt := (card_le_card (filter_subset (fun a => baseLabel a = d) (baseHard M))).trans_lt size
  rw [score,e,Nat.add_mul_div_left _ _ pos,Nat.div_eq_of_lt lt,zero_add,
      Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt cnt]
  rfl

/-- Check the increasing sparse table one segment at a time. The modulus
test checks the requested digit and all zeros skipped since the last one. -/
def checkTail : Nat → Nat → HallTable → Bool
  | n, _, [] => n == 0
  | n, k, (q,u) :: rest =>
      let step := 4096^(q-k+1)
      k ≤ q && n % step == 4096^(q-k)*u && checkTail (n / step) (q+1) rest

theorem checkTail_mem (t : HallTable) (k n d : Nat) (kd : k ≤ d)
    (ok : checkTail n k t = true) (pos : 0 < n / 4096^(d-k) % 4096) :
    (d, n / 4096^(d-k) % 4096) ∈ t := by
  induction t generalizing k n with
  | nil =>
    simp only [checkTail,beq_iff_eq] at ok
    simp [ok] at pos
  | cons r rest ih =>
    obtain ⟨q,u⟩ := r
    simp only [checkTail, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at ok
    obtain ⟨⟨kq,eq⟩,tail⟩ := ok
    rcases lt_trichotomy d q with lt | h | gt
    · have dv := Nat.pow_dvd_pow 4096 (show d-k+1 ≤ q-k by omega)
      have dv' := Nat.pow_dvd_pow 4096 (show d-k+1 ≤ q-k+1 by omega)
      have e := Nat.mod_mod_of_dvd n dv'
      rw [eq,Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left dv u),pow_succ,
          eq_comm] at e
      rw [← Nat.mod_mul_right_div_self,e, Nat.zero_div] at pos
      omega
    · subst q
      rw [pow_succ] at eq
      rw [← Nat.mod_mul_right_div_self,eq,Nat.mul_div_cancel_left _ (by positivity)]
      exact List.mem_cons_self
    · have shift :
          n / 4096^(q-k+1) / 4096^(d-(q+1)) = n / 4096^(d-k) := by
        rw [Nat.div_div_eq_div_mul, ← pow_add, show q-k+1+(d-(q+1)) = d-k by omega]
      have occ := ih (q+1) _ gt tail (by rw [shift]; exact pos)
      rw [shift] at occ
      exact List.mem_cons_of_mem _ occ

end Erdos708.IntegralBound.BaseDemand

namespace Erdos708.IntegralBound
open BaseDemand Finset

def demandCheck (n : Nat) (t : HallTable) : Bool := checkTail n 0 t

theorem cover_from_score {U M n : Nat} (small : U ≤ 2400)
    (eq : score U = n) (hm : M ≤ U) (t : HallTable) (ok : demandCheck n t = true) :
    CoversTable M t := by
  subst n
  intro d hd
  have inc : baseHard M ⊆ baseHard U := by
    intro i hi
    obtain ⟨hi,hard⟩ := mem_filter.mp hi
    obtain ⟨lo,up⟩ := mem_Ioc.mp hi
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨lo,up.trans hm⟩,hard⟩
  have le : baseDemand M d ≤ baseDemand U d :=
    card_le_card (filter_subset_filter _ inc)
  have pos : 0 < baseDemand U d := by
    obtain ⟨a,ha,lab⟩ := mem_image.mp hd
    exact card_pos.mpr ⟨a,mem_filter.mpr ⟨inc ha,lab⟩⟩
  refine ⟨baseDemand U d, ?_, le⟩
  rw [← read_score U d small] at pos ⊢
  exact checkTail_mem t 0 _ d (Nat.zero_le _) ok pos

#print axioms cover_from_score
end Erdos708.IntegralBound
