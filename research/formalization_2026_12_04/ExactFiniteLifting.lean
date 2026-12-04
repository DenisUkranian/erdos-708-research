import PrimeAugmentation
import Mathlib.Data.Nat.Factorization.Basic

open Finset

namespace Erdos708.ExactFiniteLifting

/-- Prime divisibility of a finite product is witnessed by one factor. -/
theorem prime_mem_dvd_prod {p : ℕ} (hp : p.Prime) {I : Finset ℕ}
    (h : p ∣ ∏ a ∈ I, a) : ∃ a ∈ I, p ∣ a := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    simp only [prod_empty] at h
    exact (hp.not_dvd_one h).elim
  | @insert a I ha ih =>
    rw [prod_insert ha, hp.dvd_mul] at h
    rcases h with h | h
    · exact ⟨a, mem_insert_self _ _, h⟩
    · obtain ⟨x, hx, hx'⟩ := ih h
      exact ⟨x, mem_insert_of_mem hx, hx'⟩

/-- One unfulfilled prime unit costs at most one unused position. The
previously chosen cover may already pay some extra units. -/
theorem increment_prime {D p : ℕ} (hD : 0 < D) (hp : p.Prime)
    {I S : Finset ℕ} (hS : S ⊆ I)
    (covered : D ∣ ∏ a ∈ S, a)
    (capacity : D*p ∣ ∏ a ∈ I, a) :
    ∃ T : Finset ℕ, S ⊆ T ∧ T ⊆ I ∧ T.card ≤ S.card+1 ∧ D*p ∣ ∏ a ∈ T,a := by
  classical
  by_cases done : D*p ∣ ∏ a ∈ S,a
  · exact ⟨S,Finset.Subset.rfl,hS,by omega,done⟩
  obtain ⟨q,hq⟩ := covered
  have split := Finset.prod_sdiff (f:=id) hS
  change (∏ a ∈ I \ S,a)*(∏ a ∈ S,a) = ∏ a ∈ I,a at split
  rw [←split,hq,show (∏ a ∈ I \ S,a)*(D*q)=D*(q*(∏ a ∈ I \ S,a)) by ac_rfl] at capacity
  have pp := (hp.dvd_mul).mp (Nat.dvd_of_mul_dvd_mul_left hD capacity)
  rcases pp with hh | hh
  · exfalso
    exact done (hq.symm ▸ mul_dvd_mul_left D hh)
  obtain ⟨a,ha,ap⟩ := prime_mem_dvd_prod hp hh
  have h1 := (mem_sdiff.mp ha).1
  have h2 := (mem_sdiff.mp ha).2
  refine ⟨insert a S,subset_insert ..,insert_subset h1 hS,by simp [h2],?_⟩
  rw [prod_insert h2,mul_comm a]
  exact mul_dvd_mul (show D ∣ ∏ x ∈ S,x from ⟨q,hq⟩) ap

/-- A product of prime units can be completed within its list length. -/
theorem increment_list (L : List ℕ) (hP : ∀ p ∈ L, p.Prime)
    {D : ℕ} (hD : 0 < D) {I S : Finset ℕ} (hS : S ⊆ I)
    (covered : D ∣ ∏ a ∈ S,a) (capacity : D*L.prod ∣ ∏ a ∈ I,a) :
    ∃ T : Finset ℕ, S ⊆ T ∧ T ⊆ I ∧ T.card ≤ S.card+L.length ∧
      D*L.prod ∣ ∏ a ∈ T,a := by
  induction L generalizing S D with
  | nil =>
    exact ⟨S,Finset.Subset.rfl,hS,by simp,by simpa using covered⟩
  | cons p L ih =>
    have hp := hP p (by simp)
    simp only [List.prod_cons] at capacity
    have cap1 : D*p ∣ ∏ a ∈ I,a := by
      exact dvd_trans (show D*p ∣ D*(p*L.prod) from ⟨L.prod,by ac_rfl⟩) capacity
    obtain ⟨S',hSS',hS'I,sz,hp'⟩ := increment_prime hD hp hS covered cap1
    have cap2 : (D*p)*L.prod ∣ ∏ a ∈ I,a := by rwa [mul_assoc]
    obtain ⟨T,hS'T,hTI,sz',hp''⟩ :=
      ih (fun q hq => hP q (by simp [hq])) (Nat.mul_pos hD hp.pos) hS'I hp' cap2
    refine ⟨T,hSS'.trans hS'T,hTI,by simp only [List.length_cons]; omega,?_⟩
    simpa [List.prod_cons,mul_assoc] using hp''

/-- If the divisor has more multiples than there are current sites, take
one fresh multiple and credit the entire divisor. -/
theorem append_divisor {D d : ℕ} {I S : Finset ℕ}
    (hS : S ⊆ I) (supply : S.card < (I.filter (fun a => d ∣ a)).card)
    (cover : D ∣ ∏ a ∈ S,a) :
    ∃ T : Finset ℕ, S ⊆ T ∧ T ⊆ I ∧ T.card ≤ S.card+1 ∧ D*d ∣ ∏ a ∈ T,a := by
  classical
  obtain ⟨a,hA,ha⟩ := Finset.exists_mem_notMem_of_card_lt_card supply
  refine ⟨insert a S,subset_insert ..,insert_subset (mem_filter.mp hA).1 hS,by simp [ha],?_⟩
  rw [prod_insert ha,mul_comm a]
  exact mul_dvd_mul cover (mem_filter.mp hA).2

/-- The all-prime-unit finish applies to the computed Mathlib factor list. -/
theorem prime_unit_finish {D a : ℕ} (hD : 0 < D) (ha : a ≠ 0)
    {I S : Finset ℕ} (hS : S ⊆ I)
    (covered : D ∣ ∏ x ∈ S,x) (capacity : D*a ∣ ∏ x ∈ I,x) :
    ∃ T : Finset ℕ, S ⊆ T ∧ T ⊆ I ∧ T.card ≤ S.card+a.primeFactorsList.length ∧
      D*a ∣ ∏ x ∈ T,x := by
  have cap : D*a.primeFactorsList.prod ∣ ∏ x ∈ I,x := by
    simpa only [Nat.prod_primeFactorsList ha] using capacity
  obtain ⟨T,st,ti,size,cover⟩ := increment_list a.primeFactorsList
    (fun p h => Nat.prime_of_mem_primeFactorsList h) hD hS covered cap
  exact ⟨T,st,ti,size,by simpa [Nat.prod_primeFactorsList ha] using cover⟩


/-- A prime larger than the old budget leaves two positions sufficient for
the removed row, including when that prime divides the row repeatedly. -/
theorem large_prime_row {B M D a p : ℕ} (hD : 0 < D) (ha : 0 < a) (aM : a ≤ M)
    (hp : p.Prime) (pa : p ∣ a) (pB : B < p) {S I : Finset ℕ}
    (hS : S ⊆ I) (size : S.card ≤ B)
    (mult : ∀ d : ℕ, 0 < d → M/d ≤ (I.filter (fun x => d ∣ x)).card)
    (covered : D ∣ ∏ x ∈ S,x) (capacity : D*a ∣ ∏ x ∈ I,x) :
    ∃ T : Finset ℕ, S ⊆ T ∧ T ⊆ I ∧ T.card ≤ B+2 ∧ D*a ∣ ∏ x ∈ T,x := by
  classical
  let d := a/p
  have hdp : d*p = a := Nat.div_mul_cancel pa
  have hd : 0 < d := by
    apply Nat.pos_of_ne_zero
    intro h
    rw [h,zero_mul] at hdp
    exact (Nat.ne_of_gt ha) hdp.symm
  have many : p ≤ M/d := (Nat.le_div_iff_mul_le hd).2
    (by simpa only [mul_comm p d,hdp] using aM)
  obtain ⟨U,sto,sub,sz,paid⟩ :=
    append_divisor hS (lt_of_lt_of_le (size.trans_lt pB) (many.trans (mult d hd))) covered
  have cap : (D*d)*p ∣ ∏ x ∈ I,x := by
    simpa only [mul_assoc,hdp] using capacity
  obtain ⟨T,utt,tt,sz',pdt⟩ := increment_prime (Nat.mul_pos hD hd) hp sub paid cap
  exact ⟨T,sto.trans utt,tt,by omega,by simpa only [mul_assoc,hdp] using pdt⟩

/-- If the source row has no unused multiple, only its common factor with
the covered product demand still needs paying. -/
theorem common_part_finish {D a k : ℕ} (hD : 0 < D) (ha : 0 < a) (hk : 1 ≤ k)
    {I S : Finset ℕ} (hS : S ⊆ I) (multiple : ∃ b ∈ I, a ∣ b)
    (covered : D ∣ ∏ x ∈ S, x) (capacity : D * a ∣ ∏ x ∈ I, x)
    (repair : S.card < (I.filter (fun x => D.gcd a ∣ x)).card ∨
      (D.gcd a).primeFactorsList.length ≤ k) :
    ∃ T : Finset ℕ, S ⊆ T ∧ T ⊆ I ∧ T.card ≤ S.card + k ∧
      D * a ∣ ∏ x ∈ T, x := by
  classical
  by_cases fresh : ∃ b ∈ I, b ∉ S ∧ a ∣ b
  · obtain ⟨b, hI, hnot, hab⟩ := fresh
    refine ⟨insert b S, subset_insert .., insert_subset hI hS, ?_, ?_⟩
    · rw [card_insert_of_notMem hnot]
      omega
    rw [prod_insert hnot, mul_comm b]
    exact mul_dvd_mul covered hab
  obtain ⟨b, hI, hab⟩ := multiple
  have hmem : b ∈ S := by
    by_contra hnot
    exact fresh ⟨b, hI, hnot, hab⟩
  have rowPaid : a ∣ ∏ x ∈ S, x := hab.trans (dvd_prod_of_mem id hmem)
  have paidLCM := Nat.lcm_dvd covered rowPaid
  have merge : D.lcm a * D.gcd a = D * a := by
    rw [mul_comm (D.lcm a), Nat.gcd_mul_lcm]
  rcases repair with supply | short
  · obtain ⟨T, hST, hTI, hcard, hprod⟩ := append_divisor hS supply paidLCM
    exact ⟨T, hST, hTI, by omega, merge ▸ hprod⟩
  have lcmPos : 0 < D.lcm a := by
    by_contra! h
    have hz : D.lcm a = 0 := by omega
    simp only [hz, zero_mul] at merge
    exact (Nat.ne_of_gt (Nat.mul_pos hD ha)) merge.symm
  have gcdPos := Nat.gcd_pos_of_pos_left a hD
  obtain ⟨T, hST, hTI, hcard, hprod⟩ := prime_unit_finish lcmPos gcdPos.ne' hS paidLCM
    (merge.symm ▸ capacity)
  exact ⟨T, hST, hTI, by omega, merge ▸ hprod⟩

#print axioms common_part_finish
#print axioms large_prime_row

#print axioms increment_prime
#print axioms increment_list
#print axioms append_divisor
#print axioms prime_unit_finish

end Erdos708.ExactFiniteLifting
