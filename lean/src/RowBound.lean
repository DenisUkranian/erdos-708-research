import RowBasics
import CofactorSizes
import TwoExceptions
import LargeCofactor

/-!
Lemma 9 over finite lists of prime occurrences, with integer prices.
The premise `Tests` is equation (8) for the cofactors supported on this row.
Natural subtraction implements the nonnegative part. Repetitions are allowed.
-/
namespace Erdos708.IntegralBound

private theorem product_append_row (xs ys : List Nat) :
    product (xs ++ ys) = product xs * product ys := by
  induction xs with
  | nil => simp [product]
  | cons x xs ih => simp only [List.cons_append, product, ih, Nat.mul_assoc]

private theorem sum_append_nat (xs ys : List Nat) : (xs ++ ys).sum = xs.sum + ys.sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih, Nat.add_assoc]

/-- For primes up to the square root of M, separate occurrences with E = 2
before applying the multiplicative bound. -/
theorem small_row_cost (M D : Nat) (z c E : Nat → Nat) (xs : List Nat)
    (hm : 2401 ≤ M) (h : ∀ p ∈ xs, FactorOK M D z c E p)
    (size : product xs ≤ M) (sm : ∀ p ∈ xs, p^2 ≤ M)
    (cap : ∀ p ∈ xs, E p * c p ≤ 2*D - (xs.map z).sum) :
    (xs.map c).sum ≤ 2*D - (xs.map z).sum := by
  let B := 2*D - (xs.map z).sum
  have low : ∀ p ∈ xs, 2 ≤ E p := fun p hp => (h p hp).at_least_two (sm p hp)
  have bounds := fun p hp => exponent_growth p (E p) M (h p hp).parity.1 hm (h p hp).exponent
  by_cases ex : ∃ p ∈ xs, E p = 2
  case neg =>
    apply product_mass xs c E M B (by omega) (fun p hp => (h p hp).pos) _ cap size
    intro p hp
    have := low p hp
    have ne : E p ≠ 2 := fun eq => ex ⟨p,hp,eq⟩
    exact Nat.le_of_lt ((bounds p hp).2.2.1 (by omega))
  obtain ⟨p,hp,ep⟩ := ex
  let ys := xs.erase p
  have pr : xs.Perm (p::ys) := List.perm_cons_erase hp
  have sub : ys ⊆ xs := List.erase_sublist.subset
  have small : (product ys)^2 < 5*M := remove_factor M p (product ys) 5
    (by omega) (by rwa [product_perm pr, product] at size) ((bounds p hp).1 ep)
  have cp : 2*c p ≤ B := by rw [← ep]; exact cap p hp
  by_cases exq : ∃ q ∈ ys, E q ≤ 3
  case neg =>
    have hy := product_half_mass ys c E (5*M) B (by omega)
      (fun r hr => (h r (sub hr)).pos) (by
        intro r hr
        have ne : ¬E r ≤ 3 := fun he => exq ⟨r,hr,he⟩
        exact Nat.le_of_lt ((bounds r (sub hr)).2.2.2 (by omega)))
      (fun r hr => cap r (sub hr)) (Nat.le_of_lt small)
    change (xs.map c).sum ≤ B
    rw [sum_perm_nat c pr, List.map_cons, List.sum_cons]
    omega
  obtain ⟨q,hq,eq⟩ := exq
  let s := ys.erase q
  have qr : ys.Perm (q::s) := List.perm_cons_erase hq
  have pq := pr.trans (qr.cons p)
  have hq' := sub hq
  have h2 := low q hq'
  rw [product_perm qr, product] at small
  by_cases is2 : E q = 2
  · have st := remove_again M q (product s) 5 5 (by omega) (Nat.le_of_lt small)
      ((bounds q hq').1 is2)
    have sz : product s ≤ 4 := by
      by_cases g : 5 ≤ product s
      · have := Nat.pow_le_pow_left g 2
        omega
      omega
    rw [sum_perm_nat c pq, sum_perm_nat z pq]
    apply pair_cost M D z c E p q s hm (fun r hr => h r (pq.symm.subset hr))
      (sm _ hp) (sm _ hq') ep is2 sz
    rw [← sum_perm_nat z pq]
    exact fun r hr => cap r (pq.symm.subset hr)
  · have is3 : E q = 3 := by omega
    have st := remove_again M q (product s) 5 11 (by omega) (Nat.le_of_lt small)
      ((bounds q hq').2.1 is3)
    have sz : product s ≤ 7 := by
      by_cases g : 8 ≤ product s
      · have := Nat.pow_le_pow_left g 2
        omega
      omega
    have inc : s ⊆ xs := fun _ hr => sub (List.mem_of_mem_erase hr)
    have cs := short_cost s B hm (fun r hr => h r (inc hr)) (fun r hr => cap r (inc hr)) sz
    have cq : 3*c q ≤ B := by rw [← is3]; exact cap _ hq'
    change (xs.map c).sum ≤ B
    rw [sum_perm_nat c pq]
    simp only [List.map_cons, List.sum_cons]
    omega

/-- The multiplicity of a prime in a test cofactor may exceed its
multiplicity in the row. Only the support and product are constrained. -/
def Tests (M D : Nat) (z c E : Nat → Nat) (xs : List Nat) : Prop :=
  ∀ p ∈ xs, ∀ ys : List Nat, ys ⊆ xs → p * product ys ≤ M →
    E p * c p ≤ 2*D - (z p + (ys.map z).sum)

/-- Full row inequality. If q exceeds the square root of M, the remaining
product d admits the additional test d²/p for each of its factors p. -/
theorem row_cost (M D : Nat) (z c E : Nat → Nat) (xs : List Nat)
    (hm : 2401 ≤ M) (h : ∀ p ∈ xs, FactorOK M D z c E p)
    (size : product xs ≤ M) (test : Tests M D z c E xs) :
    (xs.map c).sum ≤ 2*D - (xs.map z).sum := by
  have cap : ∀ p ∈ xs, E p * c p ≤ 2*D - (xs.map z).sum := by
    intro p hp
    have perm := List.perm_cons_erase hp
    rw [sum_perm_nat z perm, List.map_cons, List.sum_cons]
    exact test p hp _ List.erase_sublist.subset (by rwa [product_perm perm, product] at size)
  by_cases big : ∃ q ∈ xs, M < q^2
  case neg =>
    exact small_row_cost M D z c E xs hm h size
      (fun p hp => Nat.le_of_not_gt (fun hh => big ⟨p,hp,hh⟩)) cap
  obtain ⟨q,hq,hbig⟩ := big
  let ds := xs.erase q
  have perm : xs.Perm (q::ds) := List.perm_cons_erase hq
  have sub : ds ⊆ xs := List.erase_sublist.subset
  have sq := square_complement M q (product ds)
    (by rwa [product_perm perm, product] at size) hbig
  have cd := cofactor_cost M D z c E ds hm (fun p hp => h p (sub hp)) sq (by
    intro p hp
    let ys := ds.erase p ++ ds
    have inc : ys ⊆ xs := by
      intro r hr
      rcases List.mem_append.mp hr with hh|hh
      · exact sub (List.mem_of_mem_erase hh)
      · exact sub hh
    have pr := List.perm_cons_erase hp
    have eq : p * product (ds.erase p) = product ds := (product_perm pr).symm
    have row := test p (sub hp) ys inc (by
      unfold ys
      rw [product_append_row, ← Nat.mul_assoc, eq, ← Nat.pow_two]
      exact sq)
    have pr2 := sum_perm_nat z pr
    simp only [List.map_cons, List.sum_cons] at pr2
    have total : (ys.map z).sum = ((ds.erase p).map z).sum + (ds.map z).sum := by
      unfold ys
      rw [List.map_append, sum_append_nat]
    omega)
  have half := (h q hq).fee
  have cc := cap q hq
  rw [sum_perm_nat z perm, List.map_cons, List.sum_cons] at cc ⊢
  rw [sum_perm_nat c perm, List.map_cons, List.sum_cons]
  have ec := Nat.le_mul_of_pos_left (c q) (h q hq).epos
  omega

#print axioms row_cost
end Erdos708.IntegralBound
