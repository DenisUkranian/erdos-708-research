import ExactFiniteLifting
import IntervalLevelCover

namespace Erdos708.IndependentRestoration
open Finset ExactFiniteLifting IntervalLevelCover PairCoverPipeline

/-- Reserve one fresh site per cofactor before completing the deferred units. -/
private theorem reserve (R : Finset ℕ) (c : ℕ → ℕ) {I : Finset ℕ}
    (S : Finset ℕ) (D : ℕ) (hS : S ⊆ I) (covered : D ∣ ∏ x ∈ S, x)
    (supply : ∀ a ∈ R, S.card + R.card ≤ (I.filter (fun x => c a ∣ x)).card) :
    ∃ T ⊆ I, S ⊆ T ∧ T.card ≤ S.card + R.card ∧
      D * (∏ a ∈ R, c a) ∣ ∏ x ∈ T, x := by
  classical
  induction R using Finset.induction_on generalizing S D with
  | empty => exact ⟨S,hS,Subset.rfl,by simp,by simpa using covered⟩
  | @insert a R ha ih =>
    have available := supply a (mem_insert_self a R)
    rw [card_insert_of_notMem ha] at available
    obtain ⟨U,hSU,hUI,hU,hcov⟩ := append_divisor (d := c a) hS (by omega) covered
    have remaining (b : ℕ) (hb : b ∈ R) :
        U.card + R.card ≤ (I.filter (fun x => c b ∣ x)).card := by
      have h := supply b (mem_insert_of_mem hb)
      rw [card_insert_of_notMem ha] at h
      omega
    obtain ⟨T,hTI,hUT,cost,paid⟩ := ih U (D * c a) hUI hcov remaining
    exact ⟨T,hTI,hSU.trans hUT,by rw [card_insert_of_notMem ha]; omega,
      by simpa [prod_insert ha,mul_assoc] using paid⟩

/-- Restore all rows in two passes. Unlike restoration by separate prime families,
this formulation permits the deferred primes to divide the covered product. -/
theorem restore_product (R : Finset ℕ) (q : ℕ → ℕ) {M D : ℕ}
    {I S : Finset ℕ} (hD : 0 < D) (hr : ∀ a ∈ R, 0 < a ∧ a ≤ M)
    (hS : S ⊆ I) (covered : D ∣ ∏ x ∈ S, x)
    (capacity : D * (∏ a ∈ R, a) ∣ ∏ x ∈ I, x)
    (multiple : ∀ d : ℕ, 0 < d → M/d ≤ (I.filter (fun x => d ∣ x)).card)
    (chosen : ∀ a ∈ R, (q a).Prime ∧ q a ∣ a ∧ S.card + R.card ≤ q a) :
    ∃ T ⊆ I, S ⊆ T ∧ T.card ≤ S.card + 2*R.card ∧
      D * (∏ a ∈ R, a) ∣ ∏ x ∈ T, x := by
  classical
  let c := fun a => a / q a
  have cq (a : ℕ) (ha : a ∈ R) : c a * q a = a := Nat.div_mul_cancel (chosen a ha).2.1
  have cp (a : ℕ) (ha : a ∈ R) : 0 < c a := by
    have hh := cq a ha
    by_contra! hc
    rw [show c a = 0 by omega,zero_mul] at hh
    exact (hr a ha).1.ne' hh.symm
  have supplies (a : ℕ) (ha : a ∈ R) : S.card + R.card ≤ (I.filter (fun x => c a ∣ x)).card := by
    have lp : q a ≤ M / c a := (Nat.le_div_iff_mul_le (cp a ha)).2
      (by rw [mul_comm,cq a ha]; exact (hr a ha).2)
    exact (chosen a ha).2.2.trans (lp.trans (multiple _ (cp a ha)))
  obtain ⟨U,hUI,hSU,hU,hpaid⟩ := reserve R c S D hS covered supplies
  let L := R.toList.map q
  have hL : ∀ p ∈ L, Nat.Prime p := by
    intro p hp
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hp
    exact (chosen a (Finset.mem_toList.mp ha)).1
  have recombine : (D * (∏ a ∈ R, c a)) * L.prod = D * (∏ a ∈ R, a) := by
    rw [show L.prod = ∏ a ∈ R, q a by exact R.prod_map_toList q, mul_assoc, ← prod_mul_distrib]
    exact congrArg (D * ·) (prod_congr rfl cq)
  have newDemand : 0 < D * (∏ a ∈ R, c a) := Nat.mul_pos hD (prod_pos cp)
  obtain ⟨T,hUT,hTI,hT,hcover⟩ := increment_list L hL newDemand hUI hpaid (recombine.symm ▸ capacity)
  have len : L.length = R.card := by simp [L]
  exact ⟨T,hTI,hSU.trans hUT,by omega,recombine ▸ hcover⟩

/-- A cover of a core extends to the whole source at a cost of two per rough row. -/
theorem peel_to_core {A G S : Finset ℕ} {s M : ℕ}
    (hA : A ⊆ Ioc 0 M) (hG : G ⊆ A) (hS : S ⊆ Ioc s (s+M))
    (paid : (∏ a ∈ G, a) ∣ ∏ x ∈ S, x)
    (large : ∀ a ∈ A \ G, ∃ p, p.Prime ∧ p ∣ a ∧ S.card + (A \ G).card ≤ p) :
    ∃ T ⊆ Ioc s (s+M), S ⊆ T ∧ T.card ≤ S.card + 2*(A \ G).card ∧
      (∏ a ∈ A, a) ∣ ∏ x ∈ T, x := by
  classical
  let R := A \ G
  let I := Ioc s (s+M)
  let D := ∏ a ∈ G, a
  have dpos : 0 < D := prod_pos (fun a ha => (mem_Ioc.mp (hA (hG ha))).1)
  have admissible (a : ℕ) (ha : a ∈ R) : 0 < a ∧ a ≤ M := mem_Ioc.mp (hA (mem_sdiff.mp ha).1)
  have hposI (x : ℕ) (hx : x ∈ I) : x ≠ 0 := (Nat.zero_le s |>.trans_lt (mem_Ioc.mp hx).1).ne'
  have layerBound : ∀ p : ℕ, p.Prime → ∀ j : ℕ, 0 < j →
      level A (fun x => x.factorization p) j ≤ level I (fun x => x.factorization p) j := by
    intro p hp j _
    have src : level A (fun x => x.factorization p) j ≤
        level (Ioc 0 M) (fun x => x.factorization p) j :=
      card_le_card (filter_subset_filter _ hA)
    exact src.trans (intervalCapacity s M p hp j)
  have full : (∏ a ∈ A, a) ∣ ∏ x ∈ I, x := productOfLevelCover A I
    (fun a ha => (mem_Ioc.mp (hA ha)).1.ne') hposI layerBound
  have split : D * (∏ a ∈ R, a) = ∏ a ∈ A, a := by
    simpa only [D,R,mul_comm,id_eq] using (prod_sdiff (f:=id) hG)
  have floorSupply (d : ℕ) (hd : 0 < d) : M/d ≤ (I.filter (fun x => d ∣ x)).card := by
    change _ ≤ (((Ioc s (s+M)).filter fun x => d ∣ x).card)
    rw [countMultiples s M d hd]
    have h : s/d+M/d ≤ (s+M)/d := Nat.div_add_div_le_add_div
    omega
  let q := fun a => if h : a ∈ R then Classical.choose (large a h) else 2
  have hq (a : ℕ) (ha : a ∈ R) : (q a).Prime ∧ q a ∣ a ∧ S.card + R.card ≤ q a := by
    simpa only [q,dif_pos ha] using Classical.choose_spec (large a ha)
  obtain ⟨T,hTI,hST,hT,ht⟩ := restore_product R q dpos admissible hS paid
    (split.symm ▸ full) floorSupply hq
  exact ⟨T,hTI,hST,hT,split ▸ ht⟩

/-- If the cheaply covered core has average prime support at most two, the rest
can have arbitrary rank provided each row has a prime at least the reserved budget. -/
theorem average_rank_two_after_peeling {A G : Finset ℕ} {s M : ℕ}
    (hA : A ⊆ Ioc 0 M) (hG : G ⊆ A)
    (rankBudget : (∑ a ∈ G, a.primeFactors.card) ≤ 2*G.card)
    (large : ∀ a ∈ A \ G, ∃ p, p.Prime ∧ p ∣ a ∧ 2*G.card + (A \ G).card ≤ p) :
    ∃ T ⊆ Ioc s (s+M), T.card ≤ 2*A.card ∧ (∏ a ∈ A, a) ∣ ∏ x ∈ T, x := by
  obtain ⟨S,hSI,hS,_,paid⟩ := coverByDistinctPrimeFactors G s M (hG.trans hA)
  have enough (a) (ha : a ∈ A \ G) : ∃ p, p.Prime ∧ p ∣ a ∧ S.card + (A \ G).card ≤ p := by
    obtain ⟨p,pp,ap,ple⟩ := large a ha
    exact ⟨p,pp,ap,(Nat.add_le_add_right (hS.trans rankBudget) _).trans ple⟩
  obtain ⟨T,hTI,_,hT,cover⟩ := peel_to_core hA hG hSI paid enough
  have hc := card_sdiff_add_card_eq_card hG
  exact ⟨T,hTI,by omega,cover⟩

#print axioms restore_product
#print axioms peel_to_core
#print axioms average_rank_two_after_peeling
end Erdos708.IndependentRestoration
