import StrictResult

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
