import CappedGap
import ScaledVertex

/-!
The at-most version of the Erdős–Surányi interval product problem.
The reduction takes three hypotheses. StrictResult supplies all three proofs.
-/
namespace Erdos708.IntegralBound
open Finset

def coverSizes (A : Finset Nat) (M start : Nat) : Set Nat :=
  {k | ∃ B : Finset Nat, B ⊆ Ioc start (start+M) ∧ B.card = k ∧
    (∏ a ∈ A, a) ∣ (∏ b ∈ B, b)}

noncomputable def tau (A : Finset Nat) (M start : Nat) : Nat :=
  sInf (coverSizes A M start)

/-- The maximum size parameter is exactly max A. -/
def gValues (n : Nat) : Set Nat :=
  {k | ∃ (A : Finset Nat) (M start : Nat), A.card = n ∧ M ∈ A ∧
    (∀ a ∈ A, 2 ≤ a ∧ a ≤ M) ∧ tau A M start = k}

noncomputable def g (n : Nat) : Nat := sSup (gValues n)

/-- The minimum is attained. In particular it never uses the default
natural-number infimum of the empty set on a valid instance. -/
theorem tau_attained (A : Finset Nat) (M start : Nat)
    (bound : ∀ a ∈ A, 2 ≤ a ∧ a ≤ M) : tau A M start ∈ coverSizes A M start := by
  apply Nat.sInf_mem
  exact ⟨_, Ioc start (start+M), Subset.rfl, rfl, full_supply_finset A M start bound⟩

theorem positive_cover_of_claim (claim : IntervalClaim) (A : Finset Nat) (M start : Nat)
    (hn : 0 < A.card) (bound : ∀ a ∈ A, 2 ≤ a ∧ a ≤ M) :
    ∃ B : Finset Nat, B ⊆ Ioc start (start+M) ∧ B.card < 2*A.card ∧
      (∏ a ∈ A, a) ∣ (∏ b ∈ B, b) := by
  have h := claim A.toList M start (nodup_toList A) (by simpa using hn)
    (fun a ha => bound a (mem_toList.mp ha))
  have eq := list_product_eq A.toList (nodup_toList A)
  rw [toList_toFinset] at eq
  rw [← eq, length_toList] at h
  obtain ⟨B, sub, card, div⟩ := (list_finset_cover_iff A.card M start _ hn).mp h
  exact ⟨B, sub, by omega, div⟩

/-- The upper bound is proved on the entire set of attainable minima
before taking its supremum, so boundedness is a conclusion. -/
theorem g_bound_of_claim (claim : IntervalClaim) (n : Nat) (hn : 0 < n) :
    BddAbove (gValues n) ∧ g n < 2*n := by
  have upper : 2*n-1 ∈ upperBounds (gValues n) := by
    rintro k ⟨A,M,start,card,_,bound,rfl⟩
    obtain ⟨B,sub,size,div⟩ := positive_cover_of_claim claim A M start (by omega) bound
    exact le_trans (Nat.sInf_le (s := coverSizes A M start) (m := B.card)
      ⟨B,sub,rfl,div⟩) (by omega)
  exact ⟨⟨_,upper⟩, lt_of_le_of_lt (csSup_le' upper) (by omega)⟩

theorem interval_from_three (base : NarrowBaseResidue) (lp : ScaledVertexExistence)
    (gap : CappedGap) : IntervalClaim :=
  interval_from_vertex_gap base (vertex_of_scaled lp) (shifted_of_capped gap)

theorem g_lt_two_mul (base : NarrowBaseResidue) (lp : ScaledVertexExistence)
    (gap : CappedGap) (n : Nat) (hn : 0 < n) : g n < 2*n :=
  (g_bound_of_claim (interval_from_three base lp gap) n hn).2

/-- Reflection handles an all-negative interval. If zero is available,
a singleton suffices. -/
theorem signed_cover_of_claim (claim : IntervalClaim) (A : Finset Nat)
    (M : Nat) (s : Int) (hn : 0 < A.card) (bound : ∀ a ∈ A, 2 ≤ a ∧ a ≤ M) :
    ∃ B : Finset Int, B ⊆ Ioc s (s+M) ∧ B.card < 2*A.card ∧
      (↑(∏ a ∈ A, a) : Int) ∣ (∏ b ∈ B, b) := by
  by_cases hz : 0 ∈ Ioc s (s+M)
  · exact ⟨{0}, singleton_subset_iff.mpr hz, by simp; omega, by simp⟩
  rw [mem_Ioc] at hz
  by_cases hs : 0 ≤ s
  · obtain ⟨B,sub,card,div⟩ := positive_cover_of_claim claim A M s.toNat hn bound
    refine ⟨B.image (fun b : Nat => (b : Int)), ?_, lt_of_le_of_lt card_image_le card, ?_⟩
    · intro y hy
      obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
      have := mem_Ioc.mp (sub hb)
      rw [mem_Ioc]
      omega
    · rw [prod_image (by intro x _ y _ h; simpa using h : Set.InjOn (fun b : Nat => (b : Int)) ↑B)]
      simpa only [Nat.cast_prod] using Int.natCast_dvd_natCast.mpr div
  · obtain ⟨B,sub,card,div⟩ := positive_cover_of_claim claim A M (-s-M-1).toNat hn bound
    refine ⟨B.image (fun b : Nat => -(b : Int)), ?_, lt_of_le_of_lt card_image_le card, ?_⟩
    · intro y hy
      obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
      have := mem_Ioc.mp (sub hb)
      rw [mem_Ioc]
      omega
    · rw [prod_image (by intro x _ y _ h; simpa using h : Set.InjOn (fun b : Nat => -(b : Int)) ↑B)]
      have he : (fun b : Nat => -(b : Int)) = (fun b : Nat => (-1 : Int) * b) := by
        funext b
        simp
      rw [he, prod_mul_distrib]
      apply dvd_mul_of_dvd_right
      simpa only [Nat.cast_prod] using Int.natCast_dvd_natCast.mpr div

#check g_lt_two_mul
#print axioms tau_attained
#print axioms signed_cover_of_claim
#print axioms g_lt_two_mul
end Erdos708.IntegralBound
