import RootConclusion
import AuditLimit

/-! The signed minimum, the extremal function and their relation to the
original positive-interval formulation. Intervals may contain zero. -/

namespace Erdos708.IntegralBound.Article

open Finset Filter Asymptotics Real

def signedSizes (A : Finset ℕ) (s : ℤ) : Set ℕ :=
  {k | ∃ B : Finset ℤ, B ⊆ Ioc s (s + (A.sup id : ℕ)) ∧ B.card = k ∧
    (↑(∏ a ∈ A, a) : ℤ) ∣ ∏ b ∈ B, b}

noncomputable def signedTau (A : Finset ℕ) (s : ℤ) : ℕ := sInf (signedSizes A s)

def signedValues (n : ℕ) : Set ℕ :=
  {k | ∃ A : Finset ℕ, A.card = n ∧ (∀ a ∈ A, 2 ≤ a) ∧ ∃ s : ℤ, signedTau A s = k}

noncomputable def signedG (n : ℕ) : ℕ := sSup (signedValues n)

/-- The reflection argument of AuditLimit with a direct proof of positivity.
For a nonempty input the product cannot divide the empty product.
This keeps the explicit upper bound independent of lower constructions. -/
private theorem signed_g (n : ℕ) (hn : 0 < n) : SignedSuffices n (g n) := by
  intro A hc lo s
  let M := A.sup id
  have pos (t : ℕ) : ∃ B ⊆ Ioc t (t+M), B.card ≤ g n ∧
      (∏ a ∈ A, a) ∣ ∏ b ∈ B, b := by
    obtain ⟨B,sub,c,d⟩ := (g_exact_budget hn).mp (le_refl (g n)) A hc lo (t+1) (by omega)
    refine ⟨B,?_,c,d⟩
    intro b h
    have i := mem_Ico.mp (sub h)
    change t+1 ≤ b ∧ b < t+1+M at i
    rw [mem_Ioc]
    omega
  have gp : 0 < g n := by
    obtain ⟨B,_,sz,dv⟩ := pos 0
    have nonempty : B.Nonempty := by
      by_contra empty
      rw [not_nonempty_iff_eq_empty.mp empty,prod_empty] at dv
      obtain ⟨i,hi⟩ := card_pos.mp (show 0 < A.card by omega)
      have d : i ∣ 1 := (dvd_prod_of_mem (fun a => a) hi).trans dv
      have := Nat.eq_one_of_dvd_one d
      have := lo i hi
      omega
    exact (card_pos.mpr nonempty).trans_le sz
  change ∃ B ⊆ Ioc s (s+M), B.card ≤ g n ∧ (↑(∏ a ∈ A, a) : ℤ) ∣ ∏ b ∈ B, b
  by_cases hz : 0 ∈ Ioc s (s+M)
  · exact ⟨{0}, singleton_subset_iff.mpr hz, by simp; omega, by simp⟩
  rw [mem_Ioc] at hz
  by_cases hs : 0 ≤ s
  · obtain ⟨B,sub,card,div⟩ := pos s.toNat
    refine ⟨B.image (fun b : Nat => (b : Int)), ?_, card_image_le.trans card, ?_⟩
    · intro y hy
      obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
      have := mem_Ioc.mp (sub hb)
      rw [mem_Ioc]
      omega
    · rw [prod_image (by intro x _ y _ h; simpa using h : Set.InjOn (fun b : Nat => (b : Int)) ↑B)]
      simpa only [Nat.cast_prod] using Int.natCast_dvd_natCast.mpr div
  · obtain ⟨B,sub,card,div⟩ := pos (-s-M-1).toNat
    refine ⟨B.image (fun b : Nat => -(b : Int)), ?_, card_image_le.trans card, ?_⟩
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

/-- Allowing signed translates leaves the least uniform budget unchanged. -/
theorem signed_least (n : ℕ) (hn : 0 < n) :
    IsLeast {k : ℕ | SignedSuffices n k} (g n) := by
  refine ⟨signed_g n hn,?_⟩
  intro k h
  obtain ⟨A,M,s,c,hm,b,e⟩ := (g_isGreatest n hn).1
  have top : A.sup id = M :=
    le_antisymm (Finset.sup_le (fun a ha => (b a ha).2)) (Finset.le_sup (f := id) hm)
  obtain ⟨B,sub,card,dvd⟩ := h A c (fun a ha => (b a ha).1) s
  rw [top] at sub
  have nz (x : ℤ) (hx : x ∈ B) : 0 ≤ x := by
    have := mem_Ioc.mp (sub hx)
    omega
  have inj : Set.InjOn Int.toNat (B : Set ℤ) := by
    intro x hx y hy eq
    have := nz x hx
    have := nz y hy
    omega
  rw [← e]
  apply le_trans _ (card_image_le (f := Int.toNat) |>.trans card)
  apply Nat.sInf_le (s := coverSizes A M s)
  refine ⟨B.image Int.toNat,?_,rfl,?_⟩
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    have := mem_Ioc.mp (sub hx)
    rw [mem_Ioc]
    omega
  · apply Int.natCast_dvd_natCast.mp
    have cast : (↑(∏ y ∈ B.image Int.toNat, y) : ℤ) = ∏ x ∈ B, x := by
      rw [prod_image inj, Nat.cast_prod]
      exact prod_congr rfl (fun x hx => Int.toNat_of_nonneg (nz x hx))
    rw [cast]
    exact dvd

theorem signedTau_attained (A : Finset ℕ) (s : ℤ) (hA : 0 < A.card)
    (h : ∀ a ∈ A, 2 ≤ a) : signedTau A s ∈ signedSizes A s := by
  obtain ⟨B,sub,_,dvd⟩ := (signed_least A.card hA).1 A rfl h s
  exact Nat.sInf_mem ⟨B.card,B,sub,rfl,dvd⟩

theorem signed_maximum (n : ℕ) (hn : 0 < n) : IsGreatest (signedValues n) (g n) := by
  have upper : ∀ k ∈ signedValues n, k ≤ g n := by
    rintro _ ⟨A,hc,lo,s,rfl⟩
    obtain ⟨B,sub,sz,dvd⟩ := (signed_least n hn).1 A hc lo s
    exact (Nat.sInf_le (s := signedSizes A s) ⟨B,sub,rfl,dvd⟩).trans sz
  have hne : (signedValues n).Nonempty := by
    obtain ⟨A,_,_,hc,_,lo,_⟩ := (g_isGreatest n hn).1
    exact ⟨_,A,hc,fun a ha => (lo a ha).1,0,rfl⟩
  have mem := Nat.sSup_mem hne (show BddAbove (signedValues n) from ⟨g n,fun _ h => upper _ h⟩)
  have suff : SignedSuffices n (signedG n) := by
    intro A hc lo s
    obtain ⟨B,sub,sz,dvd⟩ := signedTau_attained A s (by omega) lo
    refine ⟨B,sub,?_,dvd⟩
    rw [sz]
    exact le_csSup ⟨g n, fun _ h => upper _ h⟩
      (show signedTau A s ∈ signedValues n from ⟨A,hc,lo,s,rfl⟩)
  have eq : signedG n = g n := le_antisymm (upper _ mem) ((signed_least n hn).2 suff)
  exact ⟨eq ▸ (show signedG n ∈ signedValues n from mem),fun _ h => upper _ h⟩

theorem signedG_eq (n : ℕ) (hn : 0 < n) : signedG n = g n :=
  (signed_maximum n hn).csSup_eq

end Erdos708.IntegralBound.Article
