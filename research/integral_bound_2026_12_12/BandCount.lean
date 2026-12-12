import ExactBudget
import TriangularLower
import PrimeBands
import BandLoad

/-!
Two prime bands. We include the squares from the first band and every
cross-product. The selected rows force at least 2n+1−(2l+r) sites.
-/
namespace Erdos708.IntegralBound
open Finset

private theorem chosen_band_witness (n l r M0 : ℕ) (hn : 0 < n) (hl : 0 < l)
    (hk : 2*n ≤ l*(l+1)+2*l*r) :
    ∃ (A : Finset ℕ) (M s : ℕ), A.card = n ∧ M ∈ A ∧
      (∀ a ∈ A, 2 ≤ a ∧ a ≤ M) ∧ M0 ≤ M ∧
      (∀ a ∈ A, ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ a = p*q) ∧
      2*n+1 ≤ tau A M s + (2*l+r) := by
  classical
  obtain ⟨T,R,hT,hR,disT,prT,narrowT,sepT,distanceT⟩ :=
    prime_bands (l+M0) r (by omega)
  have size : l ≤ (T \ range M0).card := by
    have h := card_le_card_sdiff_add_card (s := T) (t := range M0)
    rw [card_range,hT] at h
    omega
  obtain ⟨L,hsub,hL⟩ := exists_subset_card_eq size
  have ltT : L ⊆ T := hsub.trans sdiff_subset
  have dis : Disjoint L R := disT.mono_left ltT
  let P := L ∪ R
  have subT : P ⊆ T ∪ R := Finset.union_subset_union ltT Subset.rfl
  have pr (p : ℕ) (hp : p ∈ P) := prT p (subT hp)
  have narrow (p : ℕ) (hp : p ∈ P) (q : ℕ) (hq : q ∈ P) := narrowT p (subT hp) q (subT hq)
  have sep (p : ℕ) (hp : p ∈ L) := sepT p (ltT hp)
  have distance (p : ℕ) (hp : p ∈ L) := distanceT p (ltT hp)
  let F := P.sym2 \ R.sym2
  have sub : R.sym2 ⊆ P.sym2 := by
    intro x hx
    obtain ⟨⟨p,q⟩,rfl⟩ := Sym2.mk_surjective x
    obtain ⟨hp,hq⟩ := mk_mem_sym2_iff.mp hx
    exact mk_mem_sym2_iff.mpr ⟨mem_union_right _ hp,mem_union_right _ hq⟩
  have enough : n ≤ (F.image Sym2.mul).card := by
    have hP : P.card = l+r := by rw [show P = L ∪ R from rfl, card_union_of_disjoint dis,hL,hR]
    rw [card_image_of_injOn ((pair_product_injective P pr).mono (show
      (↑F : Set (Sym2 ℕ)) ⊆ ↑P.sym2 from fun _ h => (mem_sdiff.mp h).1))]
    unfold F
    rw [card_sdiff_of_subset sub, card_sym2, card_sym2, hP, hR,
      Nat.choose_two_right,Nat.choose_two_right, Nat.add_sub_cancel,Nat.add_sub_cancel]
    have eq : (l+r+1)*(l+r) = (r+1)*r + (l*(l+1)+2*l*r) := by ring
    omega
  obtain ⟨A,hA,hAc⟩ := exists_subset_card_eq enough
  have row (a : ℕ) (ha : a ∈ A) : ∃ p ∈ L, ∃ q ∈ P, a = p*q := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp (hA ha)
    obtain ⟨⟨p,q⟩,rfl⟩ := Sym2.mk_surjective x
    have ⟨hp,hq⟩ := mk_mem_sym2_iff.mp (mem_sdiff.mp hx).1
    rcases mem_union.mp hp with pl | pr'
    · exact ⟨p,pl,q,hq,rfl⟩
    rcases mem_union.mp hq with ql | qr
    · exact ⟨q,ql,p,hp,Nat.mul_comm p q⟩
    exact False.elim ((mem_sdiff.mp hx).2 (mk_mem_sym2_iff.mpr ⟨pr',qr⟩))
  have source (a : ℕ) (ha : a ∈ A) : ∃ p ∈ P, ∃ q ∈ P, a = p*q := by
    obtain ⟨p,pl,q,hq,eq⟩ := row a ha
    exact ⟨p,mem_union_left _ pl,q,hq,eq⟩
  have ⟨m,hm,he⟩ := Finset.exists_mem_eq_sup A (card_pos.mp (by omega)) id
  obtain ⟨p,pl,q,hq,em⟩ := row m hm
  have top : A.sup id = p*q := he.trans em
  have pp : p ∈ P := mem_union_left _ pl
  have diameter (u : ℕ) (hu : u ∈ P) (v : ℕ) (hv : v ∈ P) :
      A.sup id < 2*(u*v) := by
    have pos := Nat.mul_pos (pr u hu).pos (pr v hv).pos
    rw [top]
    nlinarith [Nat.mul_le_mul (narrow p pp u hu) (narrow q hq v hv)]
  have sq (w : ℕ) (hw : w ∈ R) : A.sup id + w < w^2 := by
    rw [top]
    rcases mem_union.mp hq with ql | qr
    · exact lt_of_le_of_lt (Nat.add_le_add_right (Nat.mul_le_mul_left p
        (sep q ql w hw).le) w) (distance p pl w hw w hw)
    · exact distance p pl w hw q qr
  obtain ⟨s,hs,lo,lower⟩ := lower_from_two_bands L R A n hn hAc dis pr source diameter sq
  have hmax : A.sup id ∈ A := (show A.sup id = m from he).symm ▸ hm
  have bound : ∀ a ∈ A, 2 ≤ a ∧ a ≤ A.sup id :=
    fun a ha => ⟨lo a ha,Finset.le_sup (f := id) ha⟩
  have large : M0 ≤ A.sup id := by
    have hp : M0 ≤ p := le_of_not_gt (fun h => (mem_sdiff.mp (hsub pl)).2 (mem_range.mpr h))
    rw [top]
    exact hp.trans (Nat.le_mul_of_pos_right _ (pr q hq).pos)
  refine ⟨A,A.sup id,s-1,hAc,hmax,bound,large,?_,?_⟩
  · intro a ha
    obtain ⟨u,hu,v,hv,eq⟩ := source a ha
    exact ⟨u,v,pr u hu,pr v hv,eq⟩
  · obtain ⟨B,hB,hc,hd⟩ := tau_attained A (A.sup id) (s-1) bound
    have shifted : B ⊆ Ico s (s+A.sup id) := by
      intro b hb
      have h := mem_Ioc.mp (hB hb)
      rw [mem_Ico]
      omega
    have h := lower B shifted hd
    rw [hL,hR,hc] at h
    omega

theorem bands_lower (n l r : ℕ) (hn : 0 < n) (hl : 0 < l)
    (hk : 2*n ≤ l*(l+1)+2*l*r) :
    2*n+1 ≤ g n + (2*l+r) := by
  obtain ⟨A,M,s,hA,hm,bound,_,_,cost⟩ := chosen_band_witness n l r 0 hn hl hk
  have h : tau A M s ≤ g n := (g_isGreatest n hn).2 ⟨A,M,s,hA,hm,bound,rfl⟩
  exact cost.trans (Nat.add_le_add_right h _)

/-- For a center of cost t, the best split has l = ceil(t/3) and
r = t - 2l. The row capacity is exactly floor(t(t+1)/6). -/
theorem large_band_witness (n t M0 : ℕ) (hn : 0 < n) (cap : 6*n ≤ t*(t+1)) :
    ∃ (A : Finset ℕ) (M s : ℕ), A.card = n ∧ M ∈ A ∧
      (∀ a ∈ A, 2 ≤ a ∧ a ≤ M) ∧ M0 ≤ M ∧
      (∀ a ∈ A, ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ a = p*q) ∧
      2*n+1 ≤ tau A M s + t := by
  have ht : 2 ≤ t := by
    by_contra! h
    interval_cases t <;> simp at cap <;> omega
  let l := (t+2)/3
  let r := t-2*l
  have hl : 0 < l := by unfold l; omega
  have eq : t = 2*l+r := by unfold r l; omega
  have fit : 2*n ≤ l*(l+1)+2*l*r := by
    have cases : t = 3*l ∨ t+1 = 3*l ∨ t+2 = 3*l := by unfold l; omega
    rcases cases with h|h|h
    · nlinarith [congrArg (fun x : ℕ => x*l) eq, congrArg (fun x : ℕ => x*t) h,
        congrArg (fun x : ℕ => x*l) h]
    · nlinarith [congrArg (fun x : ℕ => x*l) eq, congrArg (fun x : ℕ => x*t) h,
        congrArg (fun x : ℕ => x*l) h]
    · by_contra! bad
      have jump : 2*n ≥ l*(l+1)+2*l*r+1 := by omega
      nlinarith [congrArg (fun x : ℕ => x*l) eq, congrArg (fun x : ℕ => x*t) h,
        congrArg (fun x : ℕ => x*l) h]
  obtain ⟨A,M,s,hA,hm,bound,large,source,cost⟩ := chosen_band_witness n l r M0 hn hl fit
  rw [← eq] at cost
  exact ⟨A,M,s,hA,hm,bound,large,source,cost⟩

theorem band_cost (n t : ℕ) (hn : 0 < n) (cap : 6*n ≤ t*(t+1)) :
    2*n+1 ≤ g n + t := by
  obtain ⟨A,M,s,hA,hm,bound,_,_,cost⟩ := large_band_witness n t 0 hn cap
  have h : tau A M s ≤ g n := (g_isGreatest n hn).2 ⟨A,M,s,hA,hm,bound,rfl⟩
  exact cost.trans (Nat.add_le_add_right h _)

#print axioms large_band_witness

noncomputable def deficit (n : ℕ) := 2*n - g n

theorem deficit_product (n : ℕ) (hn : 0 < n) :
    deficit n * (deficit n + 1) < 6*n := by
  by_contra! bad
  have := band_cost n (deficit n) hn bad
  unfold deficit at this
  have := g_lt_two_mul_unconditional n hn
  omega

theorem deficit_pos (n : ℕ) (hn : 0 < n) : 0 < deficit n :=
  Nat.sub_pos_of_lt (g_lt_two_mul_unconditional n hn)

#print axioms deficit_product
end Erdos708.IntegralBound
