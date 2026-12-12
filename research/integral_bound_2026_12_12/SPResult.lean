import SPPay
import SPCount
import ScopedLaw

/-! The sharp second term for semiprimes. The upper argument formalizes
the counting proof in foundations/semiprimes/second-order.md. -/
namespace Erdos708.IntegralBound
open Finset Real Asymptotics Filter

theorem spgraph_exists (A : Finset ℕ) (M s : ℕ) (h : SemiprimeSource A)
    (b : ∀ a ∈ A, 2 ≤ a ∧ a ≤ M) :
    ∃ G : SPGraph, G.A = A ∧ G.M = M ∧ G.s = s := by
  have pair (a : ℕ) (ha : a ∈ A) :
      ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ a = p*q := by
    obtain ⟨p,q,hp,hq,e⟩ := h a ha
    rcases le_total p q with l|l
    · exact ⟨p,q,hp,hq,l,e⟩
    · exact ⟨q,p,hq,hp,l,e.trans (Nat.mul_comm _ _)⟩
  choose! p q hp hq ord row using pair
  let f := fun a : ℕ => s/a*a + a
  have site (a : ℕ) (ha : a ∈ A) : f a ∈ Ioc s (s+M) := by
    have := b a ha
    have e := Nat.mod_add_div s a
    rw [Nat.mul_comm a] at e
    have := Nat.mod_lt s (by omega : 0 < a)
    rw [mem_Ioc]
    unfold f
    omega
  exact ⟨⟨A,M,s,p,q,f,hp,hq,ord,row,b,site,fun _ _ =>
    dvd_add (Nat.dvd_mul_left _ _) (dvd_refl _)⟩,rfl,rfl,rfl⟩

theorem tau_semiprime_upper (A : Finset ℕ) (M s : ℕ) (h : SemiprimeSource A)
    (b : ∀ a ∈ A, 2 ≤ a ∧ a ≤ M) :
    (tau A M s:ℝ) + √(6*(A.card:ℝ)+225) ≤ 2*(A.card:ℝ)+15 := by
  obtain ⟨G,rfl,rfl,rfl⟩ := spgraph_exists A M s h b
  let u := G.S + G.T.card
  have cg : 6 * G.A.card ≤ u^2 + 30*u := G.count_edges
  have sv : tau G.A G.M G.s + u ≤ 2*G.A.card := by
    unfold u
    have := G.saving
    omega
  have c : 6*(G.A.card:ℝ) ≤ (u:ℝ)^2+30*(u:ℝ) := by exact_mod_cast cg
  have d : (tau G.A G.M G.s:ℝ) + u ≤ 2*(G.A.card:ℝ) := by exact_mod_cast sv
  have r : √(6*(G.A.card:ℝ)+225) ≤ (u:ℝ)+15 :=
    Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith⟩
  linarith

theorem pair_bounds (n : ℕ) (hn : 0 < n) :
    2*(n:ℝ) - √(6*(n:ℝ)) + 1/2 < (gOn PairClass n:ℝ) ∧
    (gOn PairClass n:ℝ) ≤ 2*(n:ℝ) - √(6*(n:ℝ)+225) + 15 := by
  have h := bounds_on PairClass (fun A M ha => Or.inr (Or.inl (pair_in_omega A M ha)))
    (fun _ _ _ ha => ha) n hn
  refine ⟨h.1,?_⟩
  have ne : (valuesOn PairClass n).Nonempty := by
    obtain ⟨A,M,s,c,m,b,_,pair,_⟩ := large_band_witness n (6*n) 0 hn (by nlinarith)
    exact ⟨_,A,M,s,c,m,b,pair,rfl⟩
  have up : 2*n ∈ upperBounds (valuesOn PairClass n) := by
    rintro _ ⟨A,M,s,c,m,b,_,rfl⟩
    have v : tau A M s ≤ g n := (g_isGreatest _ hn).2 ⟨A,M,s,c,m,b,rfl⟩
    exact v.trans (g_lt_two_mul_unconditional n hn).le
  have mem : gOn PairClass n ∈ valuesOn PairClass n := Nat.sSup_mem ne ⟨_,up⟩
  obtain ⟨A,M,s,c,_,b,pr,e⟩ := mem
  have r := tau_semiprime_upper A M s pr b
  rw [c,e] at r
  linarith

theorem pair_second_term :
    (fun n : ℕ => (gOn PairClass n:ℝ) - (2*(n:ℝ) - √(6*(n:ℝ))))
      =O[atTop] (fun _ => (1:ℝ)) := by
  apply IsBigO.of_bound 15
  filter_upwards [eventually_ge_atTop 1] with n hn
  have h := pair_bounds n hn
  rw [norm_one, mul_one, Real.norm_eq_abs, abs_le]
  have b := Real.sqrt_le_sqrt (show 6*(n:ℝ) ≤ 6*(n:ℝ)+225 by linarith)
  constructor <;> linarith [h.1,h.2]

#print axioms pair_bounds
#print axioms pair_second_term
end Erdos708.IntegralBound
