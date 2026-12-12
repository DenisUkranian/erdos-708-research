import BaseHall

/-! Counting new sites by taking the quotients of consecutive multiples of d.
A label e excludes a quotient exactly when e/gcd(d,e) divides it. -/
namespace Erdos708.IntegralBound
open Finset

private theorem quotient_dvd (d e x : Nat) (hd : 0 < d) :
    e / Nat.gcd d e ∣ x ↔ e ∣ x*d := by
  have eq : e / Nat.gcd d e * d = Nat.lcm d e := by
    apply Nat.mul_left_cancel (Nat.gcd_pos_of_pos_left e hd)
    rw [← Nat.mul_assoc, Nat.mul_div_cancel' (Nat.gcd_dvd_right d e),
        Nat.gcd_mul_lcm, Nat.mul_comm]
  constructor
  · intro h
    have div := Nat.dvd_lcm_right d e
    rw [← eq] at div
    exact div.trans (Nat.mul_dvd_mul_right h d)
  · intro h
    apply Nat.dvd_of_mul_dvd_mul_right hd
    rw [eq]
    exact Nat.lcm_dvd (Nat.dvd_mul_left _ _) h

/-- Among m consecutive quotients there are at most loss sites
occupied by earlier labels whenever their union is covered by qs. -/
theorem private_sites (M s d : Nat) (earlier qs : List Nat) (m loss : Nat)
    (hd : 0 < d) (hm : m ≤ M/d)
    (cov : ∀ e ∈ earlier, ∃ q ∈ qs, q ∣ e / Nat.gcd d e)
    (hloss : ∀ r : Nat, (qs.toFinset.biUnion (baseBank m r)).card ≤ loss) :
    m - loss ≤ (baseBank M s d \ earlier.toFinset.biUnion (baseBank M s)).card := by
  let r := s/d
  let U := Ioc r (r+m)
  let B := qs.toFinset.biUnion (baseBank m r)
  have count : U.card = m := by simp [U]
  have hb : B.card ≤ loss := hloss r
  have step : m - loss ≤ (U \ B).card := by
    have := le_card_sdiff B U
    omega
  apply step.trans
  refine card_le_card_of_injOn (fun x => x*d) ?_ ?_
  · intro x hx
    obtain ⟨hx,miss⟩ := mem_sdiff.mp hx
    obtain ⟨lo,hi⟩ := mem_Ioc.mp hx
    have low : s < x*d := (Nat.div_lt_iff_lt_mul hd).mp lo
    have up : x*d ≤ s + M := (Nat.le_div_iff_mul_le hd).mp
      (hi.trans ((Nat.add_le_add_left hm r).trans Nat.div_add_div_le_add_div))
    refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨low,up⟩,
      Nat.dvd_mul_left _ _⟩, ?_⟩
    intro old
    obtain ⟨e,he,he'⟩ := mem_biUnion.mp old
    obtain ⟨q,hq,div⟩ := cov e (List.mem_toFinset.mp he)
    have hxe : e ∣ x*d := (mem_filter.mp he').2
    have hxq : q ∣ x := div.trans ((quotient_dvd d e x hd).mpr hxe)
    exact miss (mem_biUnion.mpr ⟨q,List.mem_toFinset.mpr hq,mem_filter.mpr ⟨hx,hxq⟩⟩)
  · intro x _ y _ h
    exact Nat.mul_right_cancel hd h

/-- Conversely the available quotients are a subset of the quotients
avoiding every modulus in qs if each modulus is excluded by an earlier label. -/
theorem private_upper (M s d : Nat) (earlier qs : List Nat) (m u : Nat)
    (hd : 0 < d) (hm : (M+d-1)/d ≤ m)
    (cov : ∀ q ∈ qs, ∃ e ∈ earlier, e / Nat.gcd d e ∣ q)
    (hcount : ∀ r : Nat, ((Finset.Ioc r (r+m)).filter (fun x => ∀ q ∈ qs, ¬q ∣ x)).card ≤ u) :
    (baseBank M s d \ earlier.toFinset.biUnion (baseBank M s)).card ≤ u := by
  apply le_trans _ (hcount (s/d))
  refine card_le_card_of_injOn (fun x => x/d) ?_ ?_
  · intro x hx
    obtain ⟨hx,miss⟩ := mem_sdiff.mp hx
    obtain ⟨hx,div⟩ := mem_filter.mp hx
    have eq : x/d*d = x := Nat.div_mul_cancel div
    refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨?_, ?_⟩, ?_⟩
    · exact (Nat.div_lt_iff_lt_mul hd).mpr (eq.symm ▸ (mem_Ioc.mp hx).1)
    · have hs := (Nat.div_le_iff_le_mul hd).mp (le_refl (s/d))
      have hM := (Nat.div_le_iff_le_mul hd).mp hm
      have hi := (mem_Ioc.mp hx).2
      apply (Nat.div_le_iff_le_mul hd).mpr
      rw [Nat.add_mul]
      omega
    · intro q hq hdiv
      obtain ⟨e,he,divisor⟩ := cov q hq
      have he' := (quotient_dvd d e (x/d) hd).mp (divisor.trans hdiv)
      rw [eq] at he'
      exact miss (mem_biUnion.mpr ⟨e,List.mem_toFinset.mpr he,mem_filter.mpr ⟨hx,he'⟩⟩)
  · intro x hx y hy eq
    have dx : d ∣ x := (mem_filter.mp (mem_sdiff.mp hx).1).2
    have dy : d ∣ y := (mem_filter.mp (mem_sdiff.mp hy).1).2
    calc
      x = x/d*d := (Nat.div_mul_cancel dx).symm
      _ = y/d*d := congrArg (· * d) eq
      _ = y := Nat.div_mul_cancel dy

#print axioms private_sites
#print axioms private_upper
end Erdos708.IntegralBound
