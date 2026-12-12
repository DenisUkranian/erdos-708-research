import IntegralBoundStart

/-!
Integer accounting for Lemma 9.  The exceptional-case inequalities here
are conditional arithmetic implications, not yet the unrestricted row lemma.
-/
namespace Erdos708.IntegralBound

structure Ticket where
  units : Int
  portion : Int

theorem ticket_sum_le (K B : Int) (ts : List Ticket)
    (hK : 0 < K)
    (hw : (ts.map Ticket.units).sum ≤ K)
    (h : ∀ t ∈ ts, K * t.portion ≤ t.units * B)
    (hB : 0 ≤ B) :
    (ts.map Ticket.portion).sum ≤ B := by
  have hlocal : K * (ts.map Ticket.portion).sum ≤
      (ts.map Ticket.units).sum * B := by
    clear hw
    induction ts with
    | nil => simp
    | cons t rest ih =>
      have ht := h t (by simp)
      have hr : ∀ s ∈ rest, K * s.portion ≤ s.units * B := by
        intro s hs
        exact h s (by simp [hs])
      have hrest := ih hr
      simp only [List.map_cons, List.sum_cons, Int.mul_add, Int.add_mul]
      omega
  have hweight := Int.mul_le_mul_of_nonneg_right hw hB
  have htotal : K * (ts.map Ticket.portion).sum ≤ K * B := by
    calc
      K * (ts.map Ticket.portion).sum ≤
          (ts.map Ticket.units).sum * B := hlocal
      _ ≤ K * B := hweight
  exact Int.le_of_mul_le_mul_left htotal hK

theorem row_from_tickets (D K : Int) (r : Row) (ts : List Ticket)
    (hK : 0 < K)
    (hrow : r.charge ≤ (ts.map Ticket.portion).sum)
    (hweight : (ts.map Ticket.units).sum ≤ K)
    (hcap : ∀ t ∈ ts,
      K * t.portion ≤ t.units * max (2 * D - r.price) 0) :
    admissible D r := by
  have hb : 0 ≤ max (2 * D - r.price) 0 := le_max_right _ _
  have ht := ticket_sum_le K (max (2 * D - r.price) 0)
    ts hK hweight hcap hb
  unfold admissible
  omega

theorem row_two_large_and_two
    (D zp zq z2 tp tq t2 : Int)
    (hD : 0 ≤ D)
    (hp : 2 * tp ≤ D - zp)
    (hq : 2 * tq ≤ D - zq)
    (h2 : 6 * t2 ≤ D - 6 * z2)
    (hzp : 3 * zp ≤ 2 * D)
    (hzq : 3 * zq ≤ 2 * D) :
    tp + tq + t2 ≤ max (2 * D - (zp + zq + z2)) 0 := by
  omega

theorem row_two_large_and_three
    (D zp zq z3 tp tq t3 : Int)
    (hD : 0 ≤ D)
    (hp : 2 * tp ≤ D - zp)
    (hq : 2 * tq ≤ D - zq)
    (h3 : 4 * t3 ≤ D - 4 * z3)
    (hzp : 3 * zp ≤ 2 * D)
    (hzq : 3 * zq ≤ 2 * D) :
    tp + tq + t3 ≤ max (2 * D - (zp + zq + z3)) 0 := by
  omega

theorem row_two_large_and_four
    (D zp zq z2 tp tq t4 : Int)
    (hD : 0 ≤ D)
    (hp : 2 * tp ≤ D - zp)
    (hq : 2 * tq ≤ D - zq)
    (h4 : 6 * t4 ≤ 2 * D - 12 * z2)
    (hzp : 3 * zp ≤ 2 * D)
    (hzq : 3 * zq ≤ 2 * D) :
    tp + tq + t4 ≤ max (2 * D - (zp + zq + 2 * z2)) 0 := by
  omega

theorem row_small_cofactor_two_p
    (D zp z2 tp t2 : Int)
    (hp : 2 * tp ≤ D - zp)
    (h2 : 6 * t2 ≤ D - 6 * z2)
    (hzp : 3 * zp ≤ 2 * D) :
    tp + t2 ≤ D - zp - z2 := by
  omega

theorem row_with_large_prime
    (D w zq tq td : Int)
    (hsmall : w < D)
    (hq : tq ≤ D - zq)
    (hd : td ≤ D - w)
    (hzq : zq ≤ D) :
    tq + td ≤ max (2 * D - (w + zq)) 0 := by
  omega

#print axioms ticket_sum_le
#print axioms row_from_tickets
#print axioms row_two_large_and_two
#print axioms row_two_large_and_three
#print axioms row_two_large_and_four
#print axioms row_small_cofactor_two_p
#print axioms row_with_large_prime

end Erdos708.IntegralBound
