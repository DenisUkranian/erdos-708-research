import Lean

namespace Erdos708.BelowHalf

def h (x : Rat) : Rat := max x 0

def eta : Rat := 1/4400
def a : Rat := 1/2-eta
def cheap : Rat := 99/500
def k : Rat := 223/250
def m : Rat := 253/200
def L : Rat := 127/50
def r : Rat := 1/(3/2-3*eta)
def reserve (b : Rat) : Rat := b^3/6-b^4/12-b^5/120
def fourRatio : Rat := k^2/(2*(1-2*k/3))
def threeRatio : Rat := k/(1-k)

def term (x : Rat) : Nat → Rat
  | 0 => 1
  | n+1 => term x n * x / (n+1 : Nat)

def expUpper (x : Rat) : Rat :=
  ((List.range 13).map (term x)).foldl (· + ·) 0 +
    term x 13 / (1-x/14)

theorem largeMass :
    (0 : Rat) < m ∧ m < 14 ∧ expUpper m < 71/20 ∧
      1+(3:Rat)/2500 < m-(1-(3:Rat)/250)*m^2/6 := by cbv

theorem cheap_cutoff :
    (List.range 6).foldl (fun t n => t + term (347/500) n) (0 : Rat) > 2 ∧
      cheap + (347:Rat)/500 = k := by cbv

theorem little_mass_budget :
    (1/2-3*eta : Rat) > (1/2+eta)*fourRatio+4*eta*threeRatio ∧
      (1-k-k^3/24)/3 > r-2/3 ∧ 2/3 < r ∧ 0 < a := by cbv

theorem reserve_budget :
    m/a < L ∧
      eta*L < reserve cheap / 2 ∧
      reserve cheap / 2 < (reserve (3/5)-(L-13/10)/56)/2 ∧
      (m+eta*L)/(1-2*eta) < 1267/1000 ∧
      (0 : Rat) < 3-1267/1000 ∧ (3-1267/1000 : Rat)^2 > 3 := by cbv

theorem target_many (n e z eps : Rat) (hn : 3 ≤ n) (heps : 0 ≤ eps)
    (hz : -eps*n ≤ z) :
    (1/2-3*eps)*(n-2)+e ≤ h (n/2+z+e-1) := by
  have hm : eps*n ≤ eps*(3*(n-2)) :=
    Rat.mul_le_mul_of_nonneg_left (by grind) heps
  unfold h
  grind

theorem target_pair (e z : Rat) (hz : 0 ≤ z) : e ≤ h (z+e) := by
  unfold h
  grind

theorem source_many (n e z eps : Rat) (hn : 4 ≤ n)
    (he : 0 ≤ e) (heps : 0 ≤ eps) (hz : z ≤ eps*n) :
    h (n/2+z+e-2) ≤ (1/2+eps)*(n-4)+4*eps+e := by
  have hn0 : 0 ≤ n-4 := by grind
  have hm := Rat.mul_nonneg (show (0:Rat) ≤ 1/2+eps by grind) hn0
  unfold h
  grind

theorem chord (x bound cut : Rat) (hx : 0 ≤ x) (hxb : x ≤ bound)
    (hc : 0 ≤ cut) (hcb : cut ≤ bound) :
    bound * h (x-cut) ≤ (bound-cut)*x := by
  unfold h
  by_cases hpeak : cut ≤ x
  · have hm := Rat.mul_le_mul_of_nonneg_left hxb hc
    rw [show max (x-cut) 0 = x-cut by grind]
    grind
  · have hm := Rat.mul_nonneg (show 0 ≤ bound-cut by grind) hx
    rw [show max (x-cut) 0 = 0 by grind]
    grind

theorem wedge_modulus {p q s H : Nat} (hqs : q ≤ s) (h : p*s*s ≤ H) :
    p*q*s ≤ H := by
  have h1 : p*q ≤ p*s := Nat.mul_le_mul_left p hqs
  exact Nat.le_trans (Nat.mul_le_mul_right s h1) h

theorem wedge_modulus_other {p q s H : Nat} (hps : p ≤ s) (h : q*s*s ≤ H) :
    p*q*s ≤ H := by
  have h1 : q*p ≤ q*s := Nat.mul_le_mul_left q hps
  rw [Nat.mul_comm p q]
  exact Nat.le_trans (Nat.mul_le_mul_right s h1) h

#print axioms largeMass
#print axioms cheap_cutoff
#print axioms little_mass_budget
#print axioms reserve_budget
#print axioms target_many
#print axioms target_pair
#print axioms source_many
#print axioms chord
#print axioms wedge_modulus
#print axioms wedge_modulus_other

end Erdos708.BelowHalf
