import Std
import Lean

namespace Erdos708.BipartiteCompression

/-- Quadratic mass restricted to many small primes is bounded by the third
    factorial moment. The statement uses six times the binomial coefficient. -/
theorem tail_charge (K n : Rat) (hK : 20 ≤ K) (hn : K + 1 ≤ n) :
    6*K*n*n ≤ 7*n*(n-1)*(n-2) := by
  have nn : 0 ≤ n := by grind
  have n2 : 0 ≤ n*n := Rat.mul_nonneg nn nn
  have a := Rat.mul_le_mul_of_nonneg_right (show K ≤ n by grind) n2
  have b := Rat.mul_nonneg nn (show 0 ≤ n-21 by grind)
  have c := Rat.mul_nonneg nn (show 0 ≤ n*(n-21)+14 by grind)
  grind

/-- Pointwise lower and upper Bonferroni polynomials on a Boolean mask. -/
theorem bonferroni_pointwise (n : Nat) :
    let z : Rat := n
    let occupied : Rat := if n=0 then 0 else 1
    2*z-z*(z-1) ≤ 2*occupied ∧
    6*occupied ≤ 6*z-3*z*(z-1)+z*(z-1)*(z-2) := by
  cases n with
  | zero => native_decide
  | succ n =>
    cases n with
    | zero => native_decide
    | succ n =>
      cases n with
      | zero => native_decide
      | succ n =>
        have hn : (0:Rat) ≤ (n:Rat) := by exact_mod_cast (Nat.zero_le n)
        have a := Rat.mul_nonneg (show 0 ≤ (n:Rat)+2 by grind) (show 0 ≤ (n:Rat)+1 by grind)
        have b := Rat.mul_nonneg hn a
        simp
        grind

/-- Exact rational arithmetic for the strict linear saving. -/
theorem numerical_margin (r : Rat) (hr : 0 ≤ r) (hr' : r ≤ 1/625) :
    r*r/10 + (4/3)*r*r*r ≤ r*r/(214/25) := by
  have a := Rat.mul_nonneg hr hr
  have b := Rat.mul_le_mul_of_nonneg_right hr' a
  grind

end Erdos708.BipartiteCompression
