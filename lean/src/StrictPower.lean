import Lean

namespace Erdos708.IntegralBound

/-- Arithmetic step in Lemma 8. Prices, weights, and the surplus E are
scaled by D. X is the integer part of M/P^k and K is the scaled value of
min(k z_P, 2). The pure powers give H(P^k) = K-D and
H(P^(k-1)) ≥ max (K-D-z) 0. If both weights are positive, P is distinct
from 2 and 3, so the unused 4P^k term is available whenever X ≥ 4. -/
theorem strict_power (D X K z z₂ w₂ w₃ E : Int)
    (hD : 0 < D) (hX : 1 ≤ X)
    (hz : 0 ≤ z ∧ z ≤ D) (hK : K ≤ 2 * D)
    (hhigh : 2 * D < K + z) (hthird : 4 * D < 3 * K)
    (hsmall : X < 2 → 91 * D < 50 * K)
    (hmiddle : 2 ≤ X → X < 4 → 82 * D < 50 * K)
    (hw : 0 ≤ w₂ ∧ w₂ ≤ D) (hw₃ : 0 ≤ w₃ ∧ w₃ ≤ D)
    (hprice₂ : 0 < w₂ → 6 * z₂ < D)
    (hweight : 0 < min w₂ w₃ → 2 ≤ X → w₂ ≤ 2 * D - K)
    (hpure : K - D + max (K - D - z) 0 - (D - z) ≤ E)
    (hfour : 0 < min w₂ w₃ → 4 ≤ X → min (D - 2 * z₂) (K - D) ≤ E) :
    min w₂ w₃ < 2 * E := by
  have hscale : 0 ≤ D := Int.le_of_lt hD
  have hpos : 0 < E := by omega
  by_cases hwpos : 0 < min w₂ w₃
  · have hpowers : 2 * K - 3 * D ≤ E := by omega
    by_cases htwo : 2 ≤ X
    · have hwbound := hweight hwpos htwo
      by_cases hbig : 4 ≤ X
      · have hterm := hfour hwpos hbig
        have hz₂ := hprice₂ (by omega)
        omega
      · have hmid := hmiddle htwo (by omega)
        omega
    · have hlo := hsmall (by omega)
      omega
  · omega

#print axioms strict_power
end Erdos708.IntegralBound
