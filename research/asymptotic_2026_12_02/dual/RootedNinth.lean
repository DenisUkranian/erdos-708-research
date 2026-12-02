import Lean

set_option maxRecDepth 20000
set_option maxHeartbeats 200000000

namespace Erdos708.RootedNinth

def scale : Nat := 1000000

-- Upper bounds for log(200/i) and lower bounds for log((200-i)/(199-i)),
-- multiplied by scale, for 50 ≤ i < 100.
def pairData : List (Nat × Nat) := [
  (1386295, 6688),  (1366492, 6734),  (1347074, 6779),  (1328026, 6825),
  (1309334, 6872),  (1290985, 6920),  (1272966, 6968),  (1255267, 7017),
  (1237875, 7067),  (1220780, 7117),  (1203973, 7168),  (1187444, 7220),
  (1171183, 7272),  (1155183, 7326),  (1139435, 7380),  (1123931, 7434),
  (1108663, 7490),  (1093625, 7547),  (1078810, 7604),  (1064211, 7662),
  (1049823, 7722),  (1035638, 7782),  (1021652, 7843),  (1007858, 7905),
  (994253, 7968),  (980830, 8032),  (967585, 8097),  (954512, 8163),
  (941609, 8230),  (928870, 8298),  (916291, 8368),  (903869, 8438),
  (891599, 8510),  (879477, 8583),  (867501, 8658),  (855667, 8733),
  (843971, 8810),  (832410, 8888),  (820981, 8968),  (809681, 9049),
  (798508, 9132),  (787458, 9216),  (776529, 9302),  (765718, 9389),
  (755023, 9478),  (744441, 9569),  (733970, 9661),  (723607, 9756),
  (713350, 9852),  (703198, 9950)
]

-- Exponents and multinomial coefficients of the allowable quadruples.
def quarticData : List (Nat × Nat × Nat × Nat × Nat) := [
  (1, 1, 1, 1, 24),
  (1, 1, 2, 0, 12),
  (1, 2, 0, 1, 12),
  (1, 2, 1, 0, 12),
  (1, 3, 0, 0, 4),
  (2, 0, 1, 1, 12),
  (2, 0, 2, 0, 6),
  (2, 1, 0, 1, 12),
  (2, 1, 1, 0, 12),
  (2, 2, 0, 0, 6),
  (3, 0, 0, 1, 4),
  (3, 0, 1, 0, 4),
  (3, 1, 0, 0, 4),
  (4, 0, 0, 0, 1)
]

def denominatorNumerator (s : Nat) : Nat :=
  let pairs := (s - 693148)^2 + 2 * (pairData.map fun (cut, mass) =>
    (s - cut) * mass).sum
  6 * scale^3 + 6 * s * scale^2 + 3 * scale * pairs + (s - 1098613)^3

def canonicalComplementNumerator (s : Nat) : Nat :=
  let c0 := min s 693148
  let c1 := min s 847298
  let c2 := min s 1098613
  let b0 := c0
  let b1 := c1 - c0
  let b2 := c2 - c1
  let b3 := s - c2
  let quartic := (quarticData.map fun (i, j, k, l, coefficient) =>
    coefficient * b0^i * b1^j * b2^k * b3^l).sum
  72 * scale^4 + 12 * s^2 * scale^2 - (48 * s * scale^3 + quartic)

def cellOK (i : Nat) : Bool :=
  let s := 960000 + 1000 * i
  decide (1001 * 432 * scale^7 <
    1000 * denominatorNumerator s * canonicalComplementNumerator (s + 1000))

theorem grid_certificate : (List.range 427).all cellOK = true := by
  decide

def fineScale : Nat := 10^15

def atanhPolynomialLower (a b : Nat) : Nat :=
  ((List.range 32).map fun i =>
    (2 * fineScale * a^(2*i+1)) / ((2*i+1) * b^(2*i+1))).sum

def atanhTailUpper (a b : Nat) : Nat :=
  let denominator := 65 * b^63 * (b^2 - a^2)
  let numerator := 2 * fineScale * a^65
  (numerator + denominator - 1) / denominator

def upperOK (n d bound : Nat) : Bool :=
  let a := n-d
  let b := n+d
  let upper := atanhPolynomialLower a b + 32 + atanhTailUpper a b
  decide (upper * scale ≤ bound * fineScale)

def lowerOK (n d bound : Nat) : Bool :=
  decide (bound * fineScale ≤ atanhPolynomialLower (n-d) (n+d) * scale)

def pairDataOK : Bool := (pairData.zipIdx 50).all fun ((cut,mass),i) =>
  upperOK 200 i cut && lowerOK (200-i) (199-i) mass

theorem log_certificates :
    pairDataOK && upperOK 2 1 693148 && upperOK 7 3 847298 &&
      upperOK 3 1 1098613 && upperOK 4 1 1386295 := by
  decide

def factorial (n : Nat) : Nat := (List.range n).foldl (fun a i => a * (i+1)) 1

def expectedQuartic : List (Nat × Nat × Nat × Nat × Nat) :=
  (List.range 5).flatMap fun i =>
    (List.range 4).flatMap fun j =>
      (List.range 3).flatMap fun k =>
        (List.range 2).flatMap fun l =>
          if i+j+k+l = 4 ∧ i ≥ 1 ∧ k+l ≤ 2 then
            [(i,j,k,l,24/(factorial i * factorial j * factorial k * factorial l))]
          else []

theorem quartic_enumeration : expectedQuartic = quarticData := by decide

#print axioms grid_certificate
#print axioms log_certificates
#print axioms quartic_enumeration

end Erdos708.RootedNinth
