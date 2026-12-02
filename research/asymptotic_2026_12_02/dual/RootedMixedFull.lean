import Lean

set_option maxRecDepth 20000
set_option maxHeartbeats 180000000

namespace Erdos708.RootedMixedFull

def scale : Nat := 1000000

def pairData: List (Nat × Nat) := [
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

def tripleCaps : Array Nat := #[2484908, 1791761, 1386296, 1098614, 875470, 693149, 538998, 405467, 287684, 182323]

def tripleCases : List (Nat × Nat × Nat × Nat) := [
  (1, 1, 1, 1), (1, 1, 2, 3), (1, 1, 3, 3), (1, 1, 4, 3),
  (1, 1, 5, 3), (1, 1, 6, 3), (1, 1, 7, 3), (1, 1, 8, 3),
  (1, 1, 9, 3), (1, 1, 10, 3), (1, 2, 2, 3), (1, 2, 3, 6),
  (1, 2, 4, 6), (1, 2, 5, 6), (1, 2, 6, 6), (1, 2, 7, 6),
  (1, 2, 8, 6), (1, 2, 9, 6), (1, 3, 3, 3), (1, 3, 4, 6),
  (1, 3, 5, 6), (1, 3, 6, 6), (1, 3, 7, 6), (1, 3, 8, 6),
  (1, 4, 4, 3), (1, 4, 5, 6), (1, 4, 6, 6), (1, 4, 7, 6),
  (1, 5, 5, 3), (1, 5, 6, 6), (2, 2, 2, 1), (2, 2, 3, 3),
  (2, 2, 4, 3), (2, 2, 5, 3), (2, 2, 6, 3), (2, 2, 7, 3),
  (2, 2, 8, 3), (2, 3, 3, 3), (2, 3, 4, 6), (2, 3, 5, 6),
  (2, 3, 6, 6), (2, 3, 7, 6), (2, 4, 4, 3), (2, 4, 5, 6),
  (2, 4, 6, 6), (2, 5, 5, 3), (3, 3, 3, 1), (3, 3, 4, 3),
  (3, 3, 5, 3), (3, 3, 6, 3), (3, 4, 4, 3), (3, 4, 5, 6),
  (4, 4, 4, 1)
]


def binMass (s i : Nat) : Nat :=
  let c := s - tripleCaps[i-1]!
  if i = 1 then c else c - (s - tripleCaps[i-2]!)

def denominatorNumerator (s : Nat) : Nat :=
  let pairs := (s - 693148)^2 + 2 * (pairData.map fun (cut, mass) =>
    (s - cut) * mass).sum
  let triples := (tripleCases.map fun (i,j,k,w) =>
    w * binMass s i * binMass s j * binMass s k).sum
  6 * scale^3 + 6 * s * scale^2 + 3 * scale * pairs + triples

def maxMass : Nat := 2540000

def complementNumerator (s t : Nat) : Nat :=
  let f4 := 720*scale^4 + 120*s^2*scale^2 - (480*t*scale^3 + 10*t^4)
  let f2 := 720*scale^4 + 120*s^2*scale^2 - (480*t*scale^3 + 8*t^3*scale + 2*t^4)
  let fL := 720*scale^4 + 60*s^2*scale^2 - (360*t*scale^3 + t^4 + 120*(maxMass-s)*scale^3)
  max f4 (max f2 fL)

def noLossOK (i : Nat) : Bool :=
  let s := 960000 + 500 * i
  decide (4320 * scale^7 <
    denominatorNumerator s * complementNumerator (s+500) (s+500))

def boundedLossOK (i : Nat) : Bool :=
  let s := 1300000 + 2000 * i
  let den := denominatorNumerator s
  let c := complementNumerator s (s+2000)
  decide (0 < c && 56 * 4320 * scale^7 < den * (56*c + 720 * scale^4))

theorem grid_no_loss : (List.range 680).all noLossOK = true := by decide

theorem grid_bounded_loss : (List.range 620).all boundedLossOK = true := by decide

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
    pairDataOK && upperOK 2 1 693148 &&
    ((List.range 10).all fun i => upperOK 12 (i+1) tripleCaps[i]!) := by decide

def tripleCaseReference : List (Nat × Nat × Nat × Nat) :=
  (List.range 10).flatMap fun a =>
  (List.range 10).flatMap fun b =>
  (List.range 10).filterMap fun c =>
    if a ≤ b ∧ b ≤ c ∧ a+b+c+3 ≤ 12 then
      some (a+1,b+1,c+1,if a=c then 1 else if a=b ∨ b=c then 3 else 6)
    else none

theorem triple_enumeration : tripleCases = tripleCaseReference := by decide

theorem base_slack :
    (3/5 : Rat)^3/6 - (3/5 : Rat)^4/12 - (3/5 : Rat)^5/120 >
      ((127/50 : Rat)-(13/10 : Rat))/56 := by cbv

def choose2 (k : Nat) : Nat := k*(k-1)/2
def choose3 (k : Nat) : Nat := k*(k-1)*(k-2)/6
def choose4 (k : Nat) : Nat := k*(k-1)*(k-2)*(k-3)/24

def h3 (k : Nat) : Nat := if k ≤ 1 then 3 else if k = 2 then 1 else 0

theorem polynomial_checks :
    ((List.range 8).all fun k =>
      decide (15 + 5 * choose2 k ≤ 5 * h3 (k+1) + 10*k + choose3 k + choose4 k)
      && (List.range 2).all fun y =>
        decide (30 + 5 * choose2 k ≤ 10 * h3 (k+y) + 15*k + choose4 k + 5*y)) = true := by decide

#print axioms grid_no_loss
#print axioms grid_bounded_loss
#print axioms log_certificates
#print axioms triple_enumeration
#print axioms base_slack
#print axioms polynomial_checks

end Erdos708.RootedMixedFull
