import Lean

set_option maxRecDepth 20000
set_option maxHeartbeats 250000000

namespace Erdos708.RootedTenth

def scale : Nat := 1000000

def pairData : List (Nat × Nat) := [
  (1491655, 6472),  (1469676, 6514),  (1448170, 6557),  (1427117, 6600),
  (1406498, 6644),  (1386295, 6688),  (1366492, 6734),  (1347074, 6779),
  (1328026, 6825),  (1309334, 6872),  (1290985, 6920),  (1272966, 6968),
  (1255267, 7017),  (1237875, 7067),  (1220780, 7117),  (1203973, 7168),
  (1187444, 7220),  (1171183, 7272),  (1155183, 7326),  (1139435, 7380),
  (1123931, 7434),  (1108663, 7490),  (1093625, 7547),  (1078810, 7604),
  (1064211, 7662),  (1049823, 7722),  (1035638, 7782),  (1021652, 7843),
  (1007858, 7905),  (994253, 7968),  (980830, 8032),  (967585, 8097),
  (954512, 8163),  (941609, 8230),  (928870, 8298),  (916291, 8368),
  (903869, 8438),  (891599, 8510),  (879477, 8583),  (867501, 8658),
  (855667, 8733),  (843971, 8810),  (832410, 8888),  (820981, 8968),
  (809681, 9049),  (798508, 9132),  (787458, 9216),  (776529, 9302),
  (765718, 9389),  (755023, 9478),  (744441, 9569),  (733970, 9661),
  (723607, 9756),  (713350, 9852),  (703198, 9950)
]

def quarticLogs : List Nat := [
  117784,  271934,  405466,  523249,  628609,  723919,
  810931,  890973,  965081,  1034074,  1098613,  1159237,
  1216396,  1270463,  1321756,  1370547,  1417067,  1461518
]

def denominatorNumerator (s : Nat) : Nat :=
  let pairs := (s - 693148)^2 + 2 * (pairData.map fun (cut, mass) =>
    (s - cut) * mass).sum
  6 * scale^3 + 6 * s * scale^2 + 3 * scale * pairs + (s - 1098613)^3

def quarticNumerator (s : Nat) : Nat :=
  let cuts := 0 :: (quarticLogs.map (min s)) ++ [s]
  let weights := List.zipWith (fun a b => b-a) cuts cuts.tail
  let base := (2 * scale)^4 + 2
  let packed := weights.foldr (fun w rest => w + base * rest) 0
  (packed^4 % base^29) % (base - 1)

def canonicalComplementNumerator (s : Nat) : Nat :=
  72 * scale^4 + 12 * s^2 * scale^2 - (48 * s * scale^3 + quarticNumerator s)

def cellOK (i : Nat) : Bool :=
  let s := 960000 + 2000 * i
  decide (1001 * 432 * scale^7 <
    1000 * denominatorNumerator s * canonicalComplementNumerator (s + 2000))

theorem grid_certificate : (List.range 273).all cellOK = true := by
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

def pairDataOK : Bool := (pairData.zipIdx 45).all fun ((cut,mass),i) =>
  upperOK 200 i cut && lowerOK (200-i) (199-i) mass

def quarticLogsOK : Bool := (quarticLogs.zipIdx 6).all fun (x,i) =>
  upperOK (9*i) 48 x

theorem log_certificates :
    pairDataOK && quarticLogsOK && upperOK 2 1 693148 &&
      upperOK 3 1 1098613 && upperOK 9 2 1504078 := by
  decide

theorem table_shape :
    pairData.length = 55 ∧ quarticLogs.length = 18 ∧
      quarticLogs.Pairwise (· ≤ ·) := by decide

#print axioms grid_certificate
#print axioms log_certificates
#print axioms table_shape

end Erdos708.RootedTenth
