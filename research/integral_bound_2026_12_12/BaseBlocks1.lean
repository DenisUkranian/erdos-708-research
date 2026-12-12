import BaseHallQuick
import BaseDemandData

/-! Interval Hall certificates, lengths 2 through 949.
The table and nonnegative weighted orders are witnesses. Kernel reduction
checks demands, private-site gains and strict margins for each label. -/
namespace Erdos708.IntegralBound

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private def demand26 : HallTable := []

private def orders26 : HallMix := []

theorem hallBlock26 {M : Nat} (lo : 2 ≤ M) (hi : M ≤ 26) : BaseHallAt M :=
  hall_packed_sound (quickFloor_le lo) (coverAt26 hi demand26 (by decide +kernel))
    (w := orders26) (by decide +kernel)

private def demand50 : HallTable := [(6,2)]

private def orders50 : HallMix := [
    (4, [6])]

theorem hallBlock50 {M : Nat} (lo : 27 ≤ M) (hi : M ≤ 50) : BaseHallAt M :=
  hall_packed_sound (quickFloor_le lo) (coverAt50 hi demand50 (by decide +kernel))
    (w := orders50) (by decide +kernel)

private def demand99 : HallTable := [(6,4), (10,2), (12,2)]

private def orders99 : HallMix := [
    (3, [6,10]),
    (5, [12,10,6])]

theorem hallBlock99 {M : Nat} (lo : 51 ≤ M) (hi : M ≤ 99) : BaseHallAt M :=
  hall_packed_sound (quickFloor_le lo) (coverAt99 hi demand99 (by decide +kernel))
    (w := orders99) (by decide +kernel)

private def demand159 : HallTable := [(6,8), (10,4), (12,4), (14,2), (15,2), (20,1)]

private def orders159 : HallMix := [
    (47, [14,10,15,6]),
    (53, [12,6,20,10,15])]

theorem hallBlock159 {M : Nat} (lo : 100 ≤ M) (hi : M ≤ 159) : BaseHallAt M :=
  hall_packed_sound (quickFloor_le lo) (coverAt159 hi demand159 (by decide +kernel))
    (w := orders159) (by decide +kernel)

private def demand219 : HallTable := [(6,10), (10,6), (12,5), (14,3), (15,4), (18,1), (20,2), (21,1), (30,1)]

private def orders219 : HallMix := [
    (1, [12,15,20,18,6,10,21]),
    (1, [14,30,15,6,21,10])]

theorem hallBlock219 {M : Nat} (lo : 160 ≤ M) (hi : M ≤ 219) : BaseHallAt M :=
  hall_packed_sound (quickFloor_le lo) (coverAt219 hi demand219 (by decide +kernel))
    (w := orders219) (by decide +kernel)

private def demand289 : HallTable := [(6,14), (10,8), (12,7), (14,5), (15,7), (18,2), (20,4), (21,3), (22,1), (24,1), (28,1), (30,1), (35,1)]

private def orders289 : HallMix := [
    (1, [12,10,14,6,35,15,21]),
    (1, [15,20,28,10,6,21,22]),
    (1, [30,20,35,18,24,12,21,6,15,14,22])]

theorem hallBlock289 {M : Nat} (lo : 220 ≤ M) (hi : M ≤ 289) : BaseHallAt M :=
  hall_packed_sound (quickFloor_le lo) (coverAt289 hi demand289 (by decide +kernel))
    (w := orders289) (by decide +kernel)

private def demand359 : HallTable := [(6,17), (10,10), (12,9), (14,7), (15,8), (18,4), (20,5), (21,5), (22,1), (24,2), (28,2), (30,2), (35,2)]

private def orders359 : HallMix := [
    (48, [20,12,21,6,14,35,10,15,22]),
    (52, [18,30,24,28,15,35,6,21,10,14])]

theorem hallBlock359 {M : Nat} (lo : 290 ≤ M) (hi : M ≤ 359) : BaseHallAt M :=
  hall_packed_sound (quickFloor_le lo) (coverAt359 hi demand359 (by decide +kernel))
    (w := orders359) (by decide +kernel)

private def demand499 : HallTable := [(6,23), (10,15), (12,12), (14,10), (15,11), (18,6), (20,7), (21,7), (22,3), (24,4), (26,2), (28,4), (30,3), (33,1), (35,4), (36,2), (40,2), (42,1), (45,1), (60,1)]

private def orders499 : HallMix := [
    (2128, [24,20,12,6,10,14,15,21,22,26,33,35]),
    (364, [18,20,12,14,6,10,15,21,22,26,33,35]),
    (1430, [18,12,20,14,6,10,15,21,22,26,33,35]),
    (424, [30,14,12,6,10,15,21,22,26,33,35]),
    (335, [28,15,6,10,14,21,22,26,33,35]),
    (1284, [28,21,40,30,20,12,6,10,15,14,22,26,35,33]),
    (616, [35,10,28,36,18,24,12,6,14,15,22,21,26,33]),
    (677, [42,30,36,18,6,28,20,15,10,14,21,26,22,33,35]),
    (554, [45,30,40,18,10,24,15,6,28,14,21,22,26,33,35]),
    (794, [60,30,36,28,18,10,21,6,15,35,14,22,26,33]),
    (820, [35,60,45,15,40,36,12,20,6,14,10,21,22,26,33]),
    (575, [42,40,60,10,14,45,15,12,21,6,22,26,35,33])]

theorem hallBlock499 {M : Nat} (lo : 360 ≤ M) (hi : M ≤ 499) : BaseHallAt M :=
  hall_packed_sound (quickFloor_le lo) (coverAt499 hi demand499 (by decide +kernel))
    (w := orders499) (by decide +kernel)

private def demand574 : HallTable := [(6,24), (10,16), (12,14), (14,12), (15,12), (18,8), (20,8), (21,8), (22,5), (24,5), (26,2), (28,5), (30,5), (33,3), (35,5), (36,2), (40,3), (42,2), (44,1), (45,1), (56,1), (60,1)]

private def orders574 : HallMix := [
    (1, [28,18,24,20,45,35,10,15,12,6,22,14,21,33]),
    (1, [40,30,12,10,44,15,33,6,21,35,26,14]),
    (1, [60,56,42,14,36,24,20,21,30,12,6,22,15,35,10])]

theorem hallBlock574 {M : Nat} (lo : 500 ≤ M) (hi : M ≤ 574) : BaseHallAt M :=
  hall_packed_sound (quickFloor_le lo) (coverAt574 hi demand574 (by decide +kernel))
    (w := orders574) (by decide +kernel)

private def demand649 : HallTable := [(6,28), (10,18), (12,16), (14,13), (15,14), (18,8), (20,10), (21,9), (22,7), (24,6), (26,3), (28,6), (30,5), (33,4), (34,1), (35,6), (36,3), (39,1), (40,3), (42,2), (44,1), (45,2), (56,2), (60,1), (70,1)]

private def orders649 : HallMix := [
    (37, [40,60,70,56,14,18,12,6,45,10,15,44,34,35,22,33,21]),
    (63, [24,36,12,20,30,10,28,35,15,42,14,6,21,33,22,39,26])]

theorem hallBlock649 {M : Nat} (lo : 575 ≤ M) (hi : M ≤ 649) : BaseHallAt M :=
  hall_packed_sound (quickFloor_le lo) (coverAt649 hi demand649 (by decide +kernel))
    (w := orders649) (by decide +kernel)

private def demand799 : HallTable := [(6,34), (10,22), (12,18), (14,15), (15,17), (18,11), (20,11), (21,12), (22,8), (24,8), (26,6), (28,8), (30,6), (33,5), (34,2), (35,7), (36,4), (39,3), (40,5), (42,4), (44,2), (45,4), (55,1), (56,3), (60,3), (63,1), (70,2), (72,1)]

private def orders799 : HallMix := [
    (120, [72,24,56,36,15,14,35,10]),
    (170, [40,20,36,42,14,6,21,10,15,35]),
    (246, [60,20,28,42,35,12,15,21,33,22,10,6]),
    (1766, [60,24,20,42,36,30,15,56,12,10,28,14,6,35,21,55,26,33,39,22]),
    (1850, [56,28,63,14,45,72,35,15,12,18,20,21,6,10,55,22,33,26,39]),
    (1916, [18,12,30,6,44,21,10,33,22,15,35,39,26,55,14,34]),
    (1951, [70,30,35,24,28,14,12,40,20,18,15,6,10,21,22,33,26,39]),
    (1981, [40,60,36,20,42,28,45,21,70,6,14,35,34,15,44,10,39,22,33])]

theorem hallBlock799 {M : Nat} (lo : 650 ≤ M) (hi : M ≤ 799) : BaseHallAt M :=
  hall_packed_sound (quickFloor_le lo) (coverAt799 hi demand799 (by decide +kernel))
    (w := orders799) (by decide +kernel)

private def demand949 : HallTable := [(6,39), (10,25), (12,22), (14,18), (15,19), (18,13), (20,14), (21,14), (22,11), (24,9), (26,7), (28,10), (30,8), (33,6), (34,4), (35,9), (36,6), (38,1), (39,4), (40,6), (42,4), (44,3), (45,5), (48,2), (52,1), (55,3), (56,3), (60,3), (63,2), (66,1), (70,3), (72,2), (84,1), (105,1)]

private def orders949 : HallMix := [
    (122, [60,45,35,36,18,84,6,14,52,55,21,20,15,39,10,22]),
    (126, [48,36,45,24,15,12,18,6,35,44,40,20,14,33,52,10,22,21,39,38]),
    (129, [60,70,20,36,12,42,18,6,10,56,63,45,15,21,34,14,26,33,35,55,22]),
    (252, [40,70,72,56,84,18,63,12,45,21,6,14,10,44,15,33,35,22,34,39,26,55]),
    (372, [28,42,30,24,105,12,20,66,6,10,15,22,21,35,14,55,26,34,38,33,39])]

theorem hallBlock949 {M : Nat} (lo : 800 ≤ M) (hi : M ≤ 949) : BaseHallAt M :=
  hall_packed_sound (quickFloor_le lo) (coverAt949 hi demand949 (by decide +kernel))
    (w := orders949) (by decide +kernel)

end Erdos708.IntegralBound
