import CapShiftPack
import CapShiftTrunc

/-! Extremal sums of windows of lengths 0 through 301 for the truncated
2,3,5,7 weight, scaled by 128. The two tables are packed in base 65536.
Their bounds are checked against all shifts in the kernel. -/
namespace Erdos708.IntegralBound.CapShift
open Finset Pack

def winLo (n : Nat) : Nat :=
  0x439c437c430c42d442aa42784238421841ae41984144411c40c840c0405640363fe63fc03f6e3f5c3f0a3ef63e863e623e223e023da83d783d213d113cd43cb43c5a3c1a3bd83baa3b703b5c3aec3abc3a8a3a6a39fc39dc39903962392038fc38ac38a83852381c37c83794374a373436dd36a8367c364435f635e63598356a350034dc34ae347c342033f433aa338a3330332432ca32a83252324031e831c83162314830fd30c63090307e301c2fdc2fa92f7e2f542f342ec42e9c2e442e102dde2dbe2d5e2d342cda2cc22c6e2c5e2c042be42b962b5c2b1c2afc2aa62a822a3a29fe29c6299a2950291e28e628aa2885286a27ea27c62772274a271a26ea26812662263225fe25be25b22538251824b9249a2450243623ee23c0236c233622f022e0227c225c21fc21ea21b0218a2126210820a12076204c20321fbe1f9e1f6a1f4a1ee61ed61e651e501e0a1dca1d8e1d6e1d041cda1c961c6c1c4c1c2c1bcc1b921b4c1b161aea1ace1a661a2619e519bc196c194c18fe18e4187e185e1822180617a21782173c171416c2169c164e161815ec15ac156c155414fa14c8147a145a141a13fa138a136a1330130112c112b1123e121411c811a8114e113810d810b4107010300fe10fd90fa60f6c0f160ee40ea40e840e190df40dbc0d7c0d5c0d3c0cd00ca10c500c300bf10bd00b610b400b080ad90a7e0a6c0a0109e109990982093c091c08c208980839080c07e407c9076c072c06da06c106820664060a05f0058105540522050804a8047c0421040103cc03b00354033002e802a80268025001f001c801880150011000f000a000700040001800010000 / 65536^n % 65536

def winHi (n : Nat) : Nat :=
  0x449e442e441043de43a14368434842d442b842914260420e41dc41884180413240f240b04098402e400e3fba3f9a3f543f343ed63eb63e7c3e563df03dd23d7a3d423d1a3cfa3c983c783c1c3bfc3bd43b943b423b1a3ace3ab03a583a3839de39be3942393a38f838d038903880381537e837b8378637303708369836783658361835e835a93551353a350434d0347c345c340233e233a43366331c330032a832943240322031d83198312c311430ed30c0306430302fd22fa62f802f582f242ee42e8e2e7c2e2c2e082dac2d8c2d302d1a2cc22ca22c602c402bde2bba2b7a2b5a2b0a2ae02a7c2a4a2a1a2a0229962964290228fa28c228882852281227c627a8276a273c26ea26ae265a264e25fe25de25982574250e24fe249e247a2436241623ad238e2354232622e822a82258223221f821d8218e214e20f620d020a2207c200c1fec1fa61f961f3a1f1c1ecc1eac1e441e3a1ddc1dbc1d641d481cde1cc21c821c641c241be81b681b5a1b381af81aba1a9c1a2e1a0c19ce199c196a192a18d018c818841844180017e01782175a171216f2169e16841628161815c015a01546152814b014a01458143a13ea13c813581338130012d812921272121a11f4119a1178113411141094108c104610240fd60fbc0f620f2a0f080ee00e800e540de40dc80da40d640d160cf40ca80c840c500c180bd60b960b340b2c0af80abc0a600a5009d809b409740954092408f4088408700838080c07b807a40724070406c806a80670063005dc05b40570054404f004d4047c0468040c03fc03a403840322031002b402940244022801c801900150012000c000800000 / 65536^n % 65536

def winCheck (n : Nat) : Bool :=
  check (row (pack (fun i => trunc (i+1)) 2820) n) (winLo n) (winHi n)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 4000000 in
theorem all_windows : (List.range 302).all winCheck = true := by decide +kernel

theorem trunc_period (s i : Nat) : trunc (s%2520+i) = trunc (s+i) := by
  have b (d : Nat) (h : d ∣ 2520) : divBit d (s%2520+i) = divBit d (s+i) := by
    unfold divBit
    rw [Nat.add_mod, Nat.mod_mod_of_dvd s h,← Nat.add_mod]
  unfold trunc
  rw [b 2 (by decide),b 4 (by decide),b 8 (by decide),b 3 (by decide),
    b 9 (by decide),b 5 (by decide),b 7 (by decide)]

theorem trunc_mul {q : Nat} (h : Nat.Coprime 2520 q) (i : Nat) :
    trunc (q*i) = trunc i := by
  have b (d : Nat) (hd : d ∣ 2520) : divBit d (q*i) = divBit d i := by
    unfold divBit
    simp only [← Nat.dvd_iff_mod_eq_zero,
      (Nat.Coprime.of_dvd_left hd h).dvd_mul_left]
  unfold trunc
  rw [b 2 (by decide),b 4 (by decide),b 8 (by decide),b 3 (by decide),
    b 9 (by decide),b 5 (by decide),b 7 (by decide)]

def shortWeight (x : Nat) := (trunc x : ℚ) / 128

theorem windows (s n : Nat) (hn : n ≤ 301) :
    (winLo n : ℚ) / 128 ≤ (∑ i ∈ Ioc s (s+n), shortWeight i) ∧
    (∑ i ∈ Ioc s (s+n), shortWeight i) ≤ (winHi n : ℚ) / 128 := by
  let w := fun i => trunc (i+1)
  have hw (i : Nat) : w i ≤ 128 := Nat.div_le_self _ _
  have fit (i : Nat) (hi : i < 2520) : digit (row (pack w 2820) n) i < pad := by
    rw [row_digit _ hw n hn i hi]
    apply (counts_le w hw i n).trans_lt
    unfold pad
    omega
  have h := List.all_eq_true.mp all_windows n (List.mem_range.mpr (by omega))
  have m := Nat.mod_lt s (by decide : 0 < 2520)
  have res := check_sound _ _ _ fit h (s%2520) m
  rw [row_digit _ hw n hn _ m] at res
  have eq (k : Nat) : (∑ i ∈ Ioc s (s+k), shortWeight i) =
      (counts w (s%2520) k : ℚ) / 128 := by
    induction k with
    | zero => simp [counts]
    | succ k ih =>
      rw [← Nat.add_assoc, sum_Ioc_succ_top (by omega),ih,counts,Nat.cast_add,add_div]
      unfold w shortWeight
      rw [Nat.add_assoc,Nat.add_assoc,trunc_period]
  rw [eq]
  exact ⟨div_le_div_of_nonneg_right (Nat.cast_le.mpr res.1) (by norm_num),
    div_le_div_of_nonneg_right (Nat.cast_le.mpr res.2) (by norm_num)⟩

end Erdos708.IntegralBound.CapShift
