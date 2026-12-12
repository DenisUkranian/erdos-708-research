import ScalarLargeMask
import ScalarPop
import ScalarOmegaQuot

/-! Executable block verification using a single sieve shared among
all the prime counts, including those in the quotient decomposition of Ω. -/
namespace Erdos708.IntegralBound.CapShift
open Finset

noncomputable def bitPi (M n : Nat) : Nat :=
  pop (n.log2+1) (primeMask M % 2^(n+1))

theorem bitPi_eq (M n : Nat) (hn : n ≤ M) : bitPi M n = (scalarPrimes n).card := by
  rw [bitPi,pop_eq]
  apply congrArg Finset.card
  ext i
  have hlo : n < 2^(n.log2+1) := Nat.lt_log2_self
  rw [mem_filter,mem_range,Nat.testBit_mod_two_pow,Bool.and_eq_true,decide_eq_true_eq,
    primeMask_bit, scalarPrimes_mem]
  constructor
  · rintro ⟨_,_,hp,_⟩
    exact ⟨hp,by omega⟩
  · rintro ⟨hp,hi⟩
    exact ⟨by omega,by omega,hp,by omega⟩

noncomputable def okLine (pi : Nat → Nat) (L U k : Nat) : Bool :=
  let b := pi (L/3)+2
  Nat.blt (pi U) b || (Nat.ble 1 k &&
    Nat.ble (omegaByPi pi U + ((k+2)*b + (2^(k+1)-1)*(pi U-b)) +
      (2^k-1)*(pi (U/2)-b)) ((k+2)*L))

theorem okLine_sound (M L U k : Nat) (lm : L ≤ M) (um : U ≤ M)
    (h : okLine (bitPi M) L U k = true) : scalarBlock L U k := by
  simp only [okLine,Bool.or_eq_true,Bool.and_eq_true,Nat.ble_eq,Nat.blt_eq] at h
  rw [omegaByPi_eq _ U (fun x hx => bitPi_eq M x (hx.trans um)), bitPi_eq M U um,
    bitPi_eq M _ ((Nat.div_le_self L 3).trans lm),
    bitPi_eq M _ ((Nat.div_le_self U 2).trans um)] at h
  exact h

/-- Each pair stores the last length and a supporting-line index.
The first length is obtained from the preceding endpoint. -/
noncomputable def checkBlocks (pi : Nat → Nat) (M : Nat) : Nat → List (Nat × Nat) → Bool
  | L, [] => Nat.blt M L
  | L, (U,k)::bs =>
    Nat.ble L U && Nat.ble U M && okLine pi L U k && checkBlocks pi M (U+1) bs

theorem checkBlocks_sound (M L N : Nat) (bs : List (Nat × Nat)) (lo : L ≤ N) (hi : N ≤ M)
    (check : checkBlocks (bitPi M) M L bs = true)
    (avail : (scalarPrimes (N/3)).card + 2 ≤ (scalarPrimes N).card) :
    ∃ k : Nat, 1 ≤ k ∧ scalarLine N ((scalarPrimes (N/3)).card+2) k := by
  induction bs generalizing L with
  | nil =>
    simp only [checkBlocks,Nat.blt_eq] at check
    omega
  | cons row bs ih =>
    obtain ⟨U,k⟩ := row
    simp only [checkBlocks,Bool.and_eq_true,Nat.ble_eq] at check
    obtain ⟨⟨⟨lu,um⟩,ok⟩,rest⟩ := check
    by_cases inBlock : N ≤ U
    · exact ⟨k,scalarBlock_sound (okLine_sound M L U k (lu.trans um) um ok) lo inBlock avail⟩
    · exact ih (U+1) (by omega) rest

end Erdos708.IntegralBound.CapShift
