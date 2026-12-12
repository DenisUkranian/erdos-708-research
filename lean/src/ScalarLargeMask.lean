import ScalarLargeBlocks

/-! A kernel-computable sieve. The geometric-series quotient has a
one bit at multiples of d. Starting it at d² marks precisely the
integers requiring a composite witness at divisor d. -/
namespace Erdos708.IntegralBound.CapShift
open Finset

def strideMask (d n : Nat) := (2^(d*n)-1)/(2^d-1)

private theorem stride_step (d n : Nat) (hd : 0 < d) :
    strideMask d (n+1) = 2^d * strideMask d n + 1 := by
  have base := Nat.one_lt_two_pow hd.ne'
  have eq (m : Nat) : strideMask d m * (2^d-1) + 1 = 2^(d*m) := by
    induction m with
    | zero => simp [strideMask]
    | succ m ih =>
      rw [Nat.mul_succ,pow_add]
      have he : 2^(d*m) * 2^d - 1 =
          (2^d * strideMask d m + 1) * (2^d - 1) := by
        apply Nat.sub_eq_of_eq_add
        conv_lhs => rw [← ih]
        rw [Nat.add_mul,one_mul,Nat.add_mul,one_mul]
        rw [Nat.mul_assoc,Nat.add_assoc _ (2^d - 1) 1, Nat.sub_add_cancel base.le]
        ring
      unfold strideMask at *
      rw [Nat.mul_succ,pow_add, Nat.div_eq_of_eq_mul_left (by omega) he, ← he,
        Nat.sub_add_cancel (by positivity : 0 < 2^(d*m)*2^d)]
  apply Nat.eq_of_mul_eq_mul_right (by omega : 0 < 2^d-1)
  apply Nat.add_right_cancel (m := 1)
  rw [eq,Nat.mul_succ,pow_add, ← eq n]
  rw [Nat.add_mul,one_mul,Nat.add_mul,one_mul,Nat.mul_assoc,
    Nat.add_assoc _ (2^d - 1) 1,Nat.sub_add_cancel base.le]
  ring

theorem stride_bit (d n i : Nat) (hd : 0 < d) :
    (strideMask d n).testBit i = true ↔ d ∣ i ∧ i < d*n := by
  induction n generalizing i with
  | zero => simp [strideMask]
  | succ n ih =>
    rw [stride_step d n hd,Nat.testBit_two_pow_mul_add _ (Nat.one_lt_two_pow hd.ne'),
      Nat.mul_succ]
    by_cases hi : i < d
    · rw [if_pos hi]
      by_cases z : i = 0
      · subst i
        simp [hd]
      have non : ¬d ∣ i := fun dvd => hi.not_ge (Nat.le_of_dvd (by omega) dvd)
      have bit := Nat.testBit_lt_two_pow (Nat.one_lt_two_pow z)
      simp [bit,non]
    · rw [if_neg hi,ih]
      have eq : d ∣ i ↔ d ∣ i-d := by
        have h := Nat.dvd_add_right (c := i-d) (Nat.dvd_refl d)
        rwa [Nat.add_sub_of_le (by omega : d ≤ i)] at h
      rw [eq]
      omega

def crossMask (N d : Nat) := strideMask d (N / d + 1) <<< (d*d)

theorem cross_bit (N d i : Nat) (hd : 0 < d) (hi : i ≤ N) :
    (crossMask N d).testBit i = true ↔ d*d ≤ i ∧ d ∣ i := by
  have fit : N < d*(N/d+1) := by
    rw [Nat.mul_succ]
    have := Nat.mod_add_div N d
    have := Nat.mod_lt N hd
    omega
  rw [crossMask,Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq,
    stride_bit d _ _ hd]
  by_cases small : d*d ≤ i
  · have h := Nat.dvd_add_right (c := i-d*d) (Nat.dvd_mul_right d d)
    rw [Nat.add_sub_of_le small] at h
    rw [h]
    omega
  · exact ⟨fun h => (small h.1).elim,fun h => (small h.1).elim⟩

def sieveMask (N : Nat) : Nat → Nat
  | 0 => 3
  | k+1 => sieveMask N k ||| crossMask N (k+2)

private theorem sieve_bit (N k i : Nat) (hi : i ≤ N) :
    (sieveMask N k).testBit i = true ↔
    i < 2 ∨ ∃ d : Nat, 2 ≤ d ∧ d ≤ k+1 ∧ d*d ≤ i ∧ d ∣ i := by
  induction k with
  | zero =>
    rw [sieveMask,show 3 = (2^2-1 : Nat) by decide,Nat.testBit_two_pow_sub_one,
      decide_eq_true_eq]
    exact ⟨Or.inl,fun h => h.resolve_right (by rintro ⟨d,h,h',_⟩; omega)⟩
  | succ k ih =>
    rw [sieveMask,Nat.testBit_or,Bool.or_eq_true,ih,cross_bit _ _ _ (by omega) hi]
    constructor
    · rintro ((sm|⟨d,lo,up,h⟩)|h)
      · exact Or.inl sm
      · exact Or.inr ⟨d,lo,by omega,h⟩
      · exact Or.inr ⟨k+2,by omega,by omega,h⟩
    · rintro (sm|⟨d,lo,up,h⟩)
      · exact Or.inl (Or.inl sm)
      by_cases eq : d = k+2
      · subst d
        exact Or.inr h
      exact Or.inl (Or.inr ⟨d,lo,by omega,h⟩)

def primeMask (N : Nat) :=
  (2^(N+1)-1) ^^^ (sieveMask N N.sqrt % 2^(N+1))

theorem primeMask_bit (N i : Nat) :
    (primeMask N).testBit i = true ↔ i.Prime ∧ i ≤ N := by
  rw [primeMask,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,Nat.testBit_mod_two_pow]
  by_cases h : i ≤ N
  · have hi : i < N+1 := by omega
    simp only [hi,decide_true,Bool.true_and,Bool.true_xor, Bool.not_eq_true',
      h,and_true]
    rw [← Bool.not_eq_true, sieve_bit N _ i h,Nat.prime_def_le_sqrt]
    constructor
    · intro ok
      refine ⟨by omega, ?_⟩
      intro d lo up dvd
      have le := Nat.sqrt_le_sqrt h
      exact ok (Or.inr ⟨d,lo,by omega,Nat.le_sqrt.mp up,dvd⟩)
    · rintro ⟨lo,ok⟩ (low|⟨d,lo',_,fit,dvd⟩)
      · omega
      · exact ok d lo' (Nat.le_sqrt.mpr fit) dvd
  · simp [show ¬i < N+1 by omega,h]
