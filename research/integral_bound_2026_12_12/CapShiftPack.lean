import CapShiftGain

/-! Simultaneous verification of interval sums over all shifts of one period.
Each digit has 18 bits. The high bit records comparison with a given bound. -/
namespace Erdos708.IntegralBound.CapShift.Pack

def radix : Nat := 262144
def pad : Nat := 131072

def digit (x i : Nat) := x / radix^i % radix

def pack (w : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => w n * radix^n + pack w n

def mask : Nat := pack (fun _ => 1) 2520

theorem digit_add (x y i : Nat) (fit : ∀ j ≤ i, digit x j + digit y j < radix) :
    digit (x+y) i = digit x i + digit y i := by
  unfold digit at fit
  have div (j : Nat) (h : j ≤ i) : (x+y)/radix^j = x/radix^j + y/radix^j := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul,
        ← Nat.div_div_eq_div_mul, ih (by omega), Nat.add_div (by decide : 0 < radix),
        if_neg (not_le.mpr (fit j (by omega))),add_zero]
  unfold digit
  rw [div i le_rfl, Nat.add_mod, Nat.mod_eq_of_lt (fit i le_rfl)]

theorem digit_one (x i : Nat) (lt : x < radix) : digit (x*radix^i) i = x := by
  have pos : 0 < radix := by decide
  rw [digit,Nat.mul_div_cancel _ (pow_pos pos _),Nat.mod_eq_of_lt lt]

theorem digit_high (x i j : Nat) (lt : j < i) : digit (x*radix^i) j = 0 := by
  apply Nat.mod_eq_zero_of_dvd
  have h : radix^(j+1) ∣ x*radix^i :=
    dvd_mul_of_dvd_right (pow_dvd_pow _ lt) _
  obtain ⟨z,hz⟩ := h
  have pos : 0 < radix := by decide
  rw [hz,pow_succ,mul_assoc,Nat.mul_div_cancel_left _ (pow_pos pos _)]
  exact dvd_mul_right _ _

theorem pack_lt (w : Nat → Nat) (hw : ∀ i, w i < radix) (n : Nat) :
    pack w n < radix^n := by
  induction n with
  | zero => simp [pack]
  | succ n ih =>
    rw [pack,pow_succ,mul_comm (radix^n) radix]
    exact (Nat.add_lt_add_left ih _).trans_le (by
      rw [← Nat.succ_mul]
      exact Nat.mul_le_mul_right _ (hw n))

theorem digit_pack (w : Nat → Nat) (hw : ∀ i, w i < radix) (n i : Nat) (lt : i < n) :
    digit (pack w n) i = w i := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    have d : digit (pack w n) n = 0 := by
      rw [digit,Nat.div_eq_of_lt (pack_lt w hw n),Nat.zero_mod]
    rw [pack,digit_add]
    · by_cases e : i = n
      · rw [e,d,digit_one _ _ (hw n),add_zero]
      · rw [digit_high _ _ _ (by omega),zero_add,ih i (by omega)]
    intro j hj
    by_cases e : j = n
    · rw [e,d,digit_one _ _ (hw n),add_zero]
      exact hw n
    · rw [digit_high _ _ _ (by omega),zero_add,ih j (by omega)]
      exact hw j

theorem digit_mask (x i : Nat) (hx : x < radix) (hi : i < 2520) :
    digit (x*mask) i = x := by
  have hm (n : Nat) : x * pack (fun _ => 1) n = pack (fun _ => x) n := by
    induction n with
    | zero => simp [pack]
    | succ n ih => rw [pack,pack,mul_add,one_mul,ih]
  rw [mask,hm,digit_pack _ (fun _ => hx) _ _ hi]

theorem bit (x i : Nat) :
    x.testBit (17+18*i) = true ↔ pad ≤ digit x i := by
  have h := Nat.testBit_mod_two_pow (x / 2 ^ (18*i)) 18 17
  simp only [show (17:Nat) < 18 by decide,decide_true,Bool.true_and] at h
  rw [Nat.testBit_add,← h]
  · rw [Nat.testBit_eq_decide_div_mod_eq,decide_eq_true_eq]
    rw [pow_mul]
    change digit x i / pad % 2 = 1 ↔ pad ≤ digit x i
    have h := Nat.mod_lt (x/radix^i) (by decide : 0 < radix)
    unfold pad digit radix at *
    omega


theorem bit_indicator (i : Nat) (hi : i < 2520) :
    (pad*mask).testBit (17+18*i) = true := by
  rw [bit,digit_mask _ _ (by decide) hi]

def check (x lo hi : Nat) : Bool :=
  decide (lo ≤ pad ∧ hi < pad) &&
  ((x + (pad-lo)*mask) &&& (pad*mask) == pad*mask) &&
  ((x + (pad-hi-1)*mask) &&& (pad*mask) == 0)

theorem check_sound (x lo hi : Nat) (fit : ∀ i < 2520, digit x i < pad)
    (h : check x lo hi = true) (i : Nat) (ilt : i < 2520) :
    lo ≤ digit x i ∧ digit x i ≤ hi := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  obtain ⟨⟨⟨hl,hu⟩,h₁⟩,h₂⟩ := h
  have e (a : Nat) (ha : a ≤ pad) : digit (x+a*mask) i = digit x i + a := by
    have lt : a < radix := ha.trans_lt (by decide)
    rw [digit_add,digit_mask _ _ lt ilt]
    intro j hj
    rw [digit_mask _ _ lt (hj.trans_lt ilt)]
    have m := fit j (hj.trans_lt ilt)
    unfold pad radix at *
    omega
  have b₁ := congrArg (fun z : Nat => z.testBit (17+18*i)) h₁
  have b₂ := congrArg (fun z : Nat => z.testBit (17+18*i)) h₂
  simp only [Nat.testBit_and,bit_indicator i ilt,Bool.and_true, Nat.zero_testBit] at b₁ b₂
  rw [bit,e _ (Nat.sub_le _ _)] at b₁
  rw [← Bool.not_eq_true,bit,e _ (by omega)] at b₂
  omega

def row (z : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => row z n + z / radix^n

def counts (w : Nat → Nat) (i : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => counts w i n + w (i+n)

theorem counts_le (w : Nat → Nat) (hw : ∀ i, w i ≤ 128) (i n : Nat) :
    counts w i n ≤ 128*n := by
  induction n with
  | zero => simp [counts]
  | succ n ih =>
    rw [counts,Nat.mul_succ]
    exact Nat.add_le_add ih (hw _)

theorem row_digit (w : Nat → Nat) (hw : ∀ i, w i ≤ 128) (n : Nat) (hn : n ≤ 301)
    (i : Nat) (hi : i < 2520) : digit (row (pack w 2820) n) i = counts w i n := by
  induction n generalizing i with
  | zero => simp [digit,row,counts]
  | succ n ih =>
    have e (j : Nat) (hj : j < 2520) :
        digit (pack w 2820 / radix^n) j = w (j+n) := by
      unfold digit
      rw [Nat.div_div_eq_div_mul,← pow_add,Nat.add_comm n j]
      exact digit_pack w (fun k => (hw k).trans_lt (by decide)) _ _ (by omega)
    rw [row,counts,digit_add,e i hi,ih (by omega) _ hi]
    intro j hj
    rw [e j (by omega),ih (by omega) j (by omega)]
    have a := counts_le w hw j n
    have b := hw (j+n)
    unfold radix
    omega

end Erdos708.IntegralBound.CapShift.Pack
