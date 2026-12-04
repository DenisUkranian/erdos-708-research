import DivisorIntervalTransfer
import Mathlib.Data.Nat.Cast.Order.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open Finset Erdos708.DivisorIntervalTransfer
namespace Erdos708.IntervalCounts

noncomputable def count (d s M : ℕ) : ℝ :=
  block (fun x => if d ∣ x then 1 else 0) s M

theorem count_is_card (d s M : ℕ) :
    count d s M = ((range M).filter (fun k => d ∣ s+k+1)).card := by
  simp [count,block]

/-- Exactly one of the two possible floor counts occurs at every shift. -/
theorem count_floor_cases (d s M : ℕ) :
    count d s M = (M/d : ℕ) ∨ count d s M = (M/d : ℕ)+1 := by
  have he := split (fun x => if d ∣ x then (1:ℝ) else 0) s M
  rw [initial_block,initial_block] at he
  change ((((s+M)/d:ℕ):ℝ)*1) = ((s/d:ℕ):ℝ)*1 + count d s M at he
  have lo : s/d+M/d ≤ (s+M)/d := Nat.div_add_div_le_add_div
  have hi : (s+M)/d ≤ s/d+M/d+1 := Nat.add_div_le_div_add_div_add_one s M d
  have hc : (s+M)/d = s/d+M/d ∨ (s+M)/d = s/d+M/d+1 := by omega
  rcases hc with h | h
  · left
    rw [h] at he
    push_cast at he
    linarith
  · right
    rw [h] at he
    push_cast at he
    linarith

theorem discrepancy {d : ℕ} (hd : 0 < d) (s M : ℕ) :
    (M:ℝ)/d-1 ≤ count d s M ∧ count d s M ≤ (M:ℝ)/d+1 := by
  have low : ((M/d:ℕ):ℝ) ≤ (M:ℝ)/d := Nat.cast_div_le
  have hD : (0:ℝ) < d := by exact_mod_cast hd
  have up : (M:ℝ)/d < (M/d:ℕ)+1 := by
    apply (div_lt_iff₀ hD).2
    have r := Nat.mod_lt M hd
    have he := Nat.div_add_mod M d
    have hu : M < ((M/d)+1)*d := by
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (M/d) d]
      omega
    exact_mod_cast hu
  rcases count_floor_cases d s M with h | h <;> constructor <;> linarith

noncomputable def exactPairCount (d p q s M : ℕ) : ℝ :=
  block (fun x => if d ∣ x ∧ ¬d*p ∣ x ∧ ¬d*q ∣ x then 1 else 0) s M

private theorem join_coprime {d p q x : ℕ} (hd : 0 < d)
    (hpq : p.Coprime q) (h1 : d*p ∣ x) (h2 : d*q ∣ x) : d*p*q ∣ x := by
  obtain ⟨a,ha⟩ : d ∣ x := (dvd_mul_right d p).trans h1
  have hp : p ∣ a := by
    rw [ha] at h1
    exact Nat.dvd_of_mul_dvd_mul_left hd h1
  have hq : q ∣ a := by
    rw [ha] at h2
    exact Nat.dvd_of_mul_dvd_mul_left hd h2
  rw [ha,Nat.mul_assoc]
  exact Nat.mul_dvd_mul_left _ (hpq.mul_dvd_of_dvd_of_dvd hp hq)

private theorem indicator_inclusion {d p q x : ℕ} (hd : 0 < d) (hc : p.Coprime q) :
    (if d ∣ x ∧ ¬d*p ∣ x ∧ ¬d*q ∣ x then (1:ℝ) else 0) =
      (if d ∣ x then 1 else 0) -(if d*p ∣ x then 1 else 0)
      -(if d*q ∣ x then 1 else 0)+(if d*p*q ∣ x then 1 else 0) := by
  classical
  have h1 : d*p*q ∣ x → d*p ∣ x := fun h => (dvd_mul_right (d*p) q).trans h
  have h2 : d*p*q ∣ x → d*q ∣ x := fun h =>
    (dvd_mul_right (d*q) p).trans (by simpa [Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using h)
  by_cases a : d*p ∣ x <;> by_cases b : d*q ∣ x
  · have he := join_coprime hd hc a b
    have h := (dvd_mul_right d p).trans a
    simp [a,b,he,h]
  · have he : ¬d*p*q ∣ x := fun h => b (h2 h)
    have h := (dvd_mul_right d p).trans a
    simp [a,b,he,h]
  · have he : ¬d*p*q ∣ x := fun h => a (h1 h)
    have h := (dvd_mul_right d q).trans b
    simp [a,b,he,h]
  · have he : ¬d*p*q ∣ x := fun h => a (h1 h)
    simp [a,b,he]

theorem exactPair_inclusion {d p q : ℕ} (hd : 0 < d) (hc : p.Coprime q) (s M : ℕ) :
    exactPairCount d p q s M =
      count d s M-count (d*p) s M-count (d*q) s M+count (d*p*q) s M := by
  unfold exactPairCount count block
  simp_rw [indicator_inclusion hd hc, sum_add_distrib, sum_sub_distrib]

/-- The lower bound used to form the candidate list for two distinct prime bases. -/
theorem exactPair_lower {d p q : ℕ} (hd : 0 < d) (hp : 2 ≤ p) (hq : 2 ≤ q)
    (hc : p.Coprime q) (s M : ℕ) :
    (M:ℝ)/(4*d)-4 ≤ exactPairCount d p q s M := by
  have dp : 0 < d*p := by positivity
  have dq : 0 < d*q := by positivity
  have dpq : 0 < d*p*q := by positivity
  have a := (discrepancy hd s M).1
  have b := (discrepancy dp s M).2
  have c := (discrepancy dq s M).2
  have e := (discrepancy dpq s M).1
  rw [exactPair_inclusion hd hc]
  push_cast at b c e
  have dp' : (0:ℝ) < d := by exact_mod_cast hd
  have p' : (2:ℝ) ≤ p := by exact_mod_cast hp
  have q' : (2:ℝ) ≤ q := by exact_mod_cast hq
  have tp : (1/2:ℝ) ≤ 1-1/p := by
    have h := (div_le_iff₀ (show (0:ℝ)<p by linarith)).2 (show (1:ℝ)≤(1/2:ℝ)*p by linarith)
    linarith
  have tq : (1/2:ℝ) ≤ 1-1/q := by
    have h := (div_le_iff₀ (show (0:ℝ)<q by linarith)).2 (show (1:ℝ)≤(1/2:ℝ)*q by linarith)
    linarith
  have factors : (1/4:ℝ) ≤ (1-1/p)*(1-1/q) := by
    have h := mul_le_mul tp tq (by norm_num : (0:ℝ) ≤ 1/2) (show (0:ℝ)≤1-1/p by linarith)
    calc
      (1/4:ℝ) = (1/2:ℝ)*(1/2:ℝ) := by norm_num
      _ ≤ _ := h
  have hm := mul_le_mul_of_nonneg_left factors (show (0:ℝ)≤M/d by positivity)
  have ef : (M:ℝ)/d*(1-1/p)*(1-1/q) =
      (M:ℝ)/d - M/((d:ℝ)*p) - M/((d:ℝ)*q) + M/((d:ℝ)*p*q) := by
    field_simp
    ring
  rw [←mul_assoc,ef] at hm
  have el : (M:ℝ)/d*(1/4) = M/(4*d) := by ring
  rw [el] at hm
  linarith

#print axioms count_is_card
#print axioms count_floor_cases
#print axioms discrepancy
#print axioms exactPair_inclusion
#print axioms exactPair_lower
end Erdos708.IntervalCounts
