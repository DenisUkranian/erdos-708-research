import IntervalLevelCover
import Mathlib.Data.Nat.Cast.Order.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open Finset
namespace Erdos708.IntervalCounts

private noncomputable def block (f : ℕ → ℝ) (s M : ℕ) : ℝ :=
  ∑ a ∈ Ioc s (s+M), f a

noncomputable def count (d s M : ℕ) : ℝ :=
  block (fun x => if d ∣ x then 1 else 0) s M

private theorem count_Ioc (d s M : ℕ) :
    count d s M = ((Ioc s (s+M)).filter (fun a => d ∣ a)).card := by
  simp [count, block]

theorem count_is_card (d s M : ℕ) :
    count d s M = ((range M).filter (fun k => d ∣ s+k+1)).card := by
  rw [count_Ioc]
  have himage : ((range M).filter (fun k => d ∣ s+k+1)).image (fun k => s+k+1) =
      (Ioc s (s+M)).filter (fun a => d ∣ a) := by
    ext a
    constructor
    · intro ha
      obtain ⟨k,hk,rfl⟩ := mem_image.mp ha
      obtain ⟨hr,hd⟩ := mem_filter.mp hk
      have hlt := mem_range.mp hr
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega, by omega⟩, hd⟩
    · intro ha
      obtain ⟨hi,hd⟩ := mem_filter.mp ha
      obtain ⟨hl,hu⟩ := mem_Ioc.mp hi
      have he : s+(a-s-1)+1=a := by omega
      exact mem_image.mpr ⟨a-s-1,mem_filter.mpr ⟨mem_range.mpr (by omega),he.symm ▸ hd⟩,he⟩
  rw [← himage, card_image_of_injective _ (fun _ _ h => by omega)]

/-- Exactly one of the two possible floor counts occurs at every shift. -/
theorem count_floor_cases (d s M : ℕ) :
    count d s M = (M/d : ℕ) ∨ count d s M = (M/d : ℕ)+1 := by
  rcases Nat.eq_zero_or_pos d with rfl | hp
  · left
    have hm : ((Ioc s (s+M)).filter (fun a => 0 ∣ a)) = ∅ := by
      ext a
      simp only [mem_filter, mem_Ioc, zero_dvd_iff, notMem_empty, iff_false]
      omega
    rw [count_Ioc, hm]
    simp
  rw [count_Ioc, Erdos708.IntervalLevelCover.countMultiples s M d hp]
  let a := s/d
  let b := M/d
  let c := (s+M)/d
  have lo : a+b ≤ c := Nat.div_add_div_le_add_div
  have hi : c ≤ a+b+1 := Nat.add_div_le_div_add_div_add_one s M d
  change (((c-a:ℕ):ℝ) = b) ∨ (((c-a:ℕ):ℝ) = (b:ℝ)+1)
  have aux (a b c : ℕ) (lo : a+b ≤ c) (hi : c ≤ a+b+1) :
      c-a = b ∨ c-a = b+1 := by omega
  have hc := aux a b c lo hi
  rcases hc with h | h
  · exact Or.inl (by rw [h])
  · exact Or.inr (by exact_mod_cast h)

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

/-- The full density coefficient for two coprime bases. -/
theorem exactPair_density_lower {d p q : ℕ} (hd : 0 < d) (hp : 2 ≤ p) (hq : 2 ≤ q)
    (hc : p.Coprime q) (s M : ℕ) :
    ((M:ℝ)/d)*(1-1/(p:ℝ))*(1-1/(q:ℝ))-4 ≤ exactPairCount d p q s M := by
  have dp : 0 < d*p := by positivity
  have dq : 0 < d*q := by positivity
  have dpq : 0 < d*p*q := by positivity
  have a := (discrepancy hd s M).1
  have b := (discrepancy dp s M).2
  have c := (discrepancy dq s M).2
  have e := (discrepancy dpq s M).1
  rw [exactPair_inclusion hd hc]
  push_cast at b c e
  have ef : (M:ℝ)/d*(1-1/p)*(1-1/q) =
      (M:ℝ)/d - M/((d:ℝ)*p) - M/((d:ℝ)*q) + M/((d:ℝ)*p*q) := by
    field_simp
    ring
  rw [ef]
  linarith

private theorem pair_coefficient {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q)
    (hc : p.Coprime q) : (1/3:ℝ) ≤ (1-1/(p:ℝ))*(1-1/(q:ℝ)) := by
  have hasThree : 3 ≤ p ∨ 3 ≤ q := by
    by_contra! h
    have ep : p=2 := by omega
    have eq : q=2 := by omega
    rw [ep,eq] at hc
    norm_num [Nat.Coprime] at hc
  have bound (r : ℕ) (u : ℝ) (hr : 0 < r) (hd : (1:ℝ) ≤ (1-u)*(r:ℝ)) :
      u ≤ 1-1/(r:ℝ) := by
    have h := (div_le_iff₀ (show (0:ℝ) < r by exact_mod_cast hr)).2 hd
    linarith
  have bp := bound p (1/2) (by omega) (by
    have h : (2:ℝ) ≤ p := by exact_mod_cast hp
    linarith)
  have bq := bound q (1/2) (by omega) (by
    have h : (2:ℝ) ≤ q := by exact_mod_cast hq
    linarith)
  rcases hasThree with h | h
  · have bp3 := bound p (2/3) (by omega) (by
      have h' : (3:ℝ) ≤ p := by exact_mod_cast h
      linarith)
    calc
      (1/3:ℝ) = (2/3)*(1/2) := by norm_num
      _ ≤ _ := mul_le_mul bp3 bq (by norm_num) (by linarith)
  · have bq3 := bound q (2/3) (by omega) (by
      have h' : (3:ℝ) ≤ q := by exact_mod_cast h
      linarith)
    calc
      (1/3:ℝ) = (1/2)*(2/3) := by norm_num
      _ ≤ _ := mul_le_mul bp bq3 (by norm_num) (by linarith)

/-- Coprimality and the two lower size bounds improve the coefficient from one quarter to one third. -/
theorem exactPair_lower_coprime {d p q : ℕ} (hd : 0 < d) (hp : 2 ≤ p) (hq : 2 ≤ q)
    (hc : p.Coprime q) (s M : ℕ) :
    (M:ℝ)/(3*d)-4 ≤ exactPairCount d p q s M := by
  have hf := mul_le_mul_of_nonneg_left (pair_coefficient hp hq hc) (show (0:ℝ) ≤ M/d by positivity)
  have h₀ : (M:ℝ)/d*(1/3) = M/(3*d) := by ring
  rw [h₀, ← mul_assoc] at hf
  have h := exactPair_density_lower hd hp hq hc s M
  linarith

/-- A weaker form of the bound, with a convenient universal quarter coefficient. -/
theorem exactPair_lower {d p q : ℕ} (hd : 0 < d) (hp : 2 ≤ p) (hq : 2 ≤ q)
    (hc : p.Coprime q) (s M : ℕ) :
    (M:ℝ)/(4*d)-4 ≤ exactPairCount d p q s M := by
  have hs := exactPair_lower_coprime hd hp hq hc s M
  have hm := mul_le_mul_of_nonneg_left (by norm_num : (1/4:ℝ) ≤ 1/3)
    (show (0:ℝ) ≤ M/d by positivity)
  have h4 : (M:ℝ)/d*(1/4) = M/(4*d) := by ring
  have h3 : (M:ℝ)/d*(1/3) = M/(3*d) := by ring
  rw [h4,h3] at hm
  linarith

#print axioms count_is_card
#print axioms count_floor_cases
#print axioms discrepancy
#print axioms exactPair_inclusion
#print axioms exactPair_density_lower
#print axioms exactPair_lower_coprime
#print axioms exactPair_lower
end Erdos708.IntervalCounts
