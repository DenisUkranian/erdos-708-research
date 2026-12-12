import RootHarmonic

namespace Erdos708.IntegralBound.Root
open Finset
noncomputable section
open scoped Classical

def avoids (z x : ℕ) := ∀ p ∈ Nat.primesLE z, ¬ p ∣ x

def sift (z s N : ℕ) := (Ioc s (s+N)).filter (avoids z)

def volume (z : ℕ) := ∏ p ∈ Nat.primesLE z, (1 - 1/(p:ℝ))

def lengthQ (s N p : ℕ) := (s+N)/p - s/p

theorem lengthQ_bounds (s N p : ℕ) (hp : 0 < p) :
    N / p ≤ lengthQ s N p ∧ lengthQ s N p ≤ N/p + 1 := by
  have l : s/p + N/p ≤ (s+N)/p := Nat.div_add_div_le_add_div
  have h : (s+N)/p < s/p+N/p+2 := by
    rw [Nat.div_lt_iff_lt_mul hp,add_mul,add_mul,two_mul]
    have a := Nat.mod_add_div s p
    have b := Nat.mod_add_div N p
    rw [mul_comm (s/_),mul_comm (N/_)]
    have := Nat.mod_lt s hp
    have := Nat.mod_lt N hp
    omega
  unfold lengthQ
  have : 0 ≤ N/p := Nat.zero_le _
  omega

theorem lengthQ_real (s N p : ℕ) (hp : 0 < p) :
    |(lengthQ s N p:ℝ) - N/(p:ℝ)| ≤ 1 := by
  have pp : 0 < (p:ℝ) := by exact_mod_cast hp
  obtain ⟨a,b⟩ := lengthQ_bounds s N p hp
  have l : (N:ℝ)/p ≤ (lengthQ s N p:ℝ)+1 := by
    rw [div_le_iff₀ pp]
    exact_mod_cast ((Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_of_le a)).le
  have h : ((N/p:ℕ):ℝ) ≤ (N:ℝ)/p := (le_div_iff₀ pp).mpr (by exact_mod_cast Nat.div_mul_le_self N p)
  have v := Nat.cast_le (α := ℝ) |>.mpr b
  push_cast at v
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem sift_mul (s N p z : ℕ) (prime : p.Prime) (large : z < p) :
    (sift z s N).filter (fun x => p ∣ x) =
      (sift z (s/p) (lengthQ s N p)).image (fun y => y*p) := by
  have endpt : s/p + lengthQ s N p = (s+N)/p :=
    Nat.add_sub_of_le (Nat.div_le_div_right (by omega : s ≤ s+N))
  have eq (y) : avoids z (y*p) ↔ avoids z y := by
    constructor
    · exact fun a q m d => a q m (d.trans (dvd_mul_right _ _))
    · intro a q m d
      obtain ⟨l,h⟩ := Nat.mem_primesLE.mp m
      exact a q m ((h.dvd_mul.mp d).resolve_right (fun v => (by omega : q ≠ p)
        (((Nat.dvd_prime prime).mp v).resolve_left h.ne_one)))
  ext x
  constructor
  · intro h
    obtain ⟨m,d⟩ := mem_filter.mp h
    obtain ⟨i,a⟩ := mem_filter.mp m
    obtain ⟨y,rfl⟩ := d
    rw [mul_comm] at i a ⊢
    rw [mem_Ioc] at i
    refine mem_image.mpr ⟨y,mem_filter.mpr ⟨?_,(eq y).mp a⟩,rfl⟩
    rw [endpt,mem_Ioc,Nat.div_lt_iff_lt_mul prime.pos,Nat.le_div_iff_mul_le prime.pos]
    exact i
  · intro h
    obtain ⟨y,m,rfl⟩ := mem_image.mp h
    obtain ⟨i,a⟩ := mem_filter.mp m
    rw [endpt,mem_Ioc,Nat.div_lt_iff_lt_mul prime.pos,Nat.le_div_iff_mul_le prime.pos] at i
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ioc.mpr i,(eq y).mpr a⟩,dvd_mul_left _ _⟩

theorem sift_step (z s N : ℕ) (hp : (z+1).Prime) :
    (sift (z+1) s N).card + (sift z (s/(z+1)) (lengthQ s N (z+1))).card =
      (sift z s N).card := by
  have eq : sift (z+1) s N = (sift z s N).filter fun x => ¬ (z+1) ∣ x := by
    ext x
    simp [sift,avoids,Nat.primesLE_succ,hp,and_comm,and_left_comm]
  have a := card_filter_add_card_filter_not (s := sift z s N) (fun x => z+1 ∣ x)
  rw [sift_mul s N _ _ hp (by omega),card_image_of_injective _
    (fun _ _ h => Nat.eq_of_mul_eq_mul_right hp.pos h)] at a
  rw [eq,add_comm]
  exact a

theorem vol_step (z : ℕ) (hp : (z+1).Prime) :
    volume (z+1) = volume z * (1 - 1/((z+1:ℕ):ℝ)) := by
  rw [volume,Nat.primesLE_succ,if_pos hp,prod_insert (Nat.notMem_primesLE z),mul_comm]
  rfl

theorem vol_pos (z : ℕ) : 0 < volume z := by
  apply prod_pos
  intro p hp
  have pr := (Nat.mem_primesLE.mp hp).2
  exact sub_pos.mpr ((div_lt_one (by exact_mod_cast pr.pos : 0 < (p:ℝ))).mpr (by exact_mod_cast pr.one_lt))

theorem vol_anti : Antitone volume := by
  apply antitone_nat_of_succ_le
  intro n
  by_cases h : (n+1).Prime
  · rw [vol_step n h]
    exact mul_le_of_le_one_right (vol_pos _).le (sub_le_self _ (by positivity))
  · simp [volume,Nat.primesLE_succ,h]

theorem vol_one (z : ℕ) : volume z ≤ 1 := by
  simpa [volume] using vol_anti (Nat.zero_le z)

def err (z s N : ℕ) := |((sift z s N).card:ℝ) - N * volume z|

theorem err_step (z s N : ℕ) (hp : (z+1).Prime) :
    err (z+1) s N ≤ err z s N + err z (s/(z+1)) (lengthQ s N (z+1)) + volume z := by
  have a := congrArg (fun k : ℕ => (k:ℝ)) (sift_step z s N hp)
  simp only [Nat.cast_add] at a
  have b := abs_le.mp (lengthQ_real s N (z+1) hp.pos)
  have k := mul_le_mul_of_nonneg_right b.1 (vol_pos z).le
  have l := mul_le_mul_of_nonneg_right b.2 (vol_pos z).le
  unfold err
  rw [vol_step z hp]
  simp only [div_eq_mul_inv] at *
  apply abs_le.mpr
  constructor <;> linarith [le_abs_self (((sift z s N).card:ℝ)-N*volume z),
    neg_le_abs (((sift z s N).card:ℝ)-N*volume z),
    le_abs_self (((sift z (s/(z+1)) (lengthQ s N (z+1))).card:ℝ)-lengthQ s N (z+1)*volume z),
    neg_le_abs (((sift z (s/(z+1)) (lengthQ s N (z+1))).card:ℝ)-lengthQ s N (z+1)*volume z)]

end
end Erdos708.IntegralBound.Root
