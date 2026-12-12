import IntervalLevelCover
import Mathlib.Tactic

/-! Place regular blocks outside a reserved set, then use full supply to
pay one deferred prime at a time. The latter step also works with repeated
primes and does not require coprimality with the regular demand. -/
namespace Erdos708.IntegralBound
open Finset IntervalLevelCover

private theorem regular_place (M s t : ℕ) (F : Finset ℕ) (B : List ℕ)
    (hf : F ⊆ Ioc s (s+M)) (hb : ∀ d ∈ B, 0 < d ∧ t*d ≤ M)
    (cost : F.card + B.length ≤ t) :
    ∃ C ⊆ Ioc s (s+M), C.card ≤ F.card + B.length ∧
      (∏ i ∈ F, i) * B.prod ∣ ∏ i ∈ C, i := by
  induction B generalizing F with
  | nil => exact ⟨F,hf,by simp,by simp⟩
  | cons d B ih =>
    obtain ⟨hd,cap⟩ := hb d (by simp)
    have enough : F.card < ((Ioc s (s+M)).filter (fun i => d ∣ i)).card := by
      rw [countMultiples s M d hd]
      have lo := (Nat.le_div_iff_mul_le hd).mpr cap
      have add : s/d + M/d ≤ (s+M)/d := Nat.div_add_div_le_add_div
      rw [List.length_cons] at cost
      omega
    obtain ⟨x,hx,fresh⟩ := exists_mem_notMem_of_card_lt_card enough
    obtain ⟨inside,dv⟩ := mem_filter.mp hx
    have card := card_insert_of_notMem fresh
    rw [List.length_cons] at cost ⊢
    obtain ⟨C,hC,hsize,hprod⟩ := ih (insert x F) (insert_subset inside hf)
      (fun a ha => hb a (List.mem_cons_of_mem d ha)) (by omega)
    refine ⟨C,hC,by omega,?_⟩
    rw [prod_insert fresh] at hprod
    rw [List.prod_cons,← mul_assoc,mul_comm (∏ i ∈ F, i) d]
    exact dvd_trans (Nat.mul_dvd_mul (Nat.mul_dvd_mul dv dvd_rfl) dvd_rfl) hprod

private theorem deferred_place (I F : Finset ℕ) (W : ℕ) (D : List ℕ)
    (pos : ∀ x ∈ I, 0 < x) (hf : F ⊆ I) (hd : ∀ d ∈ D, Nat.Prime d)
    (fit : W ∣ ∏ i ∈ F, i) (supply : W*D.prod ∣ ∏ i ∈ I, i) :
    ∃ C ⊆ I, C.card ≤ F.card + D.length ∧ W*D.prod ∣ ∏ i ∈ C, i := by
  induction D with
  | nil => exact ⟨F,hf,by simp,by simpa using fit⟩
  | cons p D ih =>
    have hp := hd p (by simp)
    rw [List.prod_cons,mul_left_comm W p] at supply ⊢
    rw [List.length_cons]
    obtain ⟨C,hC,hsize,hprod⟩ := ih (fun a ha => hd a (List.mem_cons_of_mem p ha))
      ((dvd_mul_left _ _).trans supply)
    by_cases done : p*(W*D.prod) ∣ ∏ i ∈ C, i
    · exact ⟨C,hC,by omega,done⟩
    have wp := Nat.pos_of_dvd_of_pos hprod (Finset.prod_pos fun i hi => pos i (hC hi))
    obtain ⟨k,hk⟩ := hprod
    rw [← Finset.prod_sdiff hC,hk,mul_comm (W*D.prod) k,← mul_assoc _ k (W*D.prod)] at supply
    rcases hp.dvd_or_dvd (Nat.dvd_of_mul_dvd_mul_right wp supply) with dv | dv
    · obtain ⟨x,hx,px⟩ := (hp.prime.dvd_finsetProd_iff (fun i => i)).mp dv
      obtain ⟨inside,fresh⟩ := mem_sdiff.mp hx
      refine ⟨insert x C,insert_subset inside hC,by rw [card_insert_of_notMem fresh]; omega,?_⟩
      rw [prod_insert fresh]
      exact Nat.mul_dvd_mul px ⟨k,hk⟩
    · exact (done (by rw [hk,mul_comm (W*D.prod) k]; exact Nat.mul_dvd_mul dv dvd_rfl)).elim

theorem budget_place (M s t Z W : ℕ) (F : Finset ℕ) (B D : List ℕ)
    (hf : F ⊆ Ioc s (s+M)) (hb : ∀ d ∈ B, 0 < d ∧ t*d ≤ M)
    (hd : ∀ d ∈ D, Nat.Prime d ∧ M < t*d) (cost : F.card+B.length+D.length ≤ t)
    (eq : Z = W*D.prod)
    (fit : W ∣ (∏ i ∈ F, i)*B.prod) (supply : Z ∣ ∏ i ∈ Ioc s (s+M), i) :
    ∃ C ⊆ Ioc s (s+M), C.card ≤ F.card+B.length+D.length ∧ Z ∣ ∏ i ∈ C, i := by
  subst Z
  obtain ⟨G,hG,sz,div⟩ := regular_place M s t F B hf hb (by omega)
  obtain ⟨C,hC,sz',div'⟩ := deferred_place (Ioc s (s+M)) G W D
    (fun x hx => Nat.zero_le s |>.trans_lt (mem_Ioc.mp hx).1) hG
    (fun p hp => (hd p hp).1) (fit.trans div) supply
  exact ⟨C,hC,by omega,div'⟩

#print axioms budget_place
end Erdos708.IntegralBound
