import Prime17
import Mathlib.Data.Nat.Squarefree
import Mathlib.Tactic
open Finset
namespace Finite17

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem wheel_prefix :
    (List.range 4620).all (fun j =>
      j.blt 500 || (125*primeCount j).ble (24*j)) = true := by
  decide +kernel

private theorem φ210 : Nat.totient 210 = 48 := by decide +kernel
private theorem φ2310 : Nat.totient 2310 = 480 := by
  change Nat.totient (210*11) = 480
  rw [Nat.totient_mul (by decide), φ210, Nat.totient_prime (by decide)]
private theorem φ30030 : Nat.totient 30030 = 5760 := by
  change Nat.totient (2310*13) = 5760
  rw [Nat.totient_mul (by decide), φ2310, Nat.totient_prime (by decide)]

private theorem anchor {j m t : ℕ} (h : 210 ≤ m) (hm : m ≤ j) (ha : primeCount m = t) :
    Nat.primeCounting j ≤ t + 48*((j-m)/210+1) := by
  have hh := Nat.primeCounting_add_le (a:=210) (k:=m) (by decide) h (j-m)
  rw [Nat.add_sub_of_le hm, φ210, ← primeCount_eq m, ha] at hh
  exact hh

private theorem prime_upper_pad {j : ℕ} (h : 14452 ≤ j) :
    100 * Nat.primeCounting j + 120000 ≤ 21*j := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    by_cases hj : j < 16761
    · have hh := anchor (by decide : 210 ≤ 14452) h prime_table.2.2.2.2.2.2.2
      omega
    let m := j - 2309
    have hm : 2310 ≤ m := by unfold m; omega
    have he : m + 2309 = j := by unfold m; omega
    have h₁ := ih m (by omega) (by omega)
    have h₂ := Nat.primeCounting_add_le (a := 2310) (k := m) (by decide) hm 2309
    rw [he, φ2310] at h₂
    omega

/-- A short totient sieve with three moduli, used for the odd squarefree count. -/
theorem prime_192 {j : ℕ} (h : 500 ≤ j) : 125 * Nat.primeCounting j ≤ 24*j := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    by_cases hj : j < 4620
    · have hh := List.all_eq_true.mp wheel_prefix j (List.mem_range.mpr hj)
      rw [Bool.or_eq_true, Nat.blt_eq, Nat.ble_eq, primeCount_eq] at hh
      omega
    by_cases h5 : j < 5204
    · have hh := Nat.monotone_primeCounting (le_of_lt h5)
      rw [← primeCount_eq 5204, prime_table.2.2.2.2.2.1] at hh
      omega
    by_cases h9 : j < 9250
    · have hh := anchor (by decide : 210 ≤ 5204) (by omega : 5204 ≤ j) prime_table.2.2.2.2.2.1
      omega
    by_cases h14 : j < 14452
    · have hh := anchor (by decide : 210 ≤ 9250) (by omega : 9250 ≤ j) prime_table.2.2.2.2.2.2.1
      omega
    by_cases h60 : j < 60059
    · have hh := prime_upper_pad (j := j) (by omega)
      omega
    let m := j - 30029
    have hm : 30030 ≤ m := by unfold m; omega
    have he : m + 30029 = j := by unfold m; omega
    have h₁ := ih m (by omega) (by omega)
    have h₂ := Nat.primeCounting_add_le (a := 30030) (k := m) (by decide) hm 30029
    rw [he, φ30030] at h₂
    omega

/-- Odd squarefree composites. -/
abbrev Candidate (n : ℕ) : Prop :=
  1 < n ∧ n%2 = 1 ∧ ¬Nat.Prime n ∧ Squarefree n

instance : DecidablePred Candidate := fun n => by unfold Candidate; infer_instance

private def goodCount : ℕ → ℕ
  | 0 => 0
  | i+1 => goodCount i + if Candidate (i+1) then 1 else 0

private theorem goodCount_eq (i : ℕ) : goodCount i = Nat.count Candidate (i+1) := by
  induction i with
  | zero => rw [goodCount, Nat.count_one, if_neg (by simp [Candidate])]
  | succ n ih => rw [goodCount,ih,Nat.count_succ Candidate (n+1)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem small_checked :
    (List.range 500).all (fun j => (primeCount j).ble (goodCount j + 12)) = true := by
  decide +kernel

private theorem small_count {k : ℕ} (hk : k < 500) :
    Nat.primeCounting k ≤ Nat.count Candidate (k+1) + 12 := by
  have hh := List.all_eq_true.mp small_checked k (List.mem_range.mpr hk)
  rwa [Nat.ble_eq,primeCount_eq,goodCount_eq] at hh

/-- Odd bases starting from 3. -/
private def base (i : ℕ) := 2*i+3

private def weight (i : ℕ) : ℚ :=
  if (base i).Prime then 1/((base i:ℚ)*(base i)) else 0

private theorem weight_base : ∑ i ∈ range 7, weight i ≤ 2/9 - 1/(4*(7+1)) := by
  norm_num [sum_range_succ,weight,base]

private theorem weight_step (i : ℕ) : weight i ≤
    1/(4*((i:ℚ)+1)) - 1/(4*((i:ℚ)+2)) := by
  have hi : (0:ℚ) ≤ i := by positivity
  have h : weight i ≤ 1/((2*(i:ℚ)+3)*(2*i+3)) := by
    unfold weight base
    push_cast
    split
    · exact le_rfl
    · positivity
  apply le_trans h
  field_simp
  nlinarith

private theorem weight_sum {m : ℕ} (hm : 7 ≤ m) :
    ∑ i ∈ range m, weight i ≤ 2/9 - 1/(4*((m:ℚ)+1)) := by
  induction m,hm using Nat.le_induction with
  | base => exact_mod_cast weight_base
  | succ m _ ih =>
    rw [sum_range_succ]
    push_cast
    have he : (m:ℚ)+1+1=m+2 := by ring
    rw [he]
    linarith [weight_step m]

private def bad (k i : ℕ) : Finset ℕ :=
  if (base i).Prime then
    (range ((k/(base i*base i)+1)/2)).image (fun u => base i*base i*(2*u+1))
  else ∅

private theorem bad_size (k i : ℕ) : ((bad k i).card : ℚ) ≤ k/2 * weight i + 1/2 := by
  unfold bad weight
  split_ifs with hp
  · have h := card_image_le (f := fun u => base i*base i*(2*u+1))
      (s := range ((k/(base i*base i)+1)/2))
    rw [card_range] at h
    have hd := Nat.div_mul_le_self k (base i*base i)
    have hd' : ((k/(base i*base i):ℕ):ℚ) * (base i*base i : ℚ) ≤ k := by exact_mod_cast hd
    have hh : 2*((((range ((k/(base i*base i)+1)/2)).image
        (fun u => base i*base i*(2*u+1))).card):ℚ) ≤ ((k/(base i*base i):ℕ):ℚ)+1 := by
      exact_mod_cast (show 2*((range ((k/(base i*base i)+1)/2)).image
        (fun u => base i*base i*(2*u+1))).card ≤ k/(base i*base i)+1 from by omega)
    have hp' : (0 : ℚ) < base i * (base i : ℚ) := by
      have hpos := hp.pos
      positivity
    rw [mul_one_div, div_right_comm]
    have hdiv := (le_div_iff₀ hp').mpr hd'
    linarith
  · simp

private def spoiled (k : ℕ) := (range (k.sqrt/2)).biUnion (bad k)

private theorem spoiled_size {k : ℕ} (hk : 500 ≤ k) :
    ((spoiled k).card : ℚ) ≤ k/9 + (k.sqrt : ℚ)/4 := by
  have hh : 14 ≤ k.sqrt := Nat.le_sqrt.mpr (by omega)
  have h := weight_sum (m := k.sqrt/2) (by omega)
  have hm : ∑ i ∈ range (k.sqrt/2), weight i ≤ 2/9 := by
    exact le_trans h (sub_le_self _ (by positivity))
  have hq : 2*((k.sqrt/2:ℕ):ℚ) ≤ (k.sqrt:ℚ) := by
    exact_mod_cast (show 2*(k.sqrt/2) ≤ k.sqrt from by omega)
  calc
    _ ≤ ∑ i ∈ range (k.sqrt/2), ((bad k i).card:ℚ) := by
      exact_mod_cast (card_biUnion_le (s:=range (k.sqrt/2)) (t:=bad k))
    _ ≤ ∑ i ∈ range (k.sqrt/2), ((k:ℚ)/2 * weight i + 1/2) := by
      exact sum_le_sum fun i _ => bad_size k i
    _ ≤ _ := by
      rw [sum_add_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul]
      linarith [mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg (α:=ℚ) k)]

private theorem spoiled_mem {k n : ℕ} (hn : n ≤ k) (ho : n%2=1)
    (hs : ¬Squarefree n) : n ∈ spoiled k := by
  rw [Nat.squarefree_iff_prime_squarefree] at hs
  push Not at hs
  obtain ⟨p,hp,hd⟩ := hs
  have hn0 : 0 < n := by omega
  have hp2 : p ≠ 2 := by
    intro h
    subst p
    obtain ⟨t,ht⟩ := hd
    omega
  have he := hp.eq_two_or_odd.resolve_left hp2
  have ht := hp.two_le
  have hsq := Nat.le_of_dvd hn0 hd
  have hle := Nat.le_sqrt.mpr (hsq.trans hn)
  obtain ⟨i,hi⟩ : ∃ i, p = base i := ⟨(p-3)/2, by unfold base; omega⟩
  subst p
  refine mem_biUnion.mpr ⟨i, mem_range.mpr (by unfold base at hle; omega), ?_⟩
  rw [bad, if_pos hp]
  obtain ⟨v,hv⟩ := hd
  have hvle : v ≤ k/(base i*base i) := (Nat.le_div_iff_mul_le (Nat.mul_pos hp.pos hp.pos)).mpr
    (by rw [mul_comm, ← hv]; exact hn)
  have hvo : v%2 = 1 := by
    rw [hv, Nat.mul_mod] at ho
    by_contra! h
    have : v%2=0 := by omega
    simp [this] at ho
  refine mem_image.mpr ⟨v/2, mem_range.mpr (by omega), ?_⟩
  rw [show 2*(v/2)+1=v by omega, ← hv]

private theorem odd_count (k : ℕ) :
    (k+1)/2 ≤ Nat.count Candidate (k+1) + Nat.primeCounting k + 1 + (spoiled k).card := by
  let S := (range (k+1)).filter Candidate
  let U := (range ((k+1)/2)).image (fun i => 2*i+1)
  have hcard : U.card = (k+1)/2 := by
    unfold U
    rw [card_image_of_injective _ (by intro x y h; dsimp only at h; omega), card_range]
  have hsub : U ⊆ S ∪ Nat.primesLE k ∪ {1} ∪ spoiled k := by
    intro n hu
    obtain ⟨i,hi,he⟩ := mem_image.mp hu
    have hi' := mem_range.mp hi
    have ho : n%2 = 1 := by omega
    have hn : n ≤ k := by omega
    simp only [mem_union, mem_singleton]
    by_cases hsf : Squarefree n
    · by_cases hp : n.Prime
      · exact .inl (.inl (.inr (Nat.mem_primesLE.mpr ⟨hn,hp⟩)))
      by_cases h1 : n = 1
      · exact .inl (.inr h1)
      exact .inl (.inl (.inl (mem_filter.mpr ⟨mem_range.mpr (by omega),by omega,ho,hp,hsf⟩)))
    exact .inr (spoiled_mem hn ho hsf)
  rw [← hcard, Nat.count_eq_card_filter_range, ← Nat.primesLE_card_eq_primeCounting]
  apply le_trans (card_le_card hsub)
  have hf := card_union_le (S ∪ Nat.primesLE k ∪ {1}) (spoiled k)
  have hg := card_union_le (S ∪ Nat.primesLE k) {1}
  have hl := card_union_le S (Nat.primesLE k)
  rw [card_singleton] at hg
  change _ ≤ S.card + (Nat.primesLE k).card + 1 + (spoiled k).card
  omega

private theorem large_count {k : ℕ} (hk : 500 ≤ k) :
    Nat.primeCounting k ≤ Nat.count Candidate (k+1) + 12 := by
  have h1 : (k:ℚ) ≤ 2*(Nat.count Candidate (k+1):ℚ) + 2*(Nat.primeCounting k:ℚ) +
      2 + 2*((spoiled k).card:ℚ) := by
    have h := odd_count k
    exact_mod_cast (show k ≤ 2*Nat.count Candidate (k+1) + 2*Nat.primeCounting k +
      2 + 2*(spoiled k).card from by omega)
  have h2 : 125 * (Nat.primeCounting k:ℚ) ≤ 24*(k:ℚ) := by exact_mod_cast prime_192 hk
  have h3 : (k.sqrt:ℚ)*(k.sqrt:ℚ) ≤ k := by exact_mod_cast Nat.sqrt_le k
  have h4 : 0 ≤ (k.sqrt:ℚ) := by positivity
  have h5 : (Nat.primeCounting k:ℚ) ≤ Nat.count Candidate (k+1) + 12 := by
    nlinarith [spoiled_size hk, sq_nonneg ((k.sqrt:ℚ)-26)]
  exact_mod_cast h5

theorem candidates_bound (k : ℕ) : Nat.primeCounting k ≤ Nat.count Candidate (k+1) + 12 := by
  by_cases h : k < 500
  · exact small_count h
  exact large_count (by omega)

private theorem inc_prime {m n : ℕ} (h : m < n) (hp : n.Prime) :
    Nat.primeCounting m < Nat.primeCounting n := by
  apply lt_of_le_of_lt (Nat.count_monotone Nat.Prime (show m+1 ≤ n from h))
  exact Nat.count_lt_count_succ_iff.mpr hp

private theorem select_candidate (hcount : ∀ k, Nat.primeCounting k ≤ Nat.count Candidate (k+1) + 12)
    (q : ℕ) (hp : q.Prime) (hq : 37 < q) :
    ∃ v, v ≤ q ∧ Candidate v ∧ Nat.count Candidate (v+1) + 12 = Nat.primeCounting q := by
  have ex : ∃ v, Nat.primeCounting q ≤ Nat.count Candidate (v+1) + 12 := ⟨q,hcount q⟩
  have low : 12 < Nat.primeCounting q := by
    have hh : Nat.primeCounting 37 = 12 := by rw [← primeCount_eq]; decide +kernel
    exact hh ▸ inc_prime hq hp
  let v := Nat.find ex
  have hv : Nat.primeCounting q ≤ Nat.count Candidate (v+1) + 12 := Nat.find_spec ex
  have prev : Nat.count Candidate v + 12 < Nat.primeCounting q := by
    by_cases h : v = 0
    · rw [h,Nat.count_zero]; omega
    have hl := Nat.find_min ex (m := v-1) (show v-1 < v by omega)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ v)] at hl
    omega
  have hg : Candidate v := Nat.count_lt_count_succ_iff.mp (by omega)
  refine ⟨v,Nat.find_min' ex (hcount q),hg,?_⟩
  rw [Nat.count_succ Candidate v,if_pos hg] at hv ⊢
  omega

private def swap (p u : ℕ) := if p ∣ u then 2*(u/p) else u

private theorem swap_inj {p u v : ℕ} (_pp : p.Prime)
    (hu : Candidate u) (hv : Candidate v) (he : swap p u = swap p v) : u = v := by
  have ho := hu.2.1
  have ho' := hv.2.1
  unfold swap at he
  split_ifs at he with a b
  · have he' : u/p = v/p := by omega
    rw [← Nat.mul_div_cancel' a, ← Nat.mul_div_cancel' b, he']
  · omega
  · omega
  · exact he

private theorem swap_ok {p u : ℕ} (pp : p.Prime) (hu : Candidate u) :
    1 < swap p u ∧ swap p u ≤ u ∧ ¬p ∣ swap p u ∧
      Squarefree (swap p u) ∧ ¬Nat.Prime (swap p u) := by
  obtain ⟨h,ho,hp,hs⟩ := hu
  unfold swap
  split_ifs with hd
  · obtain ⟨k,rfl⟩ := hd
    rw [Nat.mul_div_cancel_left _ pp.pos]
    have hk : 1 < k := by
      by_cases hk : k = 1
      · simp [hk,pp] at hp
      by_cases h0 : k = 0
      · simp [h0] at h
      omega
    obtain ⟨hcop,_,hsk⟩ := Nat.squarefree_mul_iff.mp hs
    have hodd : k%2 = 1 := by
      rw [Nat.mul_mod] at ho
      by_contra! h'
      have : k%2=0 := by omega
      simp [this] at ho
    have hp2 : ¬ p ∣ 2 := by
      intro h2
      have he := Nat.le_of_dvd (by decide : 0 < 2) h2
      have hpp := pp.two_le
      have hp' : p = 2 := by omega
      simp [hp'] at ho
    refine ⟨by omega,Nat.mul_le_mul_right _ pp.two_le,?_,?_,Nat.not_prime_mul (by decide) (by omega)⟩
    · rw [pp.dvd_mul]
      exact not_or_intro hp2 (pp.coprime_iff_not_dvd.mp hcop)
    · exact Nat.squarefree_mul_iff.mpr ⟨Nat.coprime_two_left.mpr (Nat.odd_iff.mpr hodd),
        by decide +kernel,hsk⟩
  · exact ⟨h, le_rfl, hd, hs, hp⟩

private theorem two_prime_divisors {v : ℕ} (h : 1 < v) (hs : Squarefree v) (hp : ¬v.Prime) :
    ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r ≠ s ∧ r ∣ v ∧ s ∣ v := by
  obtain ⟨r,hr,k,rfl⟩ := Nat.exists_prime_and_dvd (show v ≠ 1 by omega)
  have hk : k ≠ 1 := by
    rintro rfl
    simp [hr] at hp
  obtain ⟨s,hsp,hd⟩ := Nat.exists_prime_and_dvd hk
  refine ⟨r,s,hr,hsp,?_,dvd_mul_right _ _,hd.trans (dvd_mul_left _ _)⟩
  rintro rfl
  exact (hr.coprime_iff_not_dvd.mp (Nat.squarefree_mul_iff.mp hs).1) hd

theorem replacement_injection_of_count (hcount : ∀ k, Nat.primeCounting k ≤ Nat.count Candidate (k+1) + 12)
    {p : ℕ} (pp : p.Prime) :
    ∃ f : ℕ → ℕ,
      (∀ q : ℕ, q.Prime → 37 < q → 0 < f q ∧ f q ≤ q ∧ ¬p ∣ f q ∧
        (∀ t : ℕ, t.Prime → (f q).factorization t ≤ 1) ∧
        ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r ≠ s ∧ r ∣ f q ∧ s ∣ f q) ∧
      Set.InjOn f {q : ℕ | q.Prime ∧ 37 < q} := by
  choose! u hu hgood heq using select_candidate hcount
  refine ⟨fun q => swap p (u q), ?_, ?_⟩
  · intro q hp hq
    obtain ⟨h,hle,hnd,hs,hc⟩ := swap_ok pp (hgood q hp hq)
    exact ⟨by dsimp; omega,hle.trans (hu q hp hq),hnd,
      fun t _ => (Nat.squarefree_iff_factorization_le_one (by omega)).mp hs t,
      two_prime_divisors h hs hc⟩
  · rintro q ⟨hp,hq⟩ q' ⟨hp',hq'⟩ he
    have huu := swap_inj pp (hgood q hp hq) (hgood q' hp' hq') he
    have ha := heq q hp hq
    rw [huu, heq q' hp' hq'] at ha
    rcases lt_trichotomy q q' with h|h|h
    · have := inc_prime h hp'
      omega
    · exact h
    · have := inc_prime h hp
      omega

/-- Lemma 7 of the effective supplement. For each prime p, simultaneously
replace every prime q above 37 by a smaller squarefree composite coprime to p.
The output includes distinct prime divisors for constructing two records.
-/
theorem replacement_injection {p : ℕ} (pp : p.Prime) :
    ∃ f : ℕ → ℕ,
      (∀ q : ℕ, q.Prime → 37 < q → 0 < f q ∧ f q ≤ q ∧ ¬p ∣ f q ∧
        (∀ t : ℕ, t.Prime → (f q).factorization t ≤ 1) ∧
        ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r ≠ s ∧ r ∣ f q ∧ s ∣ f q) ∧
      Set.InjOn f {q : ℕ | q.Prime ∧ 37 < q} :=
  replacement_injection_of_count candidates_bound pp

end Finite17
