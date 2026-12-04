import PrizeStatement
import IntervalLevelCover
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Data.Int.NatAbs

open Finset Filter

namespace Erdos708.SignedAndFinite

/-- Exact cardinality of the interval, with an arbitrary signed starting point. -/
def SignedSuffices (n k : ℕ) : Prop :=
  ∀ A : Finset ℕ, A.card = n → (∀ a ∈ A, 2 ≤ a) → ∀ s : ℤ,
    ∃ B : Finset ℤ, B ⊆ Ico s (s + (A.sup id : ℕ)) ∧ B.card ≤ k ∧
      (∏ a ∈ A, (a : ℤ)) ∣ ∏ b ∈ B, b

/-- The stronger part of the original problem. -/
def Strong : Prop := ∀ n, SignedSuffices n (2*n)

private theorem embed_nat_cover (A B : Finset ℕ) {I : Finset ℤ} {k : ℕ}
    {f : ℕ → ℤ} (hf : Function.Injective f)
    (maps : ∀ x ∈ B, f x ∈ I) (abs_eq : ∀ x ∈ B, (f x).natAbs = x)
    (size : B.card ≤ k) (cover : (∏ a ∈ A, a) ∣ ∏ b ∈ B, b) :
    ∃ C : Finset ℤ, C ⊆ I ∧ C.card ≤ k ∧ (∏ a ∈ A, (a : ℤ)) ∣ ∏ c ∈ C, c := by
  classical
  refine ⟨B.image f, ?_, ?_, ?_⟩
  · intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    exact maps x hx
  · simpa [card_image_of_injective B hf] using size
  · rw [prod_image hf.injOn, ←Int.natAbs_dvd_natAbs]
    change Int.natAbsHom (∏ a ∈ A, (a : ℤ)) ∣ Int.natAbsHom (∏ b ∈ B, f b)
    rw [map_prod, map_prod]
    change (∏ a ∈ A, Int.natAbsHom (a : ℤ)) ∣
      ∏ b ∈ B, Int.natAbsHom (f b)
    simp only [Int.natAbsHom_apply, Int.natAbs_natCast]
    rw [prod_congr rfl abs_eq]
    exact cover

theorem lift_positive_cover (A : Finset ℕ) {k : ℕ} (kn : 1 ≤ k)
    (h : ∀ m : ℕ, 1 ≤ m → ∃ B : Finset ℕ,
      B ⊆ Ico m (m + A.sup id) ∧ B.card ≤ k ∧ (∏ a ∈ A, a) ∣ ∏ b ∈ B, b)
    (s : ℤ) : ∃ B : Finset ℤ, B ⊆ Ico s (s + (A.sup id : ℕ)) ∧ B.card ≤ k ∧
      (∏ a ∈ A, (a : ℤ)) ∣ ∏ b ∈ B, b := by
  classical
  let M := A.sup id
  by_cases hs : 1 ≤ s
  · have eqs : (s.toNat : ℤ) = s := Int.toNat_of_nonneg (by omega)
    have hs' : 1 ≤ s.toNat := by omega
    obtain ⟨B,hB,hk,hd⟩ := h s.toNat hs'
    apply embed_nat_cover A B (f := (fun x : ℕ => (x : ℤ)))
      (fun x y eq => by change (x:ℤ) = (y:ℤ) at eq; omega) ?_ (by simp) hk hd
    intro x hx
    have hh := mem_Ico.mp (hB hx)
    apply mem_Ico.mpr
    change s ≤ (x:ℤ) ∧ (x:ℤ) < s+(M:ℤ)
    have lo : ((s.toNat : ℕ) : ℤ) ≤ (x:ℤ) := by exact_mod_cast hh.1
    have hi : (x:ℤ) < (s.toNat:ℤ)+(M:ℤ) := by exact_mod_cast hh.2
    omega
  · by_cases hz : 0 < s+(M:ℤ)
    · refine ⟨{0}, ?_, by simpa using kn, by simp⟩
      intro v hv
      have eqv : v = 0 := mem_singleton.mp hv
      subst v
      exact mem_Ico.mpr ⟨by omega,hz⟩
    · let z := 1-s-(M:ℤ)
      have hzp : 1 ≤ z := by dsimp [z]; omega
      have eqz : (z.toNat : ℤ) = z := Int.toNat_of_nonneg (by omega)
      obtain ⟨B,hB,hk,hd⟩ := h z.toNat (by omega)
      apply embed_nat_cover A B (f := (fun x : ℕ => -(x:ℤ)))
        (fun x y eq => by exact_mod_cast neg_injective eq) ?_ (by simp) hk hd
      intro x hx
      have hh := mem_Ico.mp (hB hx)
      apply mem_Ico.mpr
      change s ≤ -(x:ℤ) ∧ -(x:ℤ) < s+(M:ℤ)
      have lo : ((z.toNat : ℕ) : ℤ) ≤ (x:ℤ) := by exact_mod_cast hh.1
      have hi : (x:ℤ) < (z.toNat:ℤ)+(M:ℤ) := by exact_mod_cast hh.2
      dsimp [z] at eqz
      omega

theorem positive_to_signed {n k : ℕ} (kn : 1 ≤ k)
    (h : PrizeStatement.SizeSuffices n k) : SignedSuffices n k := by
  intro A hA hlo
  exact lift_positive_cover A kn (h A hA hlo)

/-- The coefficient two only requires an average support size at most two. -/
theorem average_rank_two_signed (A : Finset ℕ) (hlo : ∀ a ∈ A, 2 ≤ a)
    (rankBudget : (∑ a ∈ A, a.primeFactors.card) ≤ 2 * A.card) (s : ℤ) :
    ∃ B : Finset ℤ, B ⊆ Ico s (s + (A.sup id : ℕ)) ∧ B.card ≤ 2 * A.card ∧
      (∏ a ∈ A, (a : ℤ)) ∣ ∏ b ∈ B, b := by
  by_cases nonempty : A.Nonempty
  · have positive := card_pos.mpr nonempty
    refine lift_positive_cover A (by omega) ?_ s
    intro m hm
    have hAM : A ⊆ Ioc 0 (A.sup id) := by
      intro a ha
      exact mem_Ioc.mpr ⟨by have := hlo a ha; omega, le_sup (f := id) ha⟩
    obtain ⟨B, hB, hk, _, hd⟩ := IntervalLevelCover.coverByDistinctPrimeFactors A (m-1) (A.sup id) hAM
    refine ⟨B, ?_, hk.trans rankBudget, hd⟩
    intro b hb
    have hh := mem_Ioc.mp (hB hb)
    exact mem_Ico.mpr ⟨by omega, by omega⟩
  · rw [not_nonempty_iff_eq_empty] at nonempty
    subst A
    exact ⟨∅, empty_subset _, by simp, by simp⟩

theorem rank_two_signed (A : Finset ℕ) (hlo : ∀ a ∈ A, 2 ≤ a)
    (rankTwo : ∀ a ∈ A, a.primeFactors.card ≤ 2) (s : ℤ) :
    ∃ B : Finset ℤ, B ⊆ Ico s (s + (A.sup id : ℕ)) ∧ B.card ≤ 2 * A.card ∧
      (∏ a ∈ A, (a : ℤ)) ∣ ∏ b ∈ B, b := by
  have hBudget := sum_le_sum (fun a ha => rankTwo a ha)
  exact average_rank_two_signed A hlo (by simpa [Nat.mul_comm] using hBudget) s

/-- Signed form of the checked asymptotic proof by @begcdn. -/
theorem asymptotic_signed : ∀ ε > (0:ℝ), ∀ᶠ n : ℕ in atTop,
    ∃ k : ℕ, (k:ℝ) ≤ (2+ε)*n ∧ SignedSuffices n k := by
  intro ε he
  filter_upwards [PrizeStatement.main (ε/2) (by positivity), eventually_ge_atTop 1]
    with n hn hn'
  obtain ⟨k,hk,cover⟩ := hn
  refine ⟨max k 1, ?_, positive_to_signed (by omega) ?_⟩
  · have hn1 : 1 ≤ (n:ℝ) := by exact_mod_cast hn'
    have mul := mul_le_mul_of_nonneg_right (show 2+ε/2 ≤ 2+ε by linarith)
      (show (0:ℝ) ≤ n by positivity)
    push_cast
    exact max_le (hk.trans mul) (by nlinarith)
  · intro A hc hl m hm
    obtain ⟨B,hB,hsize,hd⟩ := cover A hc hl m hm
    exact ⟨B,hB,hsize.trans (le_max_left _ _),hd⟩

/-- The finite strong bound when the interval itself has at most twice as many positions. -/
theorem dense_exact (A : Finset ℕ) (s : ℤ) (hA : ∀ x ∈ A, 2 ≤ x)
    (hM : A.sup id ≤ 2*A.card) :
    ∃ B : Finset ℤ, B ⊆ Ico s (s + (A.sup id : ℕ)) ∧ B.card ≤ 2*A.card ∧
      (∏ a ∈ A, (a:ℤ)) ∣ ∏ b ∈ B,b := by
  classical
  let M := A.sup id
  let I : Finset ℤ := Ico s (s+(M:ℤ))
  refine ⟨I,subset_rfl,?_,?_⟩
  · change (Ico s (s+(M:ℤ))).card ≤ 2*A.card
    have eq : (Ico s (s+(M:ℤ))).card = M := by simp
    rw [eq]
    exact hM
  let S := A.image (fun a => a-1)
  have hinj : Set.InjOn (fun a : ℕ => a-1) A := by
    intro x hx y hy eq
    have a := hA x hx
    have b := hA y hy
    change x-1 = y-1 at eq
    omega
  have hs : S ⊆ range M := by
    intro v hv
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
    have hb : x ≤ M := le_sup (f:=id) hx
    have ha := hA x hx
    exact mem_range.mpr (by omega)
  have hfact : (∏ a ∈ A, (a:ℤ)) ∣ (M.factorial:ℤ) := by
    have eq : (∏ x ∈ S, ((x+1:ℕ):ℤ)) = ∏ a ∈ A, (a:ℤ) := by
      unfold S
      rw [prod_image hinj]
      exact prod_congr rfl (fun a ha => by have h := hA a ha; exact_mod_cast (show a-1+1=a by omega))
    rw [←eq, ←prod_range_add_one_eq_factorial]
    push_cast
    exact prod_dvd_prod_of_subset _ _ _ hs
  apply hfact.trans
  have he : (range M).image (fun v : ℕ => s+(v:ℤ)) = I := by
    ext v
    constructor
    · intro hv
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
      have lt := mem_range.mp hi
      exact mem_Ico.mpr (by omega)
    · intro hv
      have hb := mem_Ico.mp hv
      have hpos : 0 ≤ v-s := by omega
      have eqv : ((v-s).toNat:ℤ) = v-s := Int.toNat_of_nonneg hpos
      exact mem_image.mpr ⟨(v-s).toNat, mem_range.mpr (by omega), by omega⟩
  have inj : Function.Injective (fun v : ℕ => s+(v:ℤ)) := by
    intro i j eq
    change s+(i:ℤ) = s+(j:ℤ) at eq
    omega
  rw [←he, prod_image inj.injOn]
  exact Nat.factorial_coe_dvd_prod M s

private theorem find_multiple (s d : ℕ) (hd : 0 < d) :
    ∃ x, x ∈ Ico s (s+d) ∧ d ∣ x := by
  have he := Nat.mod_add_div s d
  have hr := Nat.mod_lt s hd
  by_cases hz : s % d = 0
  · exact ⟨s,mem_Ico.mpr ⟨by rfl,by omega⟩,Nat.dvd_iff_mod_eq_zero.mpr hz⟩
  · use d*(s/d+1)
    rw [Nat.mul_add, Nat.mul_one]
    exact ⟨mem_Ico.mpr ⟨by omega,by omega⟩,⟨s/d+1,by rw [Nat.mul_add, Nat.mul_one]⟩⟩

theorem one_exact : SignedSuffices 1 1 := by
  apply positive_to_signed (by rfl)
  intro A hc hl s hs
  obtain ⟨a,hA⟩ := card_eq_one.mp hc
  subst A
  have ha : 0 < a := by have h := hl a (by simp); omega
  obtain ⟨x,hx,hd⟩ := find_multiple s a ha
  refine ⟨{x},?_,by simp,by simpa using hd⟩
  simpa using hx

private theorem small_multiple_unique {d x : ℕ} (hx : 0 < x)
    (hdiv : d ∣ x) (ht : x < 2*d) : x = d := by
  obtain ⟨m,rfl⟩ := hdiv
  have hpos : 0 < m := Nat.pos_of_mul_pos_left hx
  by_cases hm : m = 1
  · simp [hm]
  · have h2 : 2 ≤ m := by omega
    have hle := Nat.mul_le_mul_left d h2
    omega

/-- If the two first choices coincide, keep the common multiple and add a gcd multiple. -/
theorem cover_two_numbers (a b s M : ℕ) (ha : 0 < a) (hb : 0 < b)
    (hab : a ≠ b) (haM : a ≤ M) (hbM : b ≤ M) :
    ∃ B : Finset ℕ, B ⊆ Ico s (s+M) ∧ B.card ≤ 2 ∧ a*b ∣ ∏ x ∈ B,x := by
  have mono {d x : ℕ} (hd : d ≤ M) (hx : x ∈ Ico s (s+d)) : x ∈ Ico s (s+M) := by
    have hx' := mem_Ico.mp hx
    exact mem_Ico.mpr ⟨hx'.1,by omega⟩
  obtain ⟨x,hx,hdx⟩ := find_multiple s a ha
  obtain ⟨y,hy,hdy⟩ := find_multiple s b hb
  by_cases hxy : x = y
  · subst y
    let g := a.gcd b
    have hp : 0 < g := Nat.gcd_pos_of_pos_left _ ha
    have hgM : 2*g ≤ M := by
      by_contra! hlt
      have e1 : a = g := small_multiple_unique ha (Nat.gcd_dvd_left _ _) (by omega)
      have e2 : b = g := small_multiple_unique hb (Nat.gcd_dvd_right _ _) (by omega)
      exact hab (e1.trans e2.symm)
    obtain ⟨z,hz,hdz⟩ := find_multiple s g hp
    have hz' := mem_Ico.mp hz
    let u := if x = z then z+g else z
    have huI : u ∈ Ico s (s+M) := by
      dsimp [u]
      split <;> exact mem_Ico.mpr ⟨by omega,by omega⟩
    have hxu : x ≠ u := by
      dsimp [u]
      split <;> omega
    have gu : g ∣ u := by
      dsimp [u]
      split
      · exact dvd_add hdz (dvd_refl g)
      · exact hdz
    have lx := Nat.lcm_dvd hdx hdy
    refine ⟨{x,u}, ?_, ?_, ?_⟩
    · intro v hv
      rcases mem_insert.mp hv with rfl | huv
      · exact mono haM hx
      · have eqv : v = u := mem_singleton.mp huv
        simpa [eqv] using huI
    · simp [hxu]
    · simp [prod_insert, hxu]
      have ht := mul_dvd_mul lx gu
      rw [mul_comm (a.lcm b), show g = a.gcd b by rfl, Nat.gcd_mul_lcm] at ht
      exact ht
  · refine ⟨{x,y}, ?_, ?_, ?_⟩
    · intro v hv
      rcases mem_insert.mp hv with rfl | hv
      · exact mono haM hx
      · have eqv : v = y := mem_singleton.mp hv
        simpa [eqv] using mono hbM hy
    · simp [hxy]
    · simpa [prod_insert, hxy] using (mul_dvd_mul hdx hdy)

theorem two_exact : SignedSuffices 2 2 := by
  apply positive_to_signed (by decide)
  intro A hc hl s hs
  obtain ⟨a,b,hab,hA⟩ := card_eq_two.mp hc
  subst A
  have hela : 2 ≤ a := hl a (by simp)
  have helb : 2 ≤ b := hl b (by simp)
  have haM : a ≤ ({a,b} : Finset ℕ).sup id := le_sup (f := id) (by simp)
  have hbM : b ≤ ({a,b} : Finset ℕ).sup id := le_sup (f := id) (by simp)
  simpa [prod_insert,hab] using cover_two_numbers a b s _ (by omega) (by omega) hab haM hbM

theorem one_lower : ¬ SignedSuffices 1 0 := by
  intro h
  have hrs : ∀ x ∈ ({2} : Finset ℕ), 2 ≤ x := by simp
  obtain ⟨B,_,hB,hd⟩ := h {2} (by simp) hrs 1
  have empty : B = ∅ := card_eq_zero.mp (by omega)
  subst B
  simp at hd

theorem two_lower : ¬ SignedSuffices 2 1 := by
  intro h
  have hrs : ∀ x ∈ ({2,3} : Finset ℕ), 2 ≤ x := by
    intro x hx
    simp only [mem_insert,mem_singleton] at hx
    omega
  obtain ⟨B,hB,hc,hd⟩ := h {2,3} (by decide +kernel) hrs 1
  have eqI : Ico (1:ℤ) (1 + (({2,3}:Finset ℕ).sup id : ℕ)) = {1,2,3} := by
    decide +kernel
  have fit : B ∈ ({1,2,3}:Finset ℤ).powerset := mem_powerset.mpr (eqI ▸ hB)
  have bad : ∀ C ∈ ({1,2,3}:Finset ℤ).powerset,
      C.card ≤ 1 → ¬ ((6:ℤ) ∣ ∏ b ∈ C,b) := by decide +kernel
  exact bad B fit hc (by simpa using hd)

#print axioms asymptotic_signed
#print axioms average_rank_two_signed
#print axioms rank_two_signed
#print axioms dense_exact
#print axioms one_exact
#print axioms two_exact
#print axioms one_lower
#print axioms two_lower
end Erdos708.SignedAndFinite
