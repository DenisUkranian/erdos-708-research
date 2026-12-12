import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Algebra.BigOperators.Associated
import SquareRootLimit
import WideFinal

/-!
# Restricted families and the sharper semiprime estimate
-/

/-! ## Pay Remaining -/

/-! Extending a partial product cover within a finite set of positive sites.
Each missing prime occurrence costs at most one additional site. -/
namespace Erdos708.IntegralBound
open Finset

theorem mul_omega {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (a*b).primeFactorsList.length = a.primeFactorsList.length + b.primeFactorsList.length :=
  ArithmeticFunction.cardFactors_mul ha hb

theorem product_omega {ι : Type} (A : Finset ι) (f : ι → ℕ) (nz : ∀ i ∈ A, f i ≠ 0) :
    (∏ i ∈ A, f i).primeFactorsList.length = ∑ i ∈ A, (f i).primeFactorsList.length := by
  classical
  induction A using Finset.induction_on with
  | empty => simp
  | @insert a A ha ih =>
    have hn := fun i hi => nz i (mem_insert_of_mem hi)
    rw [prod_insert ha, sum_insert ha, mul_omega (nz a (mem_insert_self _ _))
      (prod_ne_zero_iff.mpr hn), ih hn]

private theorem pay_prime (I B : Finset ℕ) (C p : ℕ) (cn : C ≠ 0)
    (hB : B ⊆ I) (pp : p.Prime) (full : C*p ∣ ∏ b ∈ I, b)
    (paid : C ∣ ∏ b ∈ B, b) :
    ∃ T ⊆ I, C*p ∣ (∏ b ∈ T, b) ∧ T.card ≤ B.card + 1 := by
  obtain ⟨t,ht⟩ := paid
  rw [← prod_sdiff hB, ht, Nat.mul_comm _ (C*t), Nat.mul_assoc,
    Nat.mul_dvd_mul_iff_left (Nat.pos_of_ne_zero cn)] at full
  rcases pp.dvd_mul.mp full with paid | rem
  · exact ⟨B, hB, ht.symm ▸ Nat.mul_dvd_mul_left C paid, Nat.le_succ _⟩
  obtain ⟨x,hx,dvd⟩ := (pp.prime.dvd_finsetProd_iff (fun x : ℕ => x)).mp rem
  obtain ⟨hi,nb⟩ := mem_sdiff.mp hx
  refine ⟨insert x B, insert_subset hi hB, ?_, (card_insert_of_notMem nb).le⟩
  rw [prod_insert nb, ht, Nat.mul_comm x]
  exact Nat.mul_dvd_mul (dvd_mul_right C t) dvd

theorem pay_remaining (D C : ℕ) (I B : Finset ℕ) (hpos : ∀ b ∈ I, b ≠ 0)
    (hB : B ⊆ I) (hd : D ∣ ∏ b ∈ I, b) (hc : C ∣ D) (hs : C ∣ ∏ b ∈ B, b) :
    ∃ S ⊆ I, D ∣ (∏ b ∈ S, b) ∧
      S.card + C.primeFactorsList.length ≤ B.card + D.primeFactorsList.length := by
  have dn := ne_zero_of_dvd_ne_zero (prod_ne_zero_iff.mpr hpos) hd
  obtain ⟨x,he⟩ := hc
  induction x using Nat.strong_induction_on generalizing C B with
  | h x ih =>
    by_cases hx : x = 1
    · rw [hx, Nat.mul_one] at he
      subst C
      exact ⟨B,hB,hs,le_rfl⟩
    obtain ⟨p,pp,y,rfl⟩ := Nat.exists_prime_and_dvd hx
    have yn : y ≠ 0 := by intro e; simp [e] at he; exact dn he
    have cn : C ≠ 0 := by intro e; simp [e] at he; exact dn he
    have hy : y < p*y := by
      simpa using Nat.mul_lt_mul_of_pos_right pp.one_lt (Nat.pos_of_ne_zero yn)
    rw [← Nat.mul_assoc] at he
    have cp : C*p ∣ D := ⟨y,he⟩
    obtain ⟨T,ti,pay,ct⟩ := pay_prime I B C p cn hB pp (cp.trans hd) hs
    obtain ⟨S,si,pay',cs⟩ := ih y hy (C*p) T ti pay he
    rw [mul_omega cn pp.ne_zero,
      show p.primeFactorsList.length = 1 from ArithmeticFunction.cardFactors_apply_prime pp] at cs
    exact ⟨S,si,pay',by omega⟩

#print axioms pay_remaining
end Erdos708.IntegralBound

/-! ## Pair Saving -/

/-! A pair of prime factors in each of many distinct rows gives a uniform
saving over paying for every factor separately. The two factors may coincide.
Ordering rows with the same ordered pair by their quotient avoids collisions. -/
namespace Erdos708.IntegralBound
open Finset PairCoverPipeline

private theorem pair_placement (T : Finset ℕ) (M s : ℕ) (p q : ℕ → ℕ)
    (ha : T ⊆ Ioc 0 M) (hd : ∀ a ∈ T, p a * q a ∣ a) :
    ∃ f : ℕ → ℕ, (∀ a ∈ T, f a ∈ Ioc s (s+M)) ∧ (∀ a ∈ T, p a*q a ∣ f a) ∧
      ∀ a ∈ T, ∀ b ∈ T, f a = f b → p a = p b → q a = q b → a = b := by
  let f := fun a => s/(p a*q a)*(p a*q a) + a
  refine ⟨f, ?_, ?_, ?_⟩
  · intro a h
    obtain ⟨pos,le⟩ := mem_Ioc.mp (ha h)
    have sz := Nat.le_of_dvd pos (hd a h)
    have pd := Nat.pos_of_dvd_of_pos (hd a h) pos
    have lo := Nat.mod_lt s pd
    have hi := Nat.mod_add_div s (p a*q a)
    rw [Nat.mul_comm (p a*q a)] at hi
    rw [mem_Ioc]
    unfold f
    omega
  · intro a h
    exact dvd_add (Nat.dvd_mul_left _ _) (hd a h)
  · intro a _ b _ eq h1 h2
    unfold f at eq
    rw [h1,h2] at eq
    omega

private theorem large_coordinate (T : Finset ℕ) (h : ℕ) (f p q : ℕ → ℕ)
    (inj : ∀ a ∈ T, ∀ b ∈ T, f a = f b → p a = p b → q a = q b → a = b)
    (ht : (2*h)^2 ≤ T.card) :
    2*h ≤ (T.image (fun a => (f a,p a))).card ∨
    2*h ≤ (T.image (fun a => (f a,q a))).card := by
  let L := T.image (fun a => (f a,p a))
  let R := T.image (fun a => (f a,q a))
  have bound : T.card ≤ (L ×ˢ R).card := by
    apply card_le_card_of_injOn (fun a => ((f a,p a),(f a,q a)))
    · intro a ha
      exact mem_product.mpr ⟨mem_image_of_mem _ ha,mem_image_of_mem _ ha⟩
    · intro a ha b hb e
      simp only [Prod.mk.injEq] at e
      exact inj a ha b hb e.1.1 e.1.2 e.2.2
  rw [card_product] at bound
  by_contra! bad
  have hi : max L.card R.card < 2*h := max_lt bad.1 bad.2
  have cost := Nat.mul_le_mul (le_max_left L.card R.card) (le_max_right L.card R.card)
  have hi' := Nat.mul_self_lt_mul_self hi
  rw [pow_two] at ht
  omega

/-- Paying one prime per distinct site-prime pair cannot overdraw a site.
Within each fiber the selected primes are distinct. -/
private theorem distinct_fiber_product (V : Finset ℕ) (f d : ℕ → ℕ)
    (hd : ∀ a ∈ V, (d a).Prime ∧ d a ∣ f a)
    (inj : Set.InjOn (fun a => (f a,d a)) (V : Set ℕ)) :
    (∏ a ∈ V, d a) ∣ ∏ b ∈ V.image f, b := by
  have mp : ∀ a ∈ V, f a ∈ V.image f := fun a ha => mem_image_of_mem _ ha
  rw [← prod_fiberwise_of_maps_to mp d]
  apply prod_dvd_prod_of_dvd
  intro b _
  let F := V.filter (fun a => f a = b)
  have distinct : Set.InjOn d (F : Set ℕ) := by
    intro a ha a' ha' e
    obtain ⟨ha,fa⟩ := mem_filter.mp ha
    obtain ⟨ha',fa'⟩ := mem_filter.mp ha'
    exact inj ha ha' (Prod.ext (fa.trans fa'.symm) e)
  have prim : ∀ r ∈ F.image d, Prime r := by
    intro r hr
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hr
    exact (hd _ (mem_filter.mp ha).1).1.prime
  have div : ∀ r ∈ F.image d, r ∣ b := by
    intro r hr
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hr
    obtain ⟨ha,eq⟩ := mem_filter.mp ha
    exact eq ▸ (hd a ha).2
  have pay := Finset.prod_primes_dvd b prim div
  rw [prod_image distinct] at pay
  exact pay


/-- In any interval of the same length, at least h prime occurrences
can be saved if at least (2h)² rows each supply two prime factors. -/
theorem pair_saving_dvd (A T : Finset ℕ) (M s h : ℕ) (ha : A ⊆ Ioc 0 M) (sub : T ⊆ A)
    (hp : ∀ a ∈ T, ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p*q ∣ a) (ht : (2*h)^2 ≤ T.card) :
    ∃ B ⊆ Ioc s (s+M), B.card + h ≤ (∑ a ∈ A, a.primeFactorsList.length) ∧
      (∏ a ∈ A, a) ∣ ∏ b ∈ B, b := by
  choose! p q pp pq dv using hp
  obtain ⟨f,place,credit,inj⟩ := pair_placement T M s p q (sub.trans ha) dv
  have pos : ∀ a ∈ A, a ≠ 0 := fun _ h => (mem_Ioc.mp (ha h)).1.ne'
  have allD : (∏ a ∈ A, a) ∣ ∏ b ∈ Ioc s (s+M), b := by
    have div := full_supply_finset (A.erase 1) M s (by
      intro a ha'
      obtain ⟨ne,ma⟩ := mem_erase.mp ha'
      have := mem_Ioc.mp (ha ma)
      omega)
    have eq : (∏ a ∈ A.erase 1, a) = ∏ a ∈ A, a := prod_subset (erase_subset _ _)
      (fun a ma nma => by by_contra ne; exact nma (mem_erase.mpr ⟨ne,ma⟩))
    rwa [eq] at div
  have mk (V : Finset ℕ) (v : V ⊆ T) (d : ℕ → ℕ)
      (sd : ∀ a ∈ V, d a ∣ a)
      (pd : (∏ a ∈ V, d a) ∣ ∏ b ∈ V.image f, b)
      (budget : (V.image f).card + h ≤ ∑ a ∈ V, (d a).primeFactorsList.length) :
      ∃ B ⊆ Ioc s (s+M), B.card + h ≤ (∑ a ∈ A, a.primeFactorsList.length) ∧
        (∏ a ∈ A, a) ∣ ∏ b ∈ B, b := by
    have hb : V.image f ⊆ Ioc s (s+M) := by
      intro b h
      obtain ⟨a,ma,rfl⟩ := mem_image.mp h
      exact place a (v ma)
    have hc : (∏ a ∈ V, d a) ∣ ∏ a ∈ A,a := (prod_dvd_prod_of_dvd d (fun a => a) sd).trans
      (prod_dvd_prod_of_subset V A (fun a => a) (v.trans sub))
    have hz : ∀ b ∈ Ioc s (s+M), b ≠ 0 := by intro b mb; have := mem_Ioc.mp mb; omega
    obtain ⟨S,inc,ds,ct⟩ := pay_remaining _ _ _ _ hz hb allD hc pd
    rw [product_omega V d (fun a h => ne_zero_of_dvd_ne_zero (pos a (sub (v h))) (sd a h)),
      product_omega A _ pos] at ct
    exact ⟨S,inc,by omega,ds⟩
  by_cases many : h ≤ (T.image f).card
  · obtain ⟨V,v,eq,one⟩ := representatives T f
    refine mk V v (fun a => p a*q a) (fun a hv => dv a (v hv)) ?_ ?_
    · rw [prod_image one]
      exact prod_dvd_prod_of_dvd _ _ (fun a hv => credit a (v hv))
    · have b : (∑ a ∈ V,(p a*q a).primeFactorsList.length) = ∑ _ ∈ V,(2:ℕ) := by
        refine sum_congr rfl (fun a hv => ?_)
        rw [mul_omega (pp a (v hv)).ne_zero (pq a (v hv)).ne_zero,
          show (p a).primeFactorsList.length = 1 from ArithmeticFunction.cardFactors_apply_prime (pp a (v hv)),
          show (q a).primeFactorsList.length = 1 from ArithmeticFunction.cardFactors_apply_prime (pq a (v hv))]
      rw [b,sum_const,smul_eq_mul,card_image_of_injOn one]
      rw [← eq,card_image_of_injOn one] at many
      omega
  have large (d : ℕ → ℕ) (pd : ∀ a ∈ T, (d a).Prime) (di : ∀ a ∈ T,d a ∣ p a*q a)
      (big : 2*h ≤ (T.image (fun a => (f a,d a))).card) :
      ∃ B ⊆ Ioc s (s+M), B.card + h ≤ (∑ a ∈ A, a.primeFactorsList.length) ∧
        (∏ a ∈ A, a) ∣ ∏ b ∈ B, b := by
    obtain ⟨V,v,eq,one⟩ := representatives T (fun a => (f a,d a))
    refine mk V v d (fun a hv => (di a (v hv)).trans (dv a (v hv)))
      (distinct_fiber_product V f d (fun a hv => ⟨pd a (v hv),
        (di a (v hv)).trans (credit a (v hv))⟩) one) ?_
    have b : (∑ a ∈ V,(d a).primeFactorsList.length) = ∑ _ ∈ V,(1:ℕ) :=
      sum_congr rfl (fun a hv => ArithmeticFunction.cardFactors_apply_prime (pd a (v hv)))
    simp only [b,sum_const,smul_eq_mul,mul_one]
    rw [← eq,card_image_of_injOn one] at big
    have i : (V.image f).card ≤ (T.image f).card := card_le_card (image_subset_image v)
    omega
  rcases large_coordinate T h f p q inj ht with h1|h2
  · exact large p pp (fun a _ => Nat.dvd_mul_right _ _) h1
  · exact large q pq (fun a _ => Nat.dvd_mul_left _ _) h2

theorem pair_saving (A T : Finset ℕ) (M s h : ℕ) (ha : A ⊆ Ioc 0 M) (sub : T ⊆ A)
    (hp : ∀ a ∈ T, ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ a = p*q) (ht : (2*h)^2 ≤ T.card) :
    ∃ B ⊆ Ioc s (s+M), B.card + h ≤ (∑ a ∈ A, a.primeFactorsList.length) ∧
      (∏ a ∈ A, a) ∣ ∏ b ∈ B, b := by
  refine pair_saving_dvd A T M s h ha sub ?_ ht
  intro a h
  obtain ⟨p,q,pp,pq,eq⟩ := hp a h
  exact ⟨p,q,pp,pq,dvd_of_eq eq.symm⟩

#print axioms pair_saving_dvd
#print axioms pair_saving

end Erdos708.IntegralBound

/-! ## Omega Saving -/

/-! A square-root saving under a bound on the total number of prime
factors, counted with multiplicity. Prime source rows can be restored
after covering all composites, with a cost of one per prime. -/
namespace Erdos708.IntegralBound
open Finset

theorem pair_of_composite {a : ℕ} (ha : 2 ≤ a) (hc : ¬ a.Prime) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p*q ∣ a := by
  obtain ⟨b,⟨d,rfl⟩,hb,hbd⟩ := (Nat.not_prime_iff_exists_dvd_lt ha).mp hc
  have hd : d ≠ 1 := by intro h; simp [h] at hbd
  exact ⟨b.minFac,d.minFac,Nat.minFac_prime (by omega),Nat.minFac_prime hd,
    Nat.mul_dvd_mul (Nat.minFac_dvd b) (Nat.minFac_dvd d)⟩

/-- Removing all prime sources saves one site per removed row against a
budget of two per row. -/
theorem prime_row_saving (A : Finset ℕ) (M s : ℕ)
    (ha : ∀ a ∈ A, 2 ≤ a ∧ a ≤ M) :
    ∃ B ⊆ Ioc s (s+M), B.card + (A.filter Nat.Prime).card ≤ 2*A.card ∧
      (∏ a ∈ A, a) ∣ ∏ b ∈ B, b := by
  let T := A.filter (fun a => ¬ a.Prime)
  have sub : T ⊆ A := filter_subset _ _
  have size : (A.filter Nat.Prime).card + T.card = A.card :=
    card_filter_add_card_filter_not _
  have core : ∃ C ⊆ Ioc s (s+M), C.card ≤ 2*T.card ∧
      (∏ a ∈ T, a) ∣ ∏ b ∈ C, b := by
    by_cases empty : T = ∅
    · exact ⟨∅, empty_subset _, by simp, by simp [empty]⟩
    obtain ⟨C,CI,cs,d⟩ := strict_cover T M s (card_pos.mpr (nonempty_iff_ne_empty.mpr empty))
      (fun a h => ha a (sub h))
    exact ⟨C,CI,cs.le,d⟩
  obtain ⟨C,CI,cs,d⟩ := core
  have nz : ∀ b ∈ Ioc s (s+M), b ≠ 0 := fun b h =>
    (Nat.zero_le s |>.trans_lt (mem_Ioc.mp h).1).ne'
  have src : ∀ a ∈ A, a ≠ 0 := fun a h => by have := (ha a h).1; omega
  obtain ⟨B,BI,d',bs⟩ := pay_remaining _ _ _ _ nz CI (full_supply_finset A M s ha)
    (prod_dvd_prod_of_subset T A (fun a => a) sub) d
  rw [product_omega _ _ (fun a h => src a (sub h)), product_omega _ _ src,
    ← sum_filter_add_sum_filter_not A Nat.Prime] at bs
  have ones : (∑ a ∈ A.filter Nat.Prime, a.primeFactorsList.length) =
      (A.filter Nat.Prime).card := by
    calc
      _ = ∑ _ ∈ A.filter Nat.Prime, 1 := sum_congr rfl (fun a h =>
        ArithmeticFunction.cardFactors_apply_prime (mem_filter.mp h).2)
      _ = _ := by simp
  rw [ones] at bs
  exact ⟨B,BI,by unfold T at *; omega,d'⟩

/-- A flexible saving. With at least t prime rows we use their full
saving. Otherwise at least (2h)² rows have prime pairs. -/
theorem omega_saving (A : Finset ℕ) (M s h t : ℕ)
    (ha : ∀ a ∈ A, 2 ≤ a ∧ a ≤ M) (fit : (2*h)^2 + t ≤ A.card + 1)
    (budget : (∑ a ∈ A, a.primeFactorsList.length) + t ≤ 2*A.card + h) :
    ∃ B ⊆ Ioc s (s+M), B.card + t ≤ 2*A.card ∧
      (∏ a ∈ A, a) ∣ ∏ b ∈ B, b := by
  by_cases many : t ≤ (A.filter Nat.Prime).card
  · obtain ⟨B,bi,bs,d⟩ := prime_row_saving A M s ha
    exact ⟨B,bi,by omega,d⟩
  let T := A.filter (fun a => ¬ a.Prime)
  have size : (A.filter Nat.Prime).card + T.card = A.card :=
    card_filter_add_card_filter_not _
  have src : A ⊆ Ioc 0 M := by
    intro a h
    have := ha a h
    exact mem_Ioc.mpr ⟨by omega,this.2⟩
  have hp : ∀ a ∈ T, ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p*q ∣ a :=
    fun a h => pair_of_composite (ha a (mem_filter.mp h).1).1 (mem_filter.mp h).2
  obtain ⟨B,bi,bs,d⟩ := pair_saving_dvd A T M s h src (filter_subset _ _) hp (by omega)
  exact ⟨B,bi,by omega,d⟩

/-- The least natural t for which n ≤ 64t², for positive n. -/
def sqrtSaving (n : ℕ) : ℕ := (Nat.sqrt (n-1) + 8) / 8

theorem sqrtSaving_spec (n : ℕ) (hn : 0 < n) (t : ℕ) :
    sqrtSaving n ≤ t ↔ n ≤ 64*t^2 := by
  rw [show 64*t^2 = (8*t)^2 by ring]
  have ht : n ≤ (8*t)^2 ↔ n-1 < (8*t)^2 := by omega
  rw [ht,← Nat.sqrt_lt']
  unfold sqrtSaving
  omega

/-- All positive lengths. The admissible total multiplicity exceeds
twice the number of source rows by the requested saving itself. -/
theorem omega_square_root (A : Finset ℕ) (M s : ℕ) (hn : 0 < A.card)
    (ha : ∀ a ∈ A, 2 ≤ a ∧ a ≤ M)
    (budget : (∑ a ∈ A, a.primeFactorsList.length) ≤ 2*A.card + sqrtSaving A.card) :
    ∃ B ⊆ Ioc s (s+M), B.card + sqrtSaving A.card ≤ 2*A.card ∧
      (∏ a ∈ A, a) ∣ ∏ b ∈ B, b := by
  let t := sqrtSaving A.card
  by_cases small : t ≤ 1
  · obtain ⟨B,bi,bs,d⟩ := strict_cover A M s hn ha
    exact ⟨B,bi,by change B.card + t ≤ _; omega,d⟩
  have hi : ¬ sqrtSaving A.card ≤ t-1 := by change ¬ t ≤ t-1; omega
  have lower := lt_of_not_ge (mt (sqrtSaving_spec A.card hn (t-1)).mpr hi)
  have fit : (2*(2*t))^2 + t ≤ A.card + 1 := by
    have h : 2 ≤ t := by omega
    obtain ⟨x,hx⟩ := Nat.exists_eq_add_of_le h
    rw [hx,show 2+x-1 = x+1 by omega] at lower
    rw [hx]
    nlinarith
  exact omega_saving A M s (2*t) t ha fit (by unfold t; omega)

#print axioms omega_square_root
end Erdos708.IntegralBound

/-! ## Root Range -/

/-!
The square-root saving on a union of regimes. The complement is stated
explicitly so that restricted estimates cannot be read as a global bound.
-/
namespace Erdos708.IntegralBound
open Finset Filter

def totalOmega (A : Finset ℕ) := ∑ a ∈ A, a.primeFactorsList.length

def SemiprimeSource (A : Finset ℕ) :=
  ∀ a ∈ A, ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ a = p*q

theorem totalOmega_semiprime (A : Finset ℕ) (ha : SemiprimeSource A) :
    totalOmega A = 2*A.card := by
  have row (a : ℕ) (h : a ∈ A) : a.primeFactorsList.length = 2 := by
    obtain ⟨p,q,hp,hq,rfl⟩ := ha a h
    rw [mul_omega hp.ne_zero hq.ne_zero,
      show p.primeFactorsList.length = 1 from ArithmeticFunction.cardFactors_apply_prime hp,
      show q.primeFactorsList.length = 1 from ArithmeticFunction.cardFactors_apply_prime hq]
  unfold totalOmega
  rw [sum_congr rfl row]
  simp [Nat.mul_comm]

theorem sqrtSaving_le_wide (n : ℕ) (hn : 0 < n) :
    sqrtSaving n ≤ (n.sqrt+3)/4 := by
  have h := Nat.sqrt_le_sqrt (Nat.sub_le n 1)
  have k : 1 ≤ n.sqrt := Nat.le_sqrt.mpr hn
  unfold sqrtSaving
  omega

theorem sqrtSaving_ge_requested (n : ℕ) (hn : 65 ≤ n) :
    requestedSaving n ≤ sqrtSaving n := by
  have hi := Nat.lt_succ_sqrt (n-1)
  have h : n.sqrt ≤ (n-1).sqrt+1 := by
    have t := Nat.sqrt_le n
    simp only [Nat.succ_eq_add_one] at hi
    by_contra! f
    have z := Nat.mul_self_lt_mul_self f
    omega
  have lo : 8 ≤ (n-1).sqrt := Nat.le_sqrt.mpr (by omega)
  unfold requestedSaving sqrtSaving
  omega

/-- Four sufficient conditions. All four allow arbitrary positive shifts. -/
def KnownRange (A : Finset ℕ) (M : ℕ) : Prop :=
  (2*A.card)^5 ≤ M ∨ totalOmega A ≤ 2*A.card + sqrtSaving A.card ∨
  sqrtSaving A.card ≤ (A.filter Nat.Prime).card ∨
  M + sqrtSaving A.card ≤ 2*A.card

theorem sqrt_range (A : Finset ℕ) (M s : ℕ) (hn : 0 < A.card)
    (bound : ∀ a ∈ A, 2 ≤ a ∧ a ≤ M) (h : KnownRange A M) :
    ∃ B ⊆ Ioc s (s+M), B.card + sqrtSaving A.card ≤ 2*A.card ∧
      (∏ a ∈ A, a) ∣ ∏ b ∈ B, b := by
  rcases h with hw|ho|hp|hm
  · obtain ⟨B,sub,card,dvd⟩ := sqrt_wide M s A hn bound hw
    exact ⟨B,sub,by have := sqrtSaving_le_wide A.card hn; omega,dvd⟩
  · exact omega_square_root A M s hn bound ho
  · obtain ⟨B,sub,card,dvd⟩ := prime_row_saving A M s bound
    exact ⟨B,sub,by omega,dvd⟩
  · exact ⟨_,Subset.rfl,by rw [Nat.card_Ioc]; omega,full_supply_finset A M s bound⟩

theorem tau_known (A : Finset ℕ) (M s : ℕ) (hn : 0 < A.card)
    (bound : ∀ a ∈ A, 2 ≤ a ∧ a ≤ M) (h : KnownRange A M) :
    tau A M s + sqrtSaving A.card ≤ 2*A.card := by
  obtain ⟨B,hB,sz,div⟩ := sqrt_range A M s hn bound h
  have := Nat.sInf_le (s := coverSizes A M s) (m := B.card) ⟨B,hB,rfl,div⟩
  unfold tau
  omega

theorem requested_known (A : Finset ℕ) (M s : ℕ) (hn : 65 ≤ A.card)
    (bound : ∀ a ∈ A, 2 ≤ a ∧ a ≤ M) (h : KnownRange A M) :
    tau A M s + requestedSaving A.card ≤ 2*A.card :=
  le_trans (Nat.add_le_add_left (sqrtSaving_ge_requested _ hn) _)
    (tau_known A M s (by omega) bound h)

#print axioms sqrt_range
#print axioms requested_known
end Erdos708.IntegralBound

/-! ## SPGraph -/

namespace Erdos708.IntegralBound
open Finset

/-- Edges are indexed by their products. They are ordered with the smaller prime first. -/
structure SPGraph where
  A : Finset ℕ
  M : ℕ
  s : ℕ
  p : ℕ → ℕ
  q : ℕ → ℕ
  f : ℕ → ℕ
  P : ∀ a ∈ A, (p a).Prime
  Q : ∀ a ∈ A, (q a).Prime
  ord : ∀ a ∈ A, p a ≤ q a
  row : ∀ a ∈ A, a = p a * q a
  bound : ∀ a ∈ A, 2 ≤ a ∧ a ≤ M
  site : ∀ a ∈ A, f a ∈ Ioc s (s+M)
  fit : ∀ a ∈ A, a ∣ f a

namespace SPGraph
variable (G : SPGraph)
def sites := G.A.image G.f
def rows (x : ℕ) := G.A.filter (fun a => G.f a = x)
def labels (x : ℕ) := (G.rows x).image G.p ∪ (G.rows x).image G.q
def primes := G.A.image G.p ∪ G.A.image G.q
def demand (p : ℕ) := (∏ a ∈ G.A, a).factorization p
def used (p : ℕ) := (G.sites.filter (fun x => p ∈ G.labels x)).card
def S := ∑ x ∈ G.sites, ((G.labels x).card - 1)
def T := G.primes.filter (fun p => p^2 ∈ G.A ∨
  (p^2 ≤ G.M ∧ G.used p + 2 ≤ G.demand p))

end SPGraph
end Erdos708.IntegralBound

/-! ## SPFacts -/

/-! Prime occurrences in a graph of semiprime products. -/
namespace Erdos708.IntegralBound.SPGraph
open Finset
variable (G : SPGraph) {x p : ℕ}

theorem site_mem (h : x ∈ G.sites) : x ∈ Ioc G.s (G.s+G.M) := by
  obtain ⟨a,ha,rfl⟩ := mem_image.mp h
  exact G.site a ha

theorem labels_nonempty (h : x ∈ G.sites) : (G.labels x).Nonempty := by
  obtain ⟨a,ha,rfl⟩ := mem_image.mp h
  have hr : a ∈ G.rows (G.f a) := mem_filter.mpr ⟨ha,rfl⟩
  exact ⟨G.p a,mem_union_left _ (mem_image_of_mem _ hr)⟩

theorem mem_prime (h : p ∈ G.primes) : p.Prime := by
  rcases mem_union.mp h with h | h
  · obtain ⟨a,ha,rfl⟩ := mem_image.mp h
    exact G.P a ha
  · obtain ⟨a,ha,rfl⟩ := mem_image.mp h
    exact G.Q a ha

theorem label_mem (h : p ∈ G.labels x) : p ∈ G.primes :=
  union_subset_union (image_mono G.p (filter_subset _ _)) (image_mono G.q (filter_subset _ _)) h

theorem label_prime (h : p ∈ G.labels x) : p.Prime := G.mem_prime (G.label_mem h)

theorem label_row (h : p ∈ G.labels x) : ∃ a ∈ G.A, G.f a = x ∧ p ∣ a := by
  rcases mem_union.mp h with h | h
  · obtain ⟨a,ha,rfl⟩ := mem_image.mp h
    obtain ⟨ha,eq⟩ := mem_filter.mp ha
    exact ⟨a,ha,eq,(dvd_mul_right _ _).trans (dvd_of_eq (G.row a ha).symm)⟩
  · obtain ⟨a,ha,rfl⟩ := mem_image.mp h
    obtain ⟨ha,eq⟩ := mem_filter.mp ha
    exact ⟨a,ha,eq,(dvd_mul_left _ _).trans (dvd_of_eq (G.row a ha).symm)⟩

theorem label_dvd (h : p ∈ G.labels x) : p ∣ x := by
  obtain ⟨a,ha,rfl,dvd⟩ := G.label_row h
  exact dvd.trans (G.fit a ha)

theorem used_image (hp : p.Prime) :
    G.sites.filter (fun x => p ∈ G.labels x) =
      (G.A.filter (fun a => p ∣ a)).image G.f := by
  ext y
  constructor
  · intro hy
    obtain ⟨a,ha,eq,dvd⟩ := G.label_row (mem_filter.mp hy).2
    exact mem_image.mpr ⟨a,mem_filter.mpr ⟨ha,dvd⟩,eq⟩
  · intro hy
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hy
    obtain ⟨ha,dvd⟩ := mem_filter.mp ha
    have hr : a ∈ G.rows (G.f a) := mem_filter.mpr ⟨ha,rfl⟩
    refine mem_filter.mpr ⟨mem_image_of_mem _ ha, ?_⟩
    rw [G.row a ha] at dvd
    rcases hp.dvd_mul.mp dvd with h | h
    · rw [(Nat.prime_dvd_prime_iff_eq hp (G.P a ha)).mp h]
      exact mem_union_left _ (mem_image_of_mem _ hr)
    · rw [(Nat.prime_dvd_prime_iff_eq hp (G.Q a ha)).mp h]
      exact mem_union_right _ (mem_image_of_mem _ hr)

theorem demand_sum (p : ℕ) : G.demand p = ∑ a ∈ G.A, a.factorization p :=
  Nat.factorization_prod_apply fun a ha => by have := (G.bound a ha).1; omega

private theorem used_upper (hp : p.Prime) :
    G.used p ≤ ∑ a ∈ G.A, if p ∣ a then 1 else 0 := by
  rw [used, G.used_image hp, Finset.sum_boole, Nat.cast_id]
  exact card_image_le

private theorem row_bound (hp : p.Prime) (a : ℕ) (ha : a ∈ G.A) :
    (if p ∣ a then 1 else 0) ≤ a.factorization p := by
  split
  · next h => exact hp.factorization_pos_of_dvd (by have := (G.bound a ha).1; omega) h
  · exact Nat.zero_le _

theorem used_le (p : ℕ) : G.used p ≤ G.demand p := by
  by_cases hp : p.Prime
  · rw [G.demand_sum]
    exact (G.used_upper hp).trans (sum_le_sum (G.row_bound hp))
  · have empty : G.sites.filter (fun x => p ∈ G.labels x) = ∅ :=
      eq_empty_of_forall_notMem fun _ hx => hp (G.label_prime (mem_filter.mp hx).2)
    simp [used,empty]

theorem loop_used_lt (hp : p ∈ G.primes) (h : p^2 ∈ G.A) : G.used p < G.demand p := by
  have pr := G.mem_prime hp
  rw [G.demand_sum]
  refine (G.used_upper pr).trans_lt (sum_lt_sum (G.row_bound pr) ⟨p^2,h,?_⟩)
  rw [pr.factorization_pow, Finsupp.single_eq_same]
  split <;> decide

theorem sum_used : ∑ p ∈ G.primes, G.used p = G.S + G.sites.card := by
  have one (p : ℕ) : G.used p = ∑ x ∈ G.sites, if p ∈ G.labels x then 1 else 0 := by
    simp [used, Finset.sum_boole]
  rw [sum_congr rfl (fun p _ => one p), sum_comm]
  have site (x : ℕ) (hx : x ∈ G.sites) :
      (∑ p ∈ G.primes, if p ∈ G.labels x then 1 else 0) = (G.labels x).card - 1 + 1 := by
    have eq : G.primes.filter (fun p => p ∈ G.labels x) = G.labels x := by
      ext p
      exact mem_filter.trans ⟨And.right,fun h => ⟨G.label_mem h,h⟩⟩
    rw [Finset.sum_boole, Nat.cast_id, eq, Nat.sub_add_cancel (card_pos.mpr (G.labels_nonempty hx))]
  rw [sum_congr rfl site,sum_add_distrib]
  simp [S]

#print axioms loop_used_lt
#print axioms sum_used
end Erdos708.IntegralBound.SPGraph

/-! ## SPSelect -/

/-! Counting the prime occurrences already covered by a semiprime graph.
Each chosen square supplies one extra unit at an old site or two at a new
site. Several squares may use the same new site. -/
namespace Erdos708.IntegralBound.SPGraph
open Finset

private theorem supply (B L : Finset ℕ) (p : ℕ) (hp : p.Prime)
    (pos : ∀ b ∈ B, b ≠ 0) (sub : L ⊆ B) (dvd : ∀ b ∈ L, p ∣ b) :
    L.card ≤ ∑ b ∈ B, b.factorization p := by
  calc
    _ = ∑ _ ∈ L, (1:ℕ) := by simp
    _ ≤ ∑ b ∈ L, b.factorization p := by
      apply sum_le_sum
      intro b hb
      exact (hp.pow_dvd_iff_le_factorization (pos b (sub hb))).mp (by simpa using dvd b hb)
    _ ≤ _ := sum_le_sum_of_subset sub

private theorem supply_square (B L : Finset ℕ) (p x : ℕ) (hp : p.Prime)
    (pos : ∀ b ∈ B, b ≠ 0) (sub : L ⊆ B) (dvd : ∀ b ∈ L, p ∣ b)
    (hx : x ∈ B) (sq : p^2 ∣ x) :
    L.card + 1 + (if x ∉ L then 1 else 0) ≤ ∑ b ∈ B, b.factorization p := by
  have extra : 2 ≤ x.factorization p := (hp.pow_dvd_iff_le_factorization (pos x hx)).mp sq
  have base := supply (B.erase x) (L.erase x) p hp
    (fun b hb => pos b (mem_of_mem_erase hb)) (erase_subset_erase _ sub)
    (fun b hb => dvd b (mem_of_mem_erase hb))
  rw [← sum_erase_add _ _ hx]
  by_cases h : x ∈ L
  · rw [card_erase_of_mem h] at base
    simp only [h,not_true_eq_false,if_false]
    omega
  · rw [erase_eq_of_notMem h] at base
    simp only [h,not_false_eq_true,if_true]
    omega

private theorem square_site (G : SPGraph) (p : ℕ) (hp : p ∈ G.T)
    (pri : p.Prime) (loop : p^2 ∈ G.A → G.used p < G.demand p) :
    ∃ x ∈ Ioc G.s (G.s+G.M), p^2 ∣ x ∧
      G.used p + 1 + (if x ∉ G.sites then 1 else 0) ≤ G.demand p := by
  rcases (mem_filter.mp hp).2 with h | ⟨le,hi⟩
  · have mem : G.f (p^2) ∈ G.sites := mem_image_of_mem _ h
    refine ⟨_,G.site _ h,G.fit _ h,?_⟩
    simp only [mem,not_true_eq_false,if_false,Nat.add_zero]
    exact loop h
  · have lo : 0 < p^2 := pow_pos pri.pos _
    refine ⟨p^2*(G.s/p^2+1),mem_Ioc.mpr ?_,Nat.dvd_mul_right _ _,?_⟩
    · rw [Nat.mul_comm]
      exact ⟨(Nat.div_lt_iff_lt_mul lo).mp (Nat.lt_succ_self _),
        by rw [Nat.add_mul,one_mul]; exact Nat.add_le_add (Nat.div_mul_le_self _ _) le⟩
    · split <;> omega

private theorem sum_members (P U : Finset ℕ) (sub : U ⊆ P) :
    (∑ p ∈ P, if p ∈ U then (1:ℕ) else 0) = U.card := by
  have eq : P.filter (fun p => p ∈ U) = U := by
    ext p
    exact mem_filter.trans (and_iff_right_of_imp (fun h => sub h))
  rw [sum_boole,eq,Nat.cast_id]

/-- Every active square adds at least one net prime occurrence to the
saving already obtained from the labels at the selected sites. -/
theorem select (G : SPGraph) :
    ∃ B ⊆ Ioc G.s (G.s+G.M), G.S + G.T.card + B.card ≤
      ∑ p ∈ G.primes, min (G.demand p) ((∏ i ∈ B, i).factorization p) := by
  have ht : G.T ⊆ G.primes := filter_subset _ _
  choose! x site sq ok using fun p (h : p ∈ G.T) =>
    square_site G p h (G.mem_prime (ht h)) (G.loop_used_lt (ht h))
  let U := G.T.filter (fun p => x p ∉ G.sites)
  have hu : U ⊆ G.T := filter_subset _ _
  let B := G.sites ∪ U.image x
  have sub : B ⊆ Ioc G.s (G.s+G.M) := by
    intro b hb
    rcases mem_union.mp hb with old | fresh
    · exact G.site_mem old
    obtain ⟨p,hp,rfl⟩ := mem_image.mp fresh
    exact site p (hu hp)
  have pos : ∀ b ∈ B, b ≠ 0 := fun b hb => (lt_of_le_of_lt (Nat.zero_le G.s)
    (mem_Ioc.mp (sub hb)).1).ne'
  have point (p : ℕ) (hp : p ∈ G.primes) :
      G.used p + (if p ∈ G.T then 1 else 0) + (if p ∈ U then 1 else 0) ≤
      min (G.demand p) ((∏ i ∈ B, i).factorization p) := by
    let L := G.sites.filter (fun b => p ∈ G.labels b)
    have inc : L ⊆ G.sites := filter_subset _ _
    have lb : L ⊆ B := fun b hb => mem_union_left _ (inc hb)
    have dv : ∀ b ∈ L, p ∣ b := fun b hb => G.label_dvd (mem_filter.mp hb).2
    have pr := G.mem_prime hp
    rw [Nat.factorization_prod_apply pos]
    by_cases h : p ∈ G.T
    · have new : p ∈ U ↔ x p ∉ G.sites := mem_filter.trans (and_iff_right h)
      have mem : x p ∈ B := by
        by_cases old : x p ∈ G.sites
        · exact mem_union_left _ old
        · exact mem_union_right _ (mem_image_of_mem _ (new.mpr old))
      rw [if_pos h,if_congr new rfl rfl]
      refine le_min (ok p h) (le_trans ?_ (supply_square B L p (x p) pr pos lb dv mem (sq p h)))
      apply Nat.add_le_add_left
      by_cases old : x p ∈ G.sites
      · rw [if_neg (not_not.mpr old)]
        exact Nat.zero_le _
      rw [if_pos old,if_pos (mt (@inc (x p)) old)]
    · rw [if_neg h,if_neg (mt (@hu p) h),Nat.add_zero]
      exact le_min (G.used_le p) (supply B L p pr pos lb dv)
  refine ⟨B,sub,le_trans ?_ (sum_le_sum point)⟩
  rw [sum_add_distrib,sum_add_distrib,G.sum_used,sum_members _ _ ht,sum_members _ _ (hu.trans ht)]
  have count : B.card ≤ G.sites.card + U.card :=
    (card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)
  omega

#print axioms select

end Erdos708.IntegralBound.SPGraph

/-! ## SPPay -/

/-! A selected set earns precisely the prime valuation credit of its product
intersected with the source product. The remaining factors are paid one
at a time, without spending that credit twice. -/
namespace Erdos708.IntegralBound.SPGraph
open Finset

private theorem min_credit (P : Finset ℕ) {D E : ℕ} (hd : D ≠ 0) (he : E ≠ 0) :
    (∑ p ∈ P, min (D.factorization p) (E.factorization p)) ≤
      (D.gcd E).primeFactorsList.length := by
  let val := (D.gcd E).factorization
  have eq (p : ℕ) : min (D.factorization p) (E.factorization p) = val p := by
    unfold val
    rw [Nat.factorization_gcd hd he]
    rfl
  rw [sum_congr rfl (fun p _ => eq p), ← ArithmeticFunction.cardFactors_apply,
    ArithmeticFunction.cardFactors_eq_sum_factorization]
  change ∑ p ∈ P, val p ≤ ∑ p ∈ val.support, val p
  calc
    _ ≤ ∑ p ∈ P ∪ val.support, val p := sum_le_sum_of_subset subset_union_left
    _ = _ := (sum_subset subset_union_right (fun p _ h => Finsupp.notMem_support_iff.mp h)).symm

theorem saving (G : SPGraph) : tau G.A G.M G.s + G.S + G.T.card ≤ 2*G.A.card := by
  obtain ⟨B,bi,credit⟩ := select G
  have src : SemiprimeSource G.A := fun a h =>
    ⟨G.p a,G.q a,G.P a h,G.Q a h,G.row a h⟩
  have nz : ∀ b ∈ Ioc G.s (G.s+G.M), b ≠ 0 := fun b h =>
    (Nat.zero_le G.s |>.trans_lt (mem_Ioc.mp h).1).ne'
  have pos : ∀ a ∈ G.A, a ≠ 0 := fun a h => by have := (G.bound a h).1; omega
  let D := ∏ a ∈ G.A, a
  let E := ∏ b ∈ B, b
  have hd : D ≠ 0 := prod_ne_zero_iff.mpr pos
  have he : E ≠ 0 := prod_ne_zero_iff.mpr (fun b h => nz b (bi h))
  have gain : G.S + G.T.card + B.card ≤ (D.gcd E).primeFactorsList.length :=
    credit.trans (min_credit G.primes hd he)
  obtain ⟨C,ci,pay,cost⟩ := pay_remaining D (D.gcd E) _ B nz bi
    (full_supply_finset G.A G.M G.s G.bound) (Nat.gcd_dvd_left D E) (Nat.gcd_dvd_right D E)
  have size : tau G.A G.M G.s ≤ C.card :=
    Nat.sInf_le (s := coverSizes G.A G.M G.s) ⟨C,ci,rfl,pay⟩
  have total : D.primeFactorsList.length = 2*G.A.card :=
    (product_omega G.A (fun a => a) pos).trans (totalOmega_semiprime G.A src)
  omega

#print axioms saving
end Erdos708.IntegralBound.SPGraph

/-! ## SPUnion -/

/-! Remove one label per occupied site. Each nonloop edge lost at that
site is determined by its other endpoint, regardless of orientation. -/
namespace Erdos708.IntegralBound.SPGraph
open Finset

theorem union_bound_strong (G : SPGraph) :
    ∃ U : Finset ℕ, U.card ≤ G.S ∧
      (G.A.filter (fun a => G.p a ≠ G.q a ∧ (G.p a ∉ U ∨ G.q a ∉ U))).card ≤ G.S := by
  let pick (x : ℕ) := (G.labels x).sup id
  let keep (x : ℕ) := (G.labels x).erase (pick x)
  let U := G.sites.biUnion keep
  let cost (x : ℕ) := (keep x).image (fun p => pick x * p)
  have budget : (∑ x ∈ G.sites, (keep x).card) ≤ G.S := by
    apply sum_le_sum
    intro x hx
    obtain ⟨a,ha,eq⟩ := mem_image.mp hx
    have ar : a ∈ G.rows x := mem_filter.mpr ⟨ha,eq⟩
    have ne : (G.labels x).Nonempty := ⟨G.p a,mem_union_left _ (mem_image_of_mem _ ar)⟩
    obtain ⟨p,hp,eqp⟩ := exists_mem_eq_sup _ ne id
    have picked : pick x ∈ G.labels x := (show pick x = p from eqp).symm ▸ hp
    exact (card_erase_of_mem picked).le
  refine ⟨U,card_biUnion_le.trans budget,?_⟩
  have sub : G.A.filter (fun a => G.p a ≠ G.q a ∧ (G.p a ∉ U ∨ G.q a ∉ U)) ⊆
      G.sites.biUnion cost := by
    intro a ha
    obtain ⟨ma,ne,miss⟩ := mem_filter.mp ha
    have site : G.f a ∈ G.sites := mem_image_of_mem _ ma
    have ar : a ∈ G.rows (G.f a) := mem_filter.mpr ⟨ma,rfl⟩
    have left : G.p a ∈ G.labels (G.f a) := mem_union_left _ (mem_image_of_mem _ ar)
    have right : G.q a ∈ G.labels (G.f a) := mem_union_right _ (mem_image_of_mem _ ar)
    have outside (p : ℕ) (hp : p ∈ G.labels (G.f a)) (out : p ∉ U) : p = pick (G.f a) := by
      by_contra h
      exact out (mem_biUnion.mpr ⟨_,site,mem_erase.mpr ⟨h,hp⟩⟩)
    refine mem_biUnion.mpr ⟨_,site,mem_image.mpr ?_⟩
    rcases miss with h | h
    · have eq := outside _ left h
      exact ⟨G.q a,mem_erase.mpr ⟨eq ▸ ne.symm,right⟩,by rw [← eq,← G.row a ma]⟩
    · have eq := outside _ right h
      exact ⟨G.p a,mem_erase.mpr ⟨eq ▸ ne,left⟩,by rw [← eq,mul_comm,← G.row a ma]⟩
  calc
    _ ≤ (G.sites.biUnion cost).card := card_le_card sub
    _ ≤ ∑ x ∈ G.sites, (cost x).card := card_biUnion_le
    _ ≤ ∑ x ∈ G.sites, (keep x).card := sum_le_sum (fun _ _ => card_image_le)
    _ ≤ G.S := budget

theorem union_bound (G : SPGraph) :
    ∃ U : Finset ℕ, U.card ≤ G.S ∧
      (G.A.filter (fun a => G.p a ≠ G.q a ∧ (G.p a ∉ U ∨ G.q a ∉ U))).card ≤ 2*G.S := by
  obtain ⟨U,hu,h⟩ := G.union_bound_strong
  exact ⟨U,hu,by omega⟩

#print axioms union_bound_strong
end Erdos708.IntegralBound.SPGraph

/-! ## SPBad -/

/-! Edges with an unmarked smaller prime are bounded by the savings
from taking several distinct labels at a single site. -/
namespace Erdos708.IntegralBound.SPGraph
open Finset

variable (G : SPGraph)

private theorem first_count (B : Finset ℕ) (sub : B ⊆ G.A) (p : ℕ) :
    (B.filter (fun a => G.p a = p)).card ≤ G.demand p := by
  have nz : ∀ a ∈ G.A, a ≠ 0 := fun a ha => by have := (G.bound a ha).1; omega
  unfold demand
  rw [Nat.factorization_prod_apply nz,card_filter]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg sub
    (f := fun a => a.factorization p) (fun _ _ _ => Nat.zero_le _))
  apply sum_le_sum
  intro a ha
  split
  · next eq =>
    subst p
    apply ((G.P a (sub ha)).pow_dvd_iff_le_factorization (nz a (sub ha))).mp
    rw [pow_one]
    exact ⟨G.q a, G.row a (sub ha)⟩
  · exact Nat.zero_le _

private theorem only_label {p x : ℕ} (h : p ∈ G.labels x)
    (lo : (G.labels x).card ≤ 1) : p^2 ∈ G.A := by
  have row (a : ℕ) (ha : a ∈ G.rows x) : p^2 ∈ G.A := by
    have hp : G.p a = p := card_le_one.mp lo _ (mem_union_left _ (mem_image_of_mem _ ha)) _ h
    have hq : G.q a = p := card_le_one.mp lo _ (mem_union_right _ (mem_image_of_mem _ ha)) _ h
    have aa := (mem_filter.mp ha).1
    have eq := G.row a aa
    rw [hp,hq,← pow_two] at eq
    exact eq ▸ aa
  rcases mem_union.mp h with mem|mem
  · obtain ⟨a,ha,_⟩ := mem_image.mp mem
    exact row a ha
  · obtain ⟨a,ha,_⟩ := mem_image.mp mem
    exact row a ha

private theorem use_many (K : Finset ℕ) (no : ∀ p ∈ K, p^2 ∉ G.A) :
    (∑ p ∈ K, G.used p) ≤ 2 * G.S := by
  simp only [used,card_filter]
  rw [sum_comm,S,mul_sum]
  apply sum_le_sum
  intro x _
  rw [← card_filter]
  by_cases one : (G.labels x).card ≤ 1
  · have emp : K.filter (fun p => p ∈ G.labels x) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro p hp
      obtain ⟨pk,px⟩ := mem_filter.mp hp
      exact no p pk (G.only_label px one)
    rw [emp,card_empty]
    exact Nat.zero_le _
  · have sub : K.filter (fun p => p ∈ G.labels x) ⊆ G.labels x :=
      fun _ hp => (mem_filter.mp hp).2
    have := card_le_card sub
    omega


theorem bad_card :
    (G.A.filter (fun a => G.p a ≠ G.q a ∧ G.p a ∉ G.T)).card ≤ 4 * G.S := by
  let B := G.A.filter (fun a => G.p a ≠ G.q a ∧ G.p a ∉ G.T)
  let K := B.image G.p
  have unmarked (p : ℕ) (hp : p ∈ K) : p^2 ∉ G.A ∧ G.demand p ≤ 2 * G.used p := by
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hp
    obtain ⟨aa,_,miss⟩ := mem_filter.mp ha
    have prime : G.p a ∈ G.primes := mem_union_left _ (mem_image_of_mem _ aa)
    have sq : (G.p a)^2 ≤ G.M := by
      rw [pow_two]
      apply le_trans (Nat.mul_le_mul_left _ (G.ord a aa))
      rw [← G.row a aa]
      exact (G.bound a aa).2
    have pos : 0 < G.used (G.p a) := by
      have row : a ∈ G.rows (G.f a) := mem_filter.mpr ⟨aa,rfl⟩
      exact card_pos.mpr ⟨G.f a, mem_filter.mpr ⟨mem_image_of_mem _ aa,
        mem_union_left _ (mem_image_of_mem _ row)⟩⟩
    refine ⟨fun h => miss (mem_filter.mpr ⟨prime,.inl h⟩),?_⟩
    by_contra! high
    exact miss (mem_filter.mpr ⟨prime,.inr ⟨sq,by omega⟩⟩)
  have fiber : Set.MapsTo G.p (B : Set ℕ) (K : Set ℕ) :=
    fun _ ha => mem_image_of_mem _ ha
  calc
    B.card = ∑ p ∈ K, (B.filter (fun a => G.p a = p)).card :=
      card_eq_sum_card_fiberwise fiber
    _ ≤ ∑ p ∈ K, 2 * G.used p := sum_le_sum fun p hp =>
      (G.first_count B (filter_subset _ _) p).trans (unmarked p hp).2
    _ = 2 * ∑ p ∈ K, G.used p := (mul_sum _ _ _).symm
    _ ≤ 4 * G.S := by
      have := G.use_many K (fun p hp => (unmarked p hp).1)
      omega

#print axioms bad_card
end Erdos708.IntegralBound.SPGraph

/-! ## SPCount -/

/-! Count each surviving edge in both orientations, and charge each loop to T. -/
namespace Erdos708.IntegralBound.SPGraph
open Finset

private theorem oriented_count (a b m : ℕ) (h : 2*m + a*a ≤ (a+b)*(a+b)) :
    6*m ≤ (a+b+b)^2 := by
  zify at h ⊢
  nlinarith [sq_nonneg ((a:ℤ)-b)]

private theorem retained (G : SPGraph) (U C : Finset ℕ)
    (ok : ∀ a ∈ C, a ∈ G.A ∧ G.p a ≠ G.q a ∧ G.p a ∈ U ∧ G.q a ∈ U ∧ G.p a ∈ G.T) :
    6*C.card ≤ (U.card + G.T.card)^2 := by
  let up (a : ℕ) := (G.p a, G.q a)
  let down (a : ℕ) := (G.q a, G.p a)
  have inj : Set.InjOn up ↑C := by
    intro a ha b hb e
    exact (G.row a (ok a ha).1).trans
      ((congrArg (fun w : ℕ × ℕ => w.1 * w.2) e).trans (G.row b (ok b hb).1).symm)
  have inj' : Set.InjOn down ↑C := by
    intro a ha b hb e
    exact inj ha hb (congrArg Prod.swap e)
  have sep : Disjoint (C.image up) (C.image down) := by
    rw [disjoint_left]
    intro w hw hw'
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hw
    obtain ⟨b,hb,e⟩ := mem_image.mp hw'
    have al := lt_of_le_of_ne (G.ord a (ok a ha).1) (ok a ha).2.1
    have bl := G.ord b (ok b hb).1
    have h : G.q b = G.p a ∧ G.p b = G.q a := Prod.mk.inj e
    omega
  let D := U \ G.T
  have incl : C.image up ∪ C.image down ⊆ (U ×ˢ U) \ (D ×ˢ D) := by
    intro x hx
    rcases mem_union.mp hx with hs | hs
    · obtain ⟨a,ha,rfl⟩ := mem_image.mp hs
      obtain ⟨_,_,p,q,t⟩ := ok a ha
      exact mem_sdiff.mpr ⟨mem_product.mpr ⟨p,q⟩,fun f =>
        (mem_sdiff.mp (mem_product.mp f).1).2 t⟩
    · obtain ⟨a,ha,rfl⟩ := mem_image.mp hs
      obtain ⟨_,_,p,q,t⟩ := ok a ha
      exact mem_sdiff.mpr ⟨mem_product.mpr ⟨q,p⟩,fun f =>
        (mem_sdiff.mp (mem_product.mp f).2).2 t⟩
  have ds : D ⊆ U := sdiff_subset
  have ct := (Nat.add_le_add_right (card_le_card incl) (D ×ˢ D).card).trans_eq
    (card_sdiff_add_card_eq_card (product_subset_product ds ds))
  rw [card_union_of_disjoint sep,card_image_of_injOn inj,card_image_of_injOn inj',
    card_product,card_product,← two_mul] at ct
  have split : D.card + (U ∩ G.T).card = U.card := card_sdiff_add_card_inter _ _
  have it : (U ∩ G.T).card ≤ G.T.card := card_le_card inter_subset_right
  have res := oriented_count D.card (U ∩ G.T).card C.card (by rwa [split])
  rw [split] at res
  exact res.trans (Nat.pow_le_pow_left (Nat.add_le_add_left it _) _)

private theorem loop_count (G : SPGraph) :
    (G.A.filter (fun a => G.p a = G.q a)).card ≤ G.T.card := by
  have loop (a : ℕ) (ha : a ∈ G.A.filter (fun a => G.p a = G.q a)) :
      G.p a ∈ G.T ∧ a = G.p a ^ 2 := by
    obtain ⟨mem,e⟩ := mem_filter.mp ha
    have sq : a = G.p a ^ 2 := (G.row a mem).trans (by rw [pow_two,e])
    exact ⟨mem_filter.mpr ⟨mem_union.mpr (.inl (mem_image_of_mem G.p mem)),
      Or.inl (sq ▸ mem)⟩,sq⟩
  exact card_le_card_of_injOn G.p (fun a h => (loop a h).1)
    (fun a ha b hb e => (loop a ha).2.trans
      ((congrArg (fun x : ℕ => x^2) e).trans (loop b hb).2.symm))

theorem count_edges (G : SPGraph) :
    6*G.A.card ≤ (G.S + G.T.card)^2 + 30*(G.S+G.T.card) := by
  obtain ⟨U,small,lost⟩ := G.union_bound_strong
  let L := G.A.filter (fun a => G.p a = G.q a)
  let X := G.A.filter (fun a => G.p a ≠ G.q a ∧ (G.p a ∉ U ∨ G.q a ∉ U))
  let Y := G.A.filter (fun a => G.p a ≠ G.q a ∧ G.p a ∉ G.T)
  let C := G.A.filter (fun a => G.p a ≠ G.q a ∧ G.p a ∈ U ∧ G.q a ∈ U ∧ G.p a ∈ G.T)
  have hL : L.card ≤ G.T.card := loop_count G
  have hX : X.card ≤ G.S := lost
  have hY : Y.card ≤ 4*G.S := G.bad_card
  have hC : 6*C.card ≤ (G.S + G.T.card)^2 :=
    (retained G U C (fun _ h => mem_filter.mp h)).trans
      (Nat.pow_le_pow_left (Nat.add_le_add_right small _) _)
  have sub : G.A ⊆ L ∪ X ∪ Y ∪ C := by
    intro a ha
    simp only [mem_union,L,X,Y,C,mem_filter,ha,true_and]
    tauto
  have h := card_le_card sub
  have hx := card_union_le L X
  have hy := card_union_le (L ∪ X) Y
  have hc := card_union_le (L ∪ X ∪ Y) C
  omega

#print axioms count_edges
end Erdos708.IntegralBound.SPGraph

/-! ## Scoped Law -/

/-! A scoped extremum always uses M = max A and arbitrary positive shifts.
The hypotheses of the general theorem identify exactly where the two
sides of the asymptotic come from. -/
namespace Erdos708.IntegralBound
open Finset Asymptotics Filter Real

def valuesOn (P : Finset ℕ → ℕ → Prop) (n : ℕ) : Set ℕ :=
  {k | ∃ (A : Finset ℕ) (M s : ℕ), A.card = n ∧ M ∈ A ∧
    (∀ a ∈ A, 2 ≤ a ∧ a ≤ M) ∧ P A M ∧ tau A M s = k}

noncomputable def gOn (P : Finset ℕ → ℕ → Prop) (n : ℕ) := sSup (valuesOn P n)

def WideClass (A : Finset ℕ) (M : ℕ) := (2*A.card)^5 ≤ M
def OmegaClass (A : Finset ℕ) (_ : ℕ) := totalOmega A ≤ 2*A.card + sqrtSaving A.card
def PairClass (A : Finset ℕ) (_ : ℕ) := SemiprimeSource A

def ContainsExamples (P : Finset ℕ → ℕ → Prop) :=
  ∀ A M, WideClass A M → PairClass A M → P A M

theorem bounds_on (P : Finset ℕ → ℕ → Prop)
    (inRange : ∀ A M, P A M → KnownRange A M) (ex : ContainsExamples P)
    (n : ℕ) (hn : 0 < n) :
    2*(n:ℝ) - √(6*(n:ℝ)) + 1/2 < (gOn P n:ℝ) ∧
      gOn P n + sqrtSaving n ≤ 2*n := by
  have ht : sqrtSaving n ≤ 2*n := by
    rw [sqrtSaving_spec n hn]
    nlinarith
  have hu : 2*n - sqrtSaving n ∈ upperBounds (valuesOn P n) := by
    rintro k ⟨A,M,s,c,_,b,h,rfl⟩
    have := tau_known A M s (by omega) b (inRange A M h)
    change tau A M s ≤ 2*n - sqrtSaving n
    rw [c] at this
    omega
  have hsize : gOn P n ≤ 2*n - sqrtSaving n := csSup_le' hu
  let d := 2*n - gOn P n
  have small : d*(d+1) < 6*n := by
    by_contra! bad
    obtain ⟨A,M,s,c,m,b,w,p,h⟩ := large_band_witness n d ((2*n)^5) hn bad
    have valid : P A M := ex A M (by unfold WideClass; rwa [c]) p
    have lower : tau A M s ≤ gOn P n :=
      le_csSup (s := valuesOn P n) ⟨_,hu⟩ ⟨A,M,s,c,m,b,valid,rfl⟩
    unfold d at h
    omega
  have sc : (d:ℝ)*((d:ℝ)+1) + 1 ≤ 6*(n:ℝ) := by
    exact_mod_cast (show d*(d+1)+1 ≤ 6*n from small)
  have sr : (d:ℝ)+1/2 < √(6*(n:ℝ)) := (Real.lt_sqrt (by positivity)).mpr (by nlinarith)
  have dd : (d:ℝ) = 2*(n:ℝ) - (gOn P n:ℝ) := by
    rw [show d = 2*n - gOn P n from rfl, Nat.cast_sub (by omega)]
    push_cast
    rfl
  exact ⟨by linarith, by omega⟩

def SquareRootLawOn (P : Finset ℕ → ℕ → Prop) : Prop :=
  (fun n : ℕ => 2*(n:ℝ) - (gOn P n:ℝ)) =Θ[atTop] (fun n => √(n:ℝ))

theorem squareRootLaw_on (P : Finset ℕ → ℕ → Prop)
    (inRange : ∀ A M, P A M → KnownRange A M) (ex : ContainsExamples P) :
    SquareRootLawOn P := by
  have two (n : ℕ) (hn : 0 < n) :
      √(n:ℝ) ≤ 8 * ‖2*(n:ℝ) - (gOn P n:ℝ)‖ ∧
      ‖2*(n:ℝ) - (gOn P n:ℝ)‖ ≤ √6 * √(n:ℝ) := by
    obtain ⟨lo,hi⟩ := bounds_on P inRange ex n hn
    have cost : (gOn P n:ℝ) + sqrtSaving n ≤ 2*(n:ℝ) := by exact_mod_cast hi
    have h : (n:ℝ) ≤ 64*(sqrtSaving n:ℝ)^2 :=
      by exact_mod_cast (sqrtSaving_spec _ hn _).mp (le_refl (sqrtSaving n))
    have root : √(n:ℝ) ≤ 8*(sqrtSaving n:ℝ) :=
      Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
    rw [Real.norm_of_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) (sqrtSaving n)] :
      0 ≤ 2*(n:ℝ) - (gOn P n:ℝ)), ← Real.sqrt_mul (by norm_num)]
    constructor <;> linarith
  constructor
  · apply IsBigO.of_bound √6
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [Real.norm_of_nonneg (sqrt_nonneg _)]
    exact (two n hn).2
  · apply IsBigO.of_bound 8
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [Real.norm_of_nonneg (sqrt_nonneg _)]
    exact (two n hn).1

theorem pair_in_omega (A : Finset ℕ) (M : ℕ) (h : PairClass A M) : OmegaClass A M := by
  unfold OmegaClass
  rw [totalOmega_semiprime A h]
  omega

theorem squareRootLaw_semiprimes : SquareRootLawOn PairClass :=
  squareRootLaw_on _ (fun A M h => Or.inr (Or.inl (pair_in_omega A M h))) (fun _ _ _ h => h)

theorem squareRootLaw_omega : SquareRootLawOn OmegaClass :=
  squareRootLaw_on _ (fun _ _ h => Or.inr (Or.inl h)) (fun A M _ h => pair_in_omega A M h)

theorem squareRootLaw_wide : SquareRootLawOn WideClass :=
  squareRootLaw_on _ (fun _ _ h => Or.inl h) (fun _ _ h _ => h)

theorem squareRootLaw_known : SquareRootLawOn KnownRange :=
  squareRootLaw_on _ (fun _ _ h => h) (fun _ _ h _ => Or.inl h)

theorem known_bounds (n : ℕ) (hn : 0 < n) :
    2*(n:ℝ) - √(6*(n:ℝ)) + 1/2 < (gOn KnownRange n:ℝ) ∧
      gOn KnownRange n + sqrtSaving n ≤ 2*n :=
  bounds_on _ (fun _ _ h => h) (fun _ _ h _ => Or.inl h) n hn

#print axioms known_bounds
#print axioms squareRootLaw_known
#print axioms squareRootLaw_wide
#print axioms squareRootLaw_omega
#print axioms squareRootLaw_semiprimes
end Erdos708.IntegralBound

/-! ## SPResult -/

/-! The sharp second term for semiprimes. The upper argument formalizes
the counting proof in foundations/semiprimes/second-order.md. -/
namespace Erdos708.IntegralBound
open Finset Real Asymptotics Filter

theorem spgraph_exists (A : Finset ℕ) (M s : ℕ) (h : SemiprimeSource A)
    (b : ∀ a ∈ A, 2 ≤ a ∧ a ≤ M) :
    ∃ G : SPGraph, G.A = A ∧ G.M = M ∧ G.s = s := by
  have pair (a : ℕ) (ha : a ∈ A) :
      ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ a = p*q := by
    obtain ⟨p,q,hp,hq,e⟩ := h a ha
    rcases le_total p q with l|l
    · exact ⟨p,q,hp,hq,l,e⟩
    · exact ⟨q,p,hq,hp,l,e.trans (Nat.mul_comm _ _)⟩
  choose! p q hp hq ord row using pair
  let f := fun a : ℕ => s/a*a + a
  have site (a : ℕ) (ha : a ∈ A) : f a ∈ Ioc s (s+M) := by
    have := b a ha
    have e := Nat.mod_add_div s a
    rw [Nat.mul_comm a] at e
    have := Nat.mod_lt s (by omega : 0 < a)
    rw [mem_Ioc]
    unfold f
    omega
  exact ⟨⟨A,M,s,p,q,f,hp,hq,ord,row,b,site,fun _ _ =>
    dvd_add (Nat.dvd_mul_left _ _) (dvd_refl _)⟩,rfl,rfl,rfl⟩

theorem tau_semiprime_upper (A : Finset ℕ) (M s : ℕ) (h : SemiprimeSource A)
    (b : ∀ a ∈ A, 2 ≤ a ∧ a ≤ M) :
    (tau A M s:ℝ) + √(6*(A.card:ℝ)+225) ≤ 2*(A.card:ℝ)+15 := by
  obtain ⟨G,rfl,rfl,rfl⟩ := spgraph_exists A M s h b
  let u := G.S + G.T.card
  have cg : 6 * G.A.card ≤ u^2 + 30*u := G.count_edges
  have sv : tau G.A G.M G.s + u ≤ 2*G.A.card := by
    unfold u
    have := G.saving
    omega
  have c : 6*(G.A.card:ℝ) ≤ (u:ℝ)^2+30*(u:ℝ) := by exact_mod_cast cg
  have d : (tau G.A G.M G.s:ℝ) + u ≤ 2*(G.A.card:ℝ) := by exact_mod_cast sv
  have r : √(6*(G.A.card:ℝ)+225) ≤ (u:ℝ)+15 :=
    Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith⟩
  linarith

theorem pair_bounds (n : ℕ) (hn : 0 < n) :
    2*(n:ℝ) - √(6*(n:ℝ)) + 1/2 < (gOn PairClass n:ℝ) ∧
    (gOn PairClass n:ℝ) ≤ 2*(n:ℝ) - √(6*(n:ℝ)+225) + 15 := by
  have h := bounds_on PairClass (fun A M ha => Or.inr (Or.inl (pair_in_omega A M ha)))
    (fun _ _ _ ha => ha) n hn
  refine ⟨h.1,?_⟩
  have ne : (valuesOn PairClass n).Nonempty := by
    obtain ⟨A,M,s,c,m,b,_,pair,_⟩ := large_band_witness n (6*n) 0 hn (by nlinarith)
    exact ⟨_,A,M,s,c,m,b,pair,rfl⟩
  have up : 2*n ∈ upperBounds (valuesOn PairClass n) := by
    rintro _ ⟨A,M,s,c,m,b,_,rfl⟩
    have v : tau A M s ≤ g n := (g_isGreatest _ hn).2 ⟨A,M,s,c,m,b,rfl⟩
    exact v.trans (g_lt_two_mul_unconditional n hn).le
  have mem : gOn PairClass n ∈ valuesOn PairClass n := Nat.sSup_mem ne ⟨_,up⟩
  obtain ⟨A,M,s,c,_,b,pr,e⟩ := mem
  have r := tau_semiprime_upper A M s pr b
  rw [c,e] at r
  linarith

theorem pair_second_term :
    (fun n : ℕ => (gOn PairClass n:ℝ) - (2*(n:ℝ) - √(6*(n:ℝ))))
      =O[atTop] (fun _ => (1:ℝ)) := by
  apply IsBigO.of_bound 15
  filter_upwards [eventually_ge_atTop 1] with n hn
  have h := pair_bounds n hn
  rw [norm_one, mul_one, Real.norm_eq_abs, abs_le]
  have b := Real.sqrt_le_sqrt (show 6*(n:ℝ) ≤ 6*(n:ℝ)+225 by linarith)
  constructor <;> linarith [h.1,h.2]

#print axioms pair_bounds
#print axioms pair_second_term
end Erdos708.IntegralBound

/-! ## SPTransfer -/

/-!
Transfer of the sharp estimate to sources with a small total excess of prime
factors. Other rows are paid for from the unused valuation supply.
-/
namespace Erdos708.IntegralBound
open Finset Real

def pairsIn (A : Finset ℕ) := A.filter (fun a => a.primeFactorsList.length = 2)

theorem pairsIn_semiprime (A : Finset ℕ) (b : ∀ a ∈ A, 2 ≤ a) :
    SemiprimeSource (pairsIn A) := by
  intro a ha
  have h := b a (mem_filter.mp ha).1
  obtain ⟨p,q,e⟩ := List.length_eq_two.mp (mem_filter.mp ha).2
  have eq := Nat.prod_primeFactorsList (show a ≠ 0 by omega)
  rw [e] at eq
  exact ⟨p,q,Nat.prime_of_mem_primeFactorsList (n := a) (by simp [e]),
    Nat.prime_of_mem_primeFactorsList (n := a) (by simp [e]), by simpa using eq.symm⟩

theorem pairsIn_lower (A : Finset ℕ) (b : ∀ a ∈ A, 2 ≤ a) :
    3*A.card ≤ totalOmega A + 2*(A.filter Nat.Prime).card + (pairsIn A).card := by
  have row (a : ℕ) (ha : a ∈ A) :
      3 ≤ a.primeFactorsList.length + (if a.Prime then 2 else 0) +
        (if a.primeFactorsList.length = 2 then 1 else 0) := by
    have ba := b a ha
    have nz : a.primeFactorsList.length ≠ 0 := by
      intro eq
      have := (Nat.primeFactorsList_eq_nil a).mp (List.length_eq_zero_iff.mp eq)
      omega
    have one : a.primeFactorsList.length = 1 → a.Prime := by
      intro h
      obtain ⟨p,e⟩ := List.length_eq_one_iff.mp h
      have eq := Nat.prod_primeFactorsList (show a ≠ 0 by omega)
      exact Nat.prime_of_mem_primeFactorsList (n := a) (by simp [e] at eq; simp [e,eq])
    by_cases hp : a.Prime
    · rw [if_pos hp]; omega
    have ne : a.primeFactorsList.length ≠ 1 := fun h => hp (one h)
    rw [if_neg hp]
    split <;> omega
  have u := Finset.sum_le_sum row
  rw [sum_add_distrib,sum_add_distrib, ← sum_filter, ← sum_filter] at u
  simpa only [pairsIn,totalOmega,sum_const,smul_eq_mul,Nat.mul_comm,one_mul,mul_one] using u

theorem semiprime_transfer (A : Finset ℕ) (M s : ℕ) (b : ∀ a ∈ A, 2 ≤ a ∧ a ≤ M) :
    (tau A M s:ℝ) + √(6*((pairsIn A).card:ℝ)+225) ≤ (totalOmega A:ℝ) + 15 := by
  let E := pairsIn A
  have sub : E ⊆ A := filter_subset _ _
  have eb : ∀ a ∈ E, 2 ≤ a ∧ a ≤ M := fun a ha => b a (sub ha)
  have pe : SemiprimeSource E := pairsIn_semiprime A (fun a ha => (b a ha).1)
  have est := tau_semiprime_upper E M s pe eb
  obtain ⟨B,subB,eq,prod⟩ := tau_attained E M s eb
  obtain ⟨C,subC,dvd,cs⟩ := pay_remaining (∏ a ∈ A, a) (∏ a ∈ E, a) (Ioc s (s+M)) B
    (fun i hi => Nat.ne_of_gt ((Nat.zero_le s).trans_lt (mem_Ioc.mp hi).1)) subB
    (full_supply_finset A M s b) (Finset.prod_dvd_prod_of_subset _ _ _ sub) prod
  have ct : tau A M s ≤ C.card :=
    Nat.sInf_le (s := coverSizes A M s) (m := C.card) ⟨C,subC,rfl,dvd⟩
  rw [product_omega E _ (fun a ha => by have := eb a ha; omega),
      product_omega A _ (fun a ha => by have := b a ha; omega),eq] at cs
  change C.card + totalOmega E ≤ tau E M s + totalOmega A at cs
  rw [totalOmega_semiprime E pe] at cs
  have cp : (tau A M s:ℝ) + 2*(E.card:ℝ) ≤ (tau E M s:ℝ) + totalOmega A :=
    by exact_mod_cast (show tau A M s + 2*E.card ≤ tau E M s + totalOmega A by omega)
  change (tau A M s:ℝ) + √(6*(E.card:ℝ)+225) ≤ (totalOmega A:ℝ) + 15
  linarith

theorem sqrt_omega_extended (A : Finset ℕ) (M s : ℕ) (hn : 4096 ≤ A.card)
    (b : ∀ a ∈ A, 2 ≤ a ∧ a ≤ M)
    (ho : totalOmega A ≤ 2*A.card + 2*A.card.sqrt) :
    tau A M s + sqrtSaving A.card ≤ 2*A.card := by
  by_cases many : sqrtSaving A.card ≤ (A.filter Nat.Prime).card
  · exact tau_known A M s (by omega) b (Or.inr (Or.inr (Or.inl many)))
  let k := A.card.sqrt
  let t := sqrtSaving A.card
  have lo : 64 ≤ k := Nat.le_sqrt.mpr hn
  have st : 8*t ≤ k+8 := by
    have := Nat.sqrt_le_sqrt (Nat.sub_le A.card 1)
    unfold t sqrtSaving k
    omega
  have ne := pairsIn_lower A (fun a h => (b a h).1)
  have mc : A.card ≤ (pairsIn A).card + 3*k := by
    unfold t k at *
    omega
  have hsq : (2*k+t+15)^2 ≤ 6*(pairsIn A).card+225 := by
    have u := Nat.sqrt_le A.card
    change k*k ≤ A.card at u
    have v := Nat.mul_self_le_mul_self (show 8*(2*k+t+15) ≤ 17*k+128 by omega)
    nlinarith [Nat.mul_le_mul_left k lo]
  have r : 2*(k:ℝ) + t + 15 ≤ √(6*((pairsIn A).card:ℝ)+225) :=
    (Real.le_sqrt (by positivity) (by positivity)).mpr (by exact_mod_cast hsq)
  have c : (totalOmega A:ℝ) ≤ 2*(A.card:ℝ)+2*(k:ℝ) := by exact_mod_cast ho
  have endp : (tau A M s:ℝ) + t ≤ 2*(A.card:ℝ) := by linarith [semiprime_transfer A M s b]
  exact_mod_cast endp

#print axioms semiprime_transfer
#print axioms sqrt_omega_extended
end Erdos708.IntegralBound
