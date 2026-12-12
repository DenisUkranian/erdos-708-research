import PayRemaining
import IntervalLevelCover
import Mathlib.Data.Nat.Factorization.Basic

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
