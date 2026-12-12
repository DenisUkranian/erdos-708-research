import WideTwinDefs
import WidePack

/-! A multiple of each two-prime block, separating equal pairs by residuals. -/
namespace Erdos708.IntegralBound
open Finset
namespace Twin

private theorem representatives {α : Type} [DecidableEq α] (T : Finset ℕ) (f : ℕ → α) :
    ∃ U ⊆ T, Set.InjOn f (U : Set ℕ) ∧ U.card = (T.image f).card := by
  classical
  choose! g hg hg' using fun y (hy : y ∈ T.image f) => mem_image.mp hy
  refine ⟨(T.image f).image g, ?_, ?_, ?_⟩
  · intro a ha
    obtain ⟨y,hy,rfl⟩ := mem_image.mp ha
    exact hg y hy
  · intro a ha b hb eq
    obtain ⟨y,hy,rfl⟩ := mem_image.mp ha
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hb
    rw [hg' y hy, hg' z hz] at eq
    exact congrArg g eq
  · apply card_image_of_injOn
    intro y hy z hz eq
    exact (hg' y hy).symm.trans ((congrArg f eq).trans (hg' z hz))

private theorem choose_sites (M s : ℕ) (T : Finset ℕ) (p q r : ℕ → ℕ)
    (rows : ∀ a ∈ T, 0 < a ∧ a ≤ M ∧ a = p a * q a * r a) :
    ∃ f : ℕ → ℕ, (∀ a ∈ T, f a ∈ Ioc s (s+M) ∧ p a * q a ∣ f a) ∧
      ((T.image (fun a => (f a, p a))).card^2 ≥ T.card ∨
       (T.image (fun a => (f a, q a))).card^2 ≥ T.card) := by
  let d (a : ℕ) := p a * q a
  let f (a : ℕ) := d a * (s / d a) + a
  refine ⟨f, ?_, ?_⟩
  · intro a ha
    obtain ⟨pos,le,eq⟩ := rows a ha
    change a = d a * r a at eq
    have hd : 0 < d a := Nat.pos_of_dvd_of_pos ⟨_,eq⟩ pos
    have lo : d a ≤ a := Nat.le_of_dvd pos ⟨_,eq⟩
    have := Nat.mod_lt s hd
    have := Nat.mod_add_div s (d a)
    have := Nat.mul_div_le s (d a)
    exact ⟨mem_Ioc.mpr (by unfold f; omega), dvd_add (dvd_mul_right _ _) ⟨_,eq⟩⟩
  · let P (a : ℕ) := (f a, p a)
    let Q (a : ℕ) := (f a, q a)
    have hc : T.card ≤ ((T.image P) ×ˢ (T.image Q)).card := by
      refine card_le_card_of_injOn (fun a => (P a, Q a))
        (fun a ha => mem_product.mpr ⟨mem_image_of_mem P ha, mem_image_of_mem Q ha⟩) ?_
      intro a _ b _ e
      simp only [P, Q, Prod.mk.injEq] at e
      have eq : d a = d b := by simp only [d, e.1.2, e.2.2]
      have ee := e.1.1
      unfold f at ee
      rw [eq] at ee
      omega
    rw [card_product] at hc
    rcases le_total (T.image P).card (T.image Q).card with h | h
    · exact Or.inr (hc.trans ((Nat.mul_le_mul_right _ h).trans_eq (sq _).symm))
    · exact Or.inl (hc.trans ((Nat.mul_le_mul_left _ h).trans_eq (sq _).symm))

/-- Within a site, distinct credited primes are coprime. -/
private theorem credit (U : Finset ℕ) (f p : ℕ → ℕ)
    (pr : ∀ a ∈ U, (p a).Prime ∧ p a ∣ f a)
    (inj : Set.InjOn (fun a => (f a, p a)) (U : Set ℕ)) :
    (∏ a ∈ U, p a) ∣ ∏ i ∈ U.image f, i := by
  rw [← prod_fiberwise_of_maps_to (fun a ha => mem_image_of_mem f ha : ∀ a ∈ U, f a ∈ U.image f) p]
  apply prod_dvd_prod_of_dvd
  intro i _
  apply Finset.prod_dvd_of_isRelPrime
  · intro a ha b hb ne
    obtain ⟨ha,ea⟩ := mem_filter.mp ha
    obtain ⟨hb,eb⟩ := mem_filter.mp hb
    apply Nat.coprime_iff_isRelPrime.mp
    exact (Nat.coprime_primes (pr a ha).1 (pr b hb).1).mpr
      (fun e => ne (inj ha hb (Prod.ext (ea.trans eb.symm) e)))
  · intro a ha
    obtain ⟨ha,ea⟩ := mem_filter.mp ha
    exact ea ▸ (pr a ha).2

private def Saving (M s t h : ℕ) (U : Finset ℕ) : Prop :=
  ∃ F ⊆ Ioc s (s+M), ∃ B : List ℕ,
    (∀ d∈B, 0<d ∧ t*d ≤ M) ∧ (∏ a∈U,a) ∣ (∏ i∈F,i)*B.prod ∧ F.card+B.length+h ≤ 2*U.card

private theorem blocks (M t : ℕ) (T : Finset ℕ) (p q r : ℕ → ℕ)
    (rows : ∀ a ∈ T, 0 < a ∧ a ≤ M ∧ a = p a * q a * r a ∧ t ≤ p a ∧ t ≤ q a)
    (a : ℕ) (ha : a ∈ T) : 0 < q a * r a ∧ t * (q a * r a) ≤ M ∧
      0 < p a ∧ t * p a ≤ M ∧ 0 < r a := by
  obtain ⟨pos,le,eq,hp,hq⟩ := rows a ha
  have pr : 0 < r a := Nat.pos_of_dvd_of_pos ((dvd_mul_left _ _).trans (dvd_of_eq eq.symm)) pos
  have pp : 0 < p a := Nat.pos_of_dvd_of_pos
    (((dvd_mul_right _ _).trans (dvd_mul_right _ _)).trans (dvd_of_eq eq.symm)) pos
  have qr : 0 < q a * r a := Nat.pos_of_dvd_of_pos
    ((dvd_mul_left _ (p a)).trans (dvd_of_eq ((mul_assoc _ _ _).symm.trans eq.symm))) pos
  refine ⟨qr, (Nat.mul_le_mul_right _ hp).trans ?_, pp, ?_, pr⟩
  · rwa [← mul_assoc, ← eq]
  · calc
      _ ≤ q a * p a := Nat.mul_le_mul_right _ hq
      _ = p a * q a := mul_comm _ _
      _ ≤ p a * q a * r a := Nat.le_mul_of_pos_right _ pr
      _ ≤ M := eq.symm.trans_le le

private theorem many_sites (M s t h : ℕ) (T : Finset ℕ) (p q r f : ℕ → ℕ)
    (rows : ∀ a ∈ T, 0 < a ∧ a ≤ M ∧ a = p a * q a * r a ∧ t ≤ p a ∧ t ≤ q a)
    (small : ∀ a ∈ T, t * (r a)^2 ≤ M)
    (sites : ∀ a ∈ T, f a ∈ Ioc s (s+M) ∧ p a * q a ∣ f a)
    (many : 2*h ≤ (T.image f).card) : ∃ U ⊆ T, Saving M s t h U := by
  obtain ⟨U,sub,inj,hc⟩ := representatives T f
  obtain ⟨B,hB,eq,len⟩ := pack_pairs M t (U.toList.map r) (by
    intro d hd
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hd
    have ha := sub (mem_toList.mp ha)
    exact ⟨(blocks M t T p q r rows a ha).2.2.2.2, small a ha⟩)
  refine ⟨U,sub,U.image f, ?_, B,hB, ?_, ?_⟩
  · intro i hi
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hi
    exact (sites a (sub ha)).1
  · rw [eq, prod_map_toList, prod_image inj, ← prod_mul_distrib]
    apply prod_dvd_prod_of_dvd
    intro a ha
    exact (dvd_of_eq (rows a (sub ha)).2.2.1).trans
      (mul_dvd_mul_right (sites a (sub ha)).2 _)
  · rw [List.length_map, length_toList] at len
    rw [card_image_of_injOn inj]
    omega

private theorem many_labels (M s t h : ℕ) (T : Finset ℕ) (p q r f : ℕ → ℕ)
    (rows : ∀ a ∈ T, 0 < a ∧ a ≤ M ∧ a = p a * q a * r a ∧ t ≤ p a ∧ t ≤ q a)
    (prime : ∀ a ∈ T, (p a).Prime)
    (sites : ∀ a ∈ T, f a ∈ Ioc s (s+M) ∧ p a * q a ∣ f a)
    (few : (T.image f).card < 2*h)
    (many : (3*h-2)^2 < (T.image (fun a => (f a, p a))).card^2) :
    ∃ U ⊆ T, Saving M s t h U := by
  obtain ⟨U,sub,inj,hc⟩ := representatives T (fun a => (f a, p a))
  refine ⟨U,sub,U.image f, ?_, U.toList.map (fun a => q a * r a), ?_, ?_, ?_⟩
  · intro i hi
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hi
    exact (sites a (sub ha)).1
  · intro d hd
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hd
    have hg := blocks M t T p q r rows a (sub (mem_toList.mp ha))
    exact ⟨hg.1,hg.2.1⟩
  · have div := credit U f p (fun a ha =>
      ⟨prime a (sub ha), (dvd_mul_right _ _).trans (sites a (sub ha)).2⟩) inj
    rw [prod_map_toList]
    apply dvd_trans _ (mul_dvd_mul_right div _)
    rw [← prod_mul_distrib]
    exact dvd_of_eq (prod_congr rfl (fun a ha =>
      (rows a (sub ha)).2.2.1.trans (mul_assoc _ _ _)))
  · rw [List.length_map, length_toList]
    rw [← hc] at many
    have hsize : 3*h-2 < U.card := by nlinarith
    have := card_le_card (image_mono (f := f) sub)
    omega

private theorem extend (M s t h : ℕ) (T : Finset ℕ) (p q r : ℕ → ℕ)
    (rows : ∀ a ∈ T, 0 < a ∧ a ≤ M ∧ a = p a * q a * r a ∧ t ≤ p a ∧ t ≤ q a)
    (someRows : ∃ U ⊆ T, Saving M s t h U) : Saving M s t h T := by
  obtain ⟨U,sub,F,hf,B,hb,div,cost⟩ := someRows
  let R := T \ U
  refine ⟨F,hf,B ++ R.toList.map p ++ R.toList.map (fun a => q a * r a),?_,?_,?_⟩
  · intro d hd
    simp only [List.mem_append,List.mem_map,mem_toList] at hd
    rcases hd with ((hd|⟨a,ha,rfl⟩)|⟨a,ha,rfl⟩)
    · exact hb d hd
    · have hg := blocks M t T p q r rows a (mem_sdiff.mp ha).1
      exact ⟨hg.2.2.1,hg.2.2.2.1⟩
    · have hg := blocks M t T p q r rows a (mem_sdiff.mp ha).1
      exact ⟨hg.1,hg.2.1⟩
  · rw [List.prod_append, List.prod_append, prod_map_toList, prod_map_toList,
        mul_assoc B.prod, ← prod_mul_distrib, ← mul_assoc]
    have eq : (∏ a ∈ R, p a * (q a * r a)) = ∏ a ∈ R, a :=
      prod_congr rfl (fun a ha =>
        ((rows a (mem_sdiff.mp ha).1).2.2.1.trans (mul_assoc _ _ _)).symm)
    rw [eq, ← prod_sdiff (f := fun a => a) sub, mul_comm (∏ a ∈ T \ U, a)]
    exact mul_dvd_mul_right div _
  · simp only [List.length_append,List.length_map,length_toList,R]
    have := card_sdiff_add_card_eq_card sub
    omega

end Twin

/-- A square-root saving for two-prime blocks, including repeated primes.
The reserved sites can be fixed before placing any regular block. -/
theorem twin_budget (M s t h : ℕ) (T : Finset ℕ)
    (rows : ∀ a ∈ T, 0 < a ∧ a ≤ M ∧ IsTwin M t a)
    (many : h=0 ∨ (3*h-2)^2 < T.card) :
    ∃ F ⊆ Ioc s (s+M), ∃ B : List ℕ,
      (∀ d∈B, 0<d ∧ t*d ≤ M) ∧ (∏ a∈T,a) ∣ (∏ i∈F,i)*B.prod ∧ F.card+B.length+h ≤ 2*T.card := by
  classical
  choose! p q r eq hp hq lp lq small using
    fun a (ha : a ∈ T) => (show IsTwin M t a from (rows a ha).2.2)
  have good : ∀ a ∈ T, 0 < a ∧ a ≤ M ∧ a = p a * q a * r a ∧ t ≤ p a ∧ t ≤ q a :=
    fun a ha => ⟨(rows a ha).1, (rows a ha).2.1, eq a ha, lp a ha, lq a ha⟩
  obtain ⟨f,hf,size⟩ := Twin.choose_sites M s T p q r
    (fun a ha => ⟨(rows a ha).1,(rows a ha).2.1,eq a ha⟩)
  apply Twin.extend M s t h T p q r good
  by_cases large : 2*h ≤ (T.image f).card
  · exact Twin.many_sites M s t h T p q r f good small hf large
  have hm := many.resolve_left (by omega)
  rcases size with sz | sz
  · exact Twin.many_labels M s t h T p q r f good hp hf (by omega) (hm.trans_le sz)
  · apply Twin.many_labels M s t h T q p r f _ hq _ (by omega) (hm.trans_le sz)
    · intro a ha
      rw [mul_comm (q a)]
      exact ⟨(rows a ha).1, (rows a ha).2.1, eq a ha, lq a ha, lp a ha⟩
    · intro a ha
      rw [mul_comm (q a)]
      exact hf a ha

#print axioms twin_budget
end Erdos708.IntegralBound
