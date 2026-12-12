import WideIntervalUpper

/-!
# Saving a square root in wide intervals
-/

/-! ## Wide Twin Defs -/

namespace Erdos708.IntegralBound

/-- Two prime occurrences (possibly equal) with a small residual factor. -/
def IsTwin (M t a : ℕ) : Prop :=
  ∃ p q r : ℕ, a = p * q * r ∧ p.Prime ∧ q.Prime ∧ t ≤ p ∧ t ≤ q ∧ t * r^2 ≤ M

end Erdos708.IntegralBound

/-! ## Wide Pack -/

/-! Two factors whose squares lie within the capacity may share a site. -/
namespace Erdos708.IntegralBound

theorem pack_pairs (M t : ℕ) (L : List ℕ) (h : ∀ d ∈ L, 0 < d ∧ t*d^2 ≤ M) :
    ∃ B : List ℕ, (∀ d ∈ B, 0 < d ∧ t*d ≤ M) ∧ B.prod = L.prod ∧
      2*B.length ≤ L.length + 1 := by
  induction L using List.twoStepInduction with
  | nil => exact ⟨[],by simp⟩
  | singleton x =>
    obtain ⟨pos,hx⟩ := h x (by simp)
    have cap := (Nat.mul_le_mul_left t (show x ≤ x^2 by nlinarith)).trans hx
    exact ⟨[x],by simp [pos,cap]⟩
  | cons_cons x y L ih _ =>
    obtain ⟨px,hx⟩ := h x (by simp)
    obtain ⟨py,hy⟩ := h y (by simp)
    obtain ⟨B,hB,eq,len⟩ := ih (fun d hd => h d (by simp [hd]))
    have cap : t*(x*y) ≤ M := by
      rcases le_total x y with he | he
      · exact (Nat.mul_le_mul_left _ (show x*y ≤ y^2 by nlinarith)).trans hy
      · exact (Nat.mul_le_mul_left _ (show x*y ≤ x^2 by nlinarith)).trans hx
    refine ⟨(x*y)::B,?_,by simp [eq,mul_assoc],by simp only [List.length_cons]; omega⟩
    intro d hd
    rcases List.mem_cons.mp hd with rfl | hd
    · exact ⟨Nat.mul_pos px py,cap⟩
    · exact hB d hd

#print axioms pack_pairs
end Erdos708.IntegralBound

/-! ## Wide Twin -/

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

/-! ## Wide Ordinary -/

/-! For an ordinary row one factor can share a slot with any other such
factor. The remaining factor either has sufficient capacity or is prime. -/
namespace Erdos708.IntegralBound
open Finset

private theorem square_capacity {M t d : ℕ} (wide : t^5 ≤ M)
    (hd : d ≤ t^2) : t*d^2 ≤ M := by
  calc
    _ ≤ t*(t^2)^2 := Nat.mul_le_mul_left t (Nat.pow_le_pow_left hd _)
    _ = t^5 := by ring
    _ ≤ M := wide

/-- In the absence of an intermediate divisor, the least divisor above
the threshold must be prime. -/
private theorem large_divisor {M t a b : ℕ} (ht : 2 ≤ t) (wide : t^5 ≤ M)
    (no : ∀ d, d ∣ a → t ≤ d → M < t*d^2) (dv : b ∣ a) (hb : t ≤ b) :
    ∃ p, p ∣ b ∧ Nat.Prime p ∧ t ≤ p := by
  have ex : ∃ d, d ∣ b ∧ t ≤ d := ⟨b,dvd_refl _,hb⟩
  let p := Nat.find ex
  obtain ⟨div,up⟩ : p ∣ b ∧ t ≤ p := Nat.find_spec ex
  refine ⟨p,div,?_,up⟩
  by_contra np
  obtain ⟨x,dx,hx,lx⟩ := Nat.exists_dvd_of_not_prime2 (ht.trans up) np
  have below (z : ℕ) (hz : z ∣ p) (lt : z < p) : z < t :=
    lt_of_not_ge fun h => lt.not_ge (Nat.find_min' ex ⟨hz.trans div,h⟩)
  have cap : p ≤ t^2 := by
    obtain ⟨y,eq⟩ := dx
    have ly : y < p := by
      have hy : 0 < y := Nat.pos_of_mul_pos_left (eq ▸ (show 0 < p by omega))
      nlinarith
    have bx := below x (by rw [eq]; exact dvd_mul_right _ _) lx
    have by' := below y (by rw [eq]; exact dvd_mul_left _ _) ly
    rw [eq,pow_two]
    exact Nat.mul_le_mul bx.le by'.le
  exact (no p (div.trans dv) up).not_ge (square_capacity wide cap)

private theorem ordinary_row {M t a : ℕ} (ht : 2 ≤ t) (wide : t^5 ≤ M)
    (ha : 0 < a) (le : a ≤ M) (single : ¬ IsTwin M t a) :
    ∃ d e : ℕ, a = d*e ∧ (0 < d ∧ t*d^2 ≤ M) ∧ 0 < e ∧ (t*e ≤ M ∨ e.Prime) := by
  have small : t ≤ t^2 := by nlinarith
  by_cases mid : ∃ d, d ∣ a ∧ t ≤ d ∧ t*d^2 ≤ M
  · obtain ⟨d,⟨e,eq⟩,up,cap⟩ := mid
    refine ⟨d,e,eq,⟨by omega,cap⟩,Nat.pos_of_mul_pos_left (eq ▸ ha),Or.inl ?_⟩
    exact (Nat.mul_le_mul_right e up).trans (eq ▸ le)
  push Not at mid
  by_cases low : a < t
  · have tm := small.trans ((Nat.pow_le_pow_right (by omega) (by decide : 2 ≤ 5)).trans wide)
    exact ⟨a,1,(mul_one a).symm,⟨ha,square_capacity wide (low.le.trans small)⟩,
      by decide,Or.inl (by rw [mul_one]; exact tm)⟩
  obtain ⟨p,⟨b,eq⟩,pp,pt⟩ := large_divisor ht wide mid (dvd_refl a) (by omega)
  have pb : 0 < b := Nat.pos_of_mul_pos_left (eq ▸ ha)
  by_cases lowb : b < t
  · exact ⟨b,p,eq.trans (Nat.mul_comm _ _),
      ⟨pb,square_capacity wide (lowb.le.trans small)⟩,pp.pos,Or.inr pp⟩
  have bd : b ∣ a := by rw [eq]; exact dvd_mul_left _ _
  obtain ⟨q,⟨r,eq'⟩,pq,qt⟩ := large_divisor ht wide mid bd (by omega)
  have tot : a = p*q*r := by rw [eq,eq',mul_assoc]
  have big : M < t*(p*q) := by
    rcases le_total p q with h | h
    · have h' := mid p (by rw [eq]; exact dvd_mul_right _ _) pt
      exact h'.trans_le (Nat.mul_le_mul_left _ (show p^2 ≤ p*q by nlinarith))
    · have h' := mid q ((show q ∣ b by rw [eq']; exact dvd_mul_right _ _).trans bd) qt
      exact h'.trans_le (Nat.mul_le_mul_left _ (show q^2 ≤ p*q by nlinarith))
  have lr : r < t := by
    by_contra! h
    have := Nat.mul_le_mul_right (p*q) h
    rw [Nat.mul_comm r, ← tot] at this
    omega
  exact (single ⟨p,q,r,tot,pp,pq,pt,qt,square_capacity wide (lr.le.trans small)⟩).elim

private theorem ordinary_collect (M t : ℕ) (A : Finset ℕ) (ht : 2 ≤ t)
    (wide : t^5 ≤ M) (rows : ∀ a ∈ A, 0 < a ∧ a ≤ M ∧ ¬ IsTwin M t a) :
    ∃ L B D : List ℕ, (∀ d ∈ L, 0 < d ∧ t*d^2 ≤ M) ∧
      (∀ d ∈ B, 0 < d ∧ t*d ≤ M) ∧ (∀ d ∈ D, Nat.Prime d ∧ M < t*d) ∧
      (∏ a ∈ A, a) = L.prod * B.prod * D.prod ∧
      L.length = A.card ∧ B.length + D.length = A.card := by
  induction A using Finset.induction_on with
  | empty => exact ⟨[],[],[],by simp⟩
  | @insert a A ha ih =>
    obtain ⟨pa,le,no⟩ := rows a (mem_insert_self _ _)
    obtain ⟨d,e,eq,dc,pe,ec⟩ := ordinary_row ht wide pa le no
    obtain ⟨L,B,D,hL,hB,hD,prod,len,cnt⟩ := ih (fun x hx => rows x (mem_insert_of_mem hx))
    have nl : ∀ x ∈ d :: L, 0 < x ∧ t*x^2 ≤ M := by
      simp only [List.forall_mem_cons]
      exact ⟨dc,hL⟩
    rw [prod_insert ha,card_insert_of_notMem ha,prod,eq]
    by_cases cap : t*e ≤ M
    · refine ⟨d::L,e::B,D,nl,?_,hD,?_,?_,?_⟩
      · exact List.forall_mem_cons.mpr ⟨⟨pe,cap⟩,hB⟩
      · simp only [List.prod_cons]; ring
      · simp [len]
      · simp only [List.length_cons]; omega
    · refine ⟨d::L,B,e::D,nl,hB,?_,?_,?_,?_⟩
      · exact List.forall_mem_cons.mpr ⟨⟨ec.resolve_left cap,lt_of_not_ge cap⟩,hD⟩
      · simp only [List.prod_cons]; ring
      · simp [len]
      · simp only [List.length_cons]; omega

/-- The ordinary rows cost at most three sites for every two rows, rounded up. -/
theorem budget_ordinary (M t : ℕ) (A : Finset ℕ) (ht : 2 ≤ t)
    (wide : t^5 ≤ M) (rows : ∀ a ∈ A, 0 < a ∧ a ≤ M ∧ ¬ IsTwin M t a) :
    ∃ B D : List ℕ, (∀ d ∈ B, 0 < d ∧ t*d ≤ M) ∧
      (∀ d ∈ D, Nat.Prime d ∧ M < t*d) ∧ (∏ a ∈ A, a) = B.prod * D.prod ∧
      6*(B.length + D.length) ≤ 9*A.card + 3 := by
  obtain ⟨L,B,D,hL,hB,hD,prod,len,cnt⟩ := ordinary_collect M t A ht wide rows
  obtain ⟨P,hP,eq,num⟩ := pack_pairs M t L hL
  refine ⟨P ++ B,D,?_,hD,?_,?_⟩
  · intro d h
    exact (List.mem_append.mp h).elim (hP d) (hB d)
  · rw [List.prod_append,eq,prod]
  · rw [List.length_append]
    omega

#print axioms budget_ordinary
end Erdos708.IntegralBound

/-! ## Wide Place -/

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

/-! ## Wide Final -/

/-! A uniform square-root saving for wide intervals. -/

namespace Erdos708.IntegralBound
open Finset

/-- Either the ordinary rows pay the entire saving by pairing small blocks,
or the two-prime rows are numerous enough to pay it on their own. -/
private theorem saving_split (n u v : ℕ) (hn : n = u + v)
    (large : 2 ≤ (n.sqrt+3)/4) :
    ∃ h : ℕ, (h = 0 ∨ (3*h-2)^2 < v) ∧ (n.sqrt+3)/4 ≤ h + u/2 := by
  let g := (n.sqrt+3)/4
  by_cases enough : 2*g ≤ u
  · exact ⟨0,Or.inl rfl,by unfold g at *; omega⟩
  have gs : 2 ≤ g := large
  have hg : 4*g-3 ≤ n.sqrt := by unfold g; omega
  have lower := (Nat.pow_le_pow_left hg 2).trans (Nat.sqrt_le' n)
  refine ⟨g,Or.inr ?_,by unfold g; omega⟩
  have arithmetic : (3*g-2)^2 + 2*g ≤ (4*g-3)^2 := by
    obtain ⟨w,hw⟩ := Nat.exists_eq_add_of_le gs
    rw [hw,show 3*(2+w)-2 = 3*w+4 by omega,show 4*(2+w)-3 = 4*w+5 by omega]
    nlinarith
  omega

/-- For all positive lengths of source sets, the saving is at least one
quarter of the integer square root, rounded upward. -/
theorem sqrt_wide (M s : ℕ) (A : Finset ℕ) (hn : 0 < A.card)
    (bound : ∀ a ∈ A, 2 ≤ a ∧ a ≤ M) (wide : (2*A.card)^5 ≤ M) :
    ∃ C ⊆ Ioc s (s+M), C.card + (A.card.sqrt+3)/4 ≤ 2*A.card ∧
      (∏ a∈A,a) ∣ ∏ i∈C,i := by
  classical
  by_cases large : 2 ≤ (A.card.sqrt+3)/4
  swap
  · have stretch : 2*A.card^3 ≤ M := by
      calc
        _ ≤ (2*A.card)^3 := by nlinarith [Nat.zero_le (A.card^3)]
        _ ≤ (2*A.card)^5 := Nat.pow_le_pow_right (by omega) (by decide)
        _ ≤ M := wide
    have sub : A ⊆ Ioc 0 M := fun a ha =>
      mem_Ioc.mpr ⟨lt_of_lt_of_le (by decide) (bound a ha).1,(bound a ha).2⟩
    obtain ⟨C,hc,size,div⟩ := Erdos708.WideIntervalUpper.cover_wide_interval_strict
      (s := s) sub hn stretch
    exact ⟨C,hc,by omega,div⟩
  let t := 2*A.card
  let T := A.filter (IsTwin M t)
  let U := A \ T
  have sub : T ⊆ A := filter_subset _ _
  have count : A.card = U.card+T.card := (card_sdiff_add_card_eq_card sub).symm
  obtain ⟨h,many,save⟩ := saving_split _ _ _ count large
  obtain ⟨F,hf,B,hb,div,cost⟩ := twin_budget M s t h T (by
    intro a ha
    obtain ⟨ha',hy⟩ := mem_filter.mp ha
    obtain ⟨lo,up⟩ := bound a ha'
    exact ⟨by omega,up,hy⟩) many
  obtain ⟨P,D,hp,hd,eq,len⟩ := budget_ordinary M t U (by unfold t; omega) wide (by
    intro a ha
    obtain ⟨ha',hy⟩ := mem_sdiff.mp ha
    obtain ⟨lo,up⟩ := bound a ha'
    exact ⟨by omega,up,fun e => hy (mem_filter.mpr ⟨ha',e⟩)⟩)
  let W := (∏ a ∈ T, a) * P.prod
  have product_eq : (∏ a ∈ A, a) = W * D.prod := by
    rw [← prod_sdiff (f := fun a => a) sub]
    change (∏ a ∈ U, a) * (∏ a ∈ T, a) = (∏ a ∈ T, a) * P.prod * D.prod
    rw [eq, mul_comm (P.prod * D.prod), mul_assoc]
  have fit : W ∣ (∏ i∈F,i)*(B ++ P).prod := by
    rw [List.prod_append, ← mul_assoc]
    exact mul_dvd_mul_right div _
  have final_cost : F.card+(B ++ P).length+D.length+(A.card.sqrt+3)/4 ≤ t := by
    rw [List.length_append]
    unfold t
    omega
  obtain ⟨C,hc,sz,dvd⟩ := budget_place M s t _ W F (B ++ P) D hf
    (fun d he => (List.mem_append.mp he).elim (hb d) (hp d)) hd
    (by omega) product_eq fit (full_supply_finset A M s bound)
  exact ⟨C,hc,by unfold t at final_cost; omega,dvd⟩

#print axioms sqrt_wide
end Erdos708.IntegralBound
