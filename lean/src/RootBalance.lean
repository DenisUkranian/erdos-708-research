import RootEstimates

/-!
# Applying the comparison to a minimal counterexample
-/

/-! ## Root Transfer -/

namespace Erdos708.IntegralBound.Root
open Finset
noncomputable section

def loss (P : Finset ℕ) (z : ℕ → ℝ) (a : ℕ) :=
  layer (mass P z a) - layer (hotCapped P z a)

def stock (P : Finset ℕ) (z : ℕ → ℝ) (M : ℕ) :=
  ∑ a ∈ Ioc 0 M, loss P z a

theorem removed_le (P : Finset ℕ) (z : ℕ → ℝ) (M s : ℕ)
    (pr : ∀ p ∈ P, p.Prime) (sc : Scaled P z) :
    (∑ a ∈ Ioc 0 M, (mass P z a - hotCapped P z a)) ≤
     ∑ x ∈ Ioc s (s+M), (mass P z x - hotCapped P z x) := by
  obtain ⟨D,u,hd,e⟩ := sc
  have dp : 0 < (D:ℝ) := by exact_mod_cast hd
  have cap (x : ℕ) : (siteCap D P.toList u x : ℝ) = D * hotCapped P z x := by
    unfold siteCap hotCapped
    rw [← List.sum_toFinset _ P.nodup_toList, toList_toFinset, Int.cast_sum, mul_sum]
    apply sum_congr rfl
    intro p hp
    rw [Int.cast_min,Int.cast_mul,Int.cast_natCast,Int.cast_natCast,
      mul_min_of_nonneg _ _ dp.le,mul_one,← mul_assoc,e p hp,mul_comm]
  have h := site_loss_transfer M s D P.toList u hd (fun p hp => pr p (mem_toList.mp hp))
  rw [show List.range' 1 M = intervalList M 0 from rfl, CapShift.cap_interval_sum,
      CapShift.cap_interval_sum,zero_add] at h
  have b := (Int.cast_le (R := ℝ)).mpr h
  apply le_of_mul_le_mul_left _ dp
  simpa only [Int.cast_sum,Int.cast_sub,cast_price P z D u e,cap,mul_sum,mul_sub] using b

theorem capped_le (P : Finset ℕ) (z : ℕ → ℝ) (a : ℕ) :
    hotCapped P z a ≤ mass P z a := sum_le_sum fun _ _ => min_le_right _ _

theorem loss_nonneg (P : Finset ℕ) (z : ℕ → ℝ) (a : ℕ) : 0 ≤ loss P z a :=
  sub_nonneg.mpr (min_le_min le_rfl (max_le_max (sub_le_sub (capped_le P z a) le_rfl) le_rfl))

private theorem split_layer (x : ℝ) :
    max (x-1) 0 = layer x + max (x-2) 0 := by
  unfold layer
  rcases le_total x 2 with h|h
  · rw [min_eq_right (max_le (by linarith) zero_le_one),max_eq_right (sub_nonpos.mpr h),add_zero]
  · rw [max_eq_left (by linarith : 0 ≤ x-1),min_eq_left (by linarith),
      max_eq_left (by linarith : 0 ≤ x-2)]
    ring

theorem transfer (P : Finset ℕ) (z : ℕ → ℝ) (M s : ℕ)
    (pr : ∀ p ∈ P, p.Prime) (nn : ∀ p ∈ P, 0 ≤ z p) (sc : Scaled P z) :
    gap P z M s + stock P z M + (∑ a ∈ Ioc 0 M, max (mass P z a - 2) 0)
      ≤ bill P z M s := by
  have eq (x : ℕ) : max (mass P z x - 1) 0 = max (hotCapped P z x - 1) 0 +
      (mass P z x - hotCapped P z x) := by
    have l := cap_floor P z nn x
    have h := capped_le P z x
    rcases le_total 1 (mass P z x) with a|a
    · rw [min_eq_left a] at l
      rw [max_eq_left (sub_nonneg.mpr a),max_eq_left (sub_nonneg.mpr l)]
      ring
    · rw [min_eq_right a] at l
      rw [le_antisymm l h]
      ring
  have source (x : ℕ) : loss P z x + max (mass P z x - 2) 0 =
      max (hotCapped P z x - 2) 0 + (mass P z x - hotCapped P z x) := by
    unfold loss
    linarith [eq x,split_layer (mass P z x),split_layer (hotCapped P z x)]
  unfold gap stock bill excess
  rw [add_assoc,← sum_add_distrib]
  simp_rw [source,eq]
  rw [sum_add_distrib,sum_add_distrib]
  linarith [removed_le P z M s pr sc]
end
end Erdos708.IntegralBound.Root

/-! ## Root Thirds -/

namespace Erdos708.IntegralBound.Root

private theorem thirds (ps : List ℕ) (n : ℕ) (nd : ps.Nodup)
    (h : ∀ p ∈ ps, p.Prime ∧ p ≤ n) : 3 * ps.length ≤ n + 6 := by
  let slot := fun p : ℕ => if p ≤ 3 then n/3+(p-1) else p/3
  have facts (p) (hp : p ∈ ps) : 2 ≤ p ∧ p ≤ n ∧ (p = 2 ∨ p%2 = 1) ∧
      (p = 3 ∨ p%3 ≠ 0) := by
    obtain ⟨pr,u⟩ := h p hp
    refine ⟨pr.two_le,u,pr.eq_two_or_odd,or_iff_not_imp_left.mpr fun ne dv => ?_⟩
    exact ne ((Nat.dvd_prime pr).mp (Nat.dvd_of_mod_eq_zero dv) |>.resolve_left (by decide)).symm
  have nd' : (ps.map slot).Nodup := by
    unfold List.Nodup at *
    apply List.pairwise_map.mpr
    refine List.Pairwise.imp_of_mem ?_ nd
    intro x y hx hy ne
    have a := facts x hx
    have b := facts y hy
    change slot x ≠ slot y
    unfold slot
    split <;> split <;> omega
  have cnt := third_slots n _ nd' (by
    intro x hx
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
    have := facts p hp
    unfold slot
    split <;> omega)
  rwa [List.length_map] at cnt

theorem witness_thirds (M s : ℕ) (D : ℤ) (ps : List ℕ) (u : ℕ → ℕ)
    (hd : 0 < D) (nd : ps.Nodup) (pr : ∀ p ∈ ps, p.Prime) (hi : ∀ p ∈ ps, (u p : ℤ) ≤ D) :
    3 * ((entries M D ps u).map (witness D)).sum ≤
      ((intervalList M s).map (siteWeight D ps u)).sum + 6*D := by
  let es := entries M D ps u
  let ws := (intervalList M s).map (siteWeight D ps u)
  have bound (e) (he : e ∈ es) : 0 ≤ witness D e ∧ witness D e ≤ D := by
    have g : good D e := actual_good hi e he
    unfold good at g
    unfold witness fee
    omega
  have w := actual_witnesses (M := M) (D := D) (z := u) s D D nd pr
    (fun e he _ => (bound e he).2) (fun e he _ => (bound e he).2)
  apply layer_thirds _ _ _ hd.le
  · intro v hv
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hv
    exact bound e he
  · intro v hv
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hv
    unfold siteWeight capped hinge
    omega
  · intro t ht
    let active := es.filter (fun e => decide (t ≤ witness D e))
    let n := (ws.filter (fun v => decide (t ≤ v))).length
    have ad : (active.map Entry.p).Nodup := (List.filter_sublist.map Entry.p).nodup w.distinct
    have cnt := thirds _ n ad (by
      intro p hp
      obtain ⟨e,he,rfl⟩ := List.mem_map.mp hp
      obtain ⟨m,l⟩ := List.mem_filter.mp he
      have many : (e.p:ℤ) ≤ n := w.many e m t ht (of_decide_eq_true l)
      exact ⟨pr _ (by rw [← entry_labels M D ps u]; exact List.mem_map_of_mem m),by omega⟩)
    rw [List.length_map] at cnt
    change 3 * layerCount (es.map (witness D)) t ≤ layerCount ws t + 6
    unfold layerCount
    rw [List.filter_map,List.length_map]
    exact_mod_cast cnt

end Erdos708.IntegralBound.Root

/-! ## Root Budget -/

namespace Erdos708.IntegralBound.Root
open Finset
noncomputable section

structure Allocation (A : Finset ℕ) (T : ℕ) (b : ℕ → ℕ) : Prop where
  divides : ∀ a ∈ A, b a ∣ a
  total : ∏ a ∈ A, b a = T

theorem allocate (A : Finset ℕ) (T : ℕ) (hd : T ∣ ∏ a ∈ A, a) :
    ∃ b, Allocation A T b := by
  induction A using Finset.induction_on generalizing T with
  | empty =>
    simp only [prod_empty,Nat.dvd_one] at hd
    exact ⟨fun _ => 1,by simp,by simp [hd]⟩
  | @insert a A ha ih =>
    rw [prod_insert ha] at hd
    obtain ⟨u,v,hu,hv,rfl⟩ := Nat.dvd_mul.mp hd
    obtain ⟨b,h⟩ := ih v hv
    refine ⟨Function.update b a u,?_,?_⟩
    · intro x hx
      rcases mem_insert.mp hx with rfl|m
      · simpa using hu
      · rw [Function.update_of_ne (show x ≠ a from fun e => ha (e ▸ m))]
        exact h.divides x m
    · rw [prod_insert ha,Function.update_self,← h.total]
      exact congrArg (u * ·) (prod_congr rfl fun x m =>
        Function.update_of_ne (show x ≠ a from fun e => ha (e ▸ m)) _ _)

theorem mass_product (A P : Finset ℕ) (z : ℕ → ℝ) (b : ℕ → ℕ)
    (pos : ∀ a ∈ A, 0 < b a) :
    mass P z (∏ a ∈ A, b a) = ∑ a ∈ A, mass P z (b a) := by
  induction A using Finset.induction_on with
  | empty => simp [mass]
  | @insert a A ha ih =>
    have tail := fun x hx => pos x (mem_insert_of_mem hx)
    rw [prod_insert ha,sum_insert ha,mass_mul P z (pos a (mem_insert_self _ _)).ne'
      (prod_pos tail).ne',ih tail]

theorem mass_mono (P : Finset ℕ) (z : ℕ → ℝ) (nn : ∀ p ∈ P, 0 ≤ z p)
    {d a : ℕ} (ap : 0 < a) (dv : d ∣ a) : mass P z d ≤ mass P z a := by
  obtain ⟨c,rfl⟩ := dv
  rw [mass_mul P z (Nat.pos_of_mul_pos_right ap).ne' (Nat.pos_of_mul_pos_left ap).ne']
  exact le_add_of_nonneg_right (sum_nonneg fun p hp => mul_nonneg (nn p hp) (by positivity))

def shortfall (A P : Finset ℕ) (z : ℕ → ℝ) (b : ℕ → ℕ) :=
  ∑ a ∈ A, max (2 - mass P z (b a)) 0

theorem Prices.budget {T M s n : ℕ} {z : ℕ → ℝ} {A : Finset ℕ} {b : ℕ → ℕ}
    (h : Prices T M s (g n) z) (alloc : Allocation A T b)
    (size : A.card = n) (sub : A ⊆ Ioc 0 M) :
    gap T.primeFactors z M s + stock T.primeFactors z M +
      shortfall A T.primeFactors z b ≤ (deficit n:ℝ) + fees T.primeFactors z := by
  let P := T.primeFactors
  have nn := fun p hp => (h.unit p hp).1
  have tr := transfer P z M s (fun _ hp => (Nat.mem_primeFactors.mp hp).1) nn h.scaled
  have ap := fun a ha => (mem_Ioc.mp (sub (a := a) ha)).1
  have tot : mass P z T = ∑ a ∈ A, mass P z (b a) := by
    rw [← alloc.total]
    exact mass_product A P z b (fun a ha => Nat.pos_of_dvd_of_pos (alloc.divides a ha) (ap a ha))
  have row (a) (ha : a ∈ A) :
      max (2 - mass P z (b a)) 0 + mass P z (b a) ≤ 2 + max (mass P z a - 2) 0 := by
    have m := mass_mono P z nn (ap a ha) (alloc.divides a ha)
    rw [← max_add_add_right]
    exact max_le (by linarith [le_max_right (mass P z a - 2) 0])
      (by linarith [le_max_left (mass P z a - 2) 0])
  have a := sum_le_sum row
  rw [sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,size,← tot] at a
  have c := sum_le_sum_of_subset_of_nonneg (f := fun i => max (mass P z i - 2) 0)
    sub (fun _ _ _ => le_max_right _ _)
  have d : 2*(n:ℝ) ≤ (deficit n:ℝ) + g n := by
    exact_mod_cast (show 2*n ≤ deficit n + g n by unfold deficit; omega)
  unfold shortfall
  unfold P at *
  linarith [h.lower]

end
end Erdos708.IntegralBound.Root

/-! ## Root Ledger -/

namespace Erdos708.IntegralBound.Root
open Finset
noncomputable section

private theorem scale_layer (D : ℤ) (hd : 0 < D) (v : ℤ) (w : ℝ)
    (e : (v:ℝ) = D*w) : (capped D v : ℝ) = D * layer w := by
  have dp : 0 ≤ (D:ℝ) := by exact_mod_cast hd.le
  simp only [capped,hinge,layer,Int.cast_min,Int.cast_max,Int.cast_sub,Int.cast_zero,e,
    mul_min_of_nonneg _ _ dp,mul_max_of_nonneg _ _ dp,mul_sub,mul_one,mul_zero]

theorem pure_le_stock (M : ℕ) (D : ℤ) (ps : List ℕ) (u : ℕ → ℕ) (p : ℕ) (w : ℝ)
    (hd : 0 < D) (m : p ∈ ps) (pr : p.Prime) (hi : (u p:ℤ) ≤ D)
    (e : (D:ℝ)*w = u p) :
    (D:ℝ) * pure p M w ≤ stockSum M D ps u p := by
  apply le_trans _ (Int.cast_le.mpr ((stock_parts_le M D ps u p hi).2 p m))
  let S := (Icc 1 M).filter (fun j => p^j ≤ M)
  let R := (List.range' 2 (M-1)).toFinset
  let f := fun j : ℕ => (D:ℝ) * layer (w*j)
  have dp : 0 < (D:ℝ) := by exact_mod_cast hd
  have one : f 1 = 0 := by
    have h : w ≤ 1 := le_of_mul_le_mul_left (by
      rw [e,mul_one]
      exact_mod_cast hi) dp
    simp [f,layer,max_eq_right (sub_nonpos.mpr h)]
  rw [pure,mul_sum,stockBase,← List.sum_toFinset _ (List.nodup_range' 1),Int.cast_sum]
  change (∑ j ∈ S, f j) ≤ ∑ j ∈ R, (stockTerm M D u p p j : ℝ)
  have erase : ∑ j ∈ S.erase 1, f j = ∑ j ∈ S, f j := by
    by_cases m1 : 1 ∈ S
    · simpa only [one,add_zero] using sum_erase_add S f m1
    · rw [erase_eq_of_notMem m1]
  rw [← erase]
  have sub : S.erase 1 ⊆ R := by
    intro j hj
    obtain ⟨ne,h⟩ := mem_erase.mp hj
    obtain ⟨i,fit⟩ := mem_filter.mp h
    have l := (mem_Icc.mp i).1
    exact List.mem_toFinset.mpr (mem_stock_range pr.two_le (by omega) fit)
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (f := fun j => (stockTerm M D u p p j:ℝ))
    sub (by
      intro j _ _
      change (0:ℝ) ≤ (stockTerm M D u p p j : ℝ)
      suffices v : 0 ≤ stockTerm M D u p p j by exact_mod_cast v
      simp only [stockTerm,capped,hinge]
      split <;> omega))
  apply sum_le_sum
  intro j h
  have fit := (mem_filter.mp (mem_erase.mp h).2).2
  rw [stockTerm,if_pos rfl,if_pos fit]
  exact (scale_layer D hd _ (w*j) (by
    rw [Int.cast_mul,Int.cast_natCast,Int.cast_natCast,← mul_assoc,e,mul_comm])).symm.le

def remaining (P : Finset ℕ) (M : ℕ) (D : ℤ) (u : ℕ → ℕ) :=
  ((entries M D P.toList u).map (residual D)).sum

def extraLoss (P : Finset ℕ) (z : ℕ → ℝ) (M : ℕ) := ∑ i ∈ twiceRepeated M, loss P z i

theorem extra_nonneg (P : Finset ℕ) (z : ℕ → ℝ) (M : ℕ) : 0 ≤ extraLoss P z M :=
  sum_nonneg fun i _ => loss_nonneg P z i

theorem split_budget (P : Finset ℕ) (M s : ℕ) (z : ℕ → ℝ) (D : ℤ) (u : ℕ → ℕ)
    (hd : 0 < D) (e : ∀ p ∈ P, (D:ℝ)*z p = u p)
    (pr : ∀ p ∈ P, p.Prime) (hi : ∀ p ∈ P, z p ≤ 1) :
    fees P z + remainder P z M + extraLoss P z M ≤ stock P z M + cost P z M s / 3 + 2 +
      (remaining P M D u : ℝ) / D := by
  have dp : 0 < (D:ℝ) := by exact_mod_cast hd
  have nd := P.nodup_toList
  have pl := fun p hp => pr p (mem_toList.mp hp)
  have up (p) (m : p ∈ P.toList) : (u p:ℤ) ≤ D := by
    have h := mem_toList.mp m
    have a : (u p:ℝ) ≤ D := by rw [← e p h]; exact mul_le_of_le_one_right dp.le (hi p h)
    exact_mod_cast a
  have cap (x : ℕ) : (siteCap D P.toList u x : ℝ) = D * hotCapped P z x := by
    unfold siteCap hotCapped
    rw [← List.sum_toFinset _ nd, toList_toFinset, Int.cast_sum, mul_sum]
    apply sum_congr rfl
    intro p hp
    rw [Int.cast_min,Int.cast_mul,Int.cast_natCast,Int.cast_natCast,
      mul_min_of_nonneg _ _ dp.le,mul_one,← mul_assoc,e p hp,mul_comm]
  have site (x : ℕ) : (siteWeight D P.toList u x:ℝ) = D * layer (hotCapped P z x) :=
    scale_layer _ hd _ _ (cap x)
  have st := double_budget M D P.toList u hd nd pl up
  rw [show List.range' 1 M = intervalList M 0 from rfl,CapShift.cap_interval_sum,zero_add,
    ← List.sum_toFinset _ nd,toList_toFinset] at st
  have stockLe : (∑ p ∈ P, (stockSum M D P.toList u p:ℝ)) + D * extraLoss P z M ≤ D * stock P z M := by
    have a := (Int.cast_le (R := ℝ)).mpr st
    simp only [Int.cast_add,Int.cast_sum,priceGap,Int.cast_sub,site,
      fun x => scale_layer _ hd _ _ (cast_price P z D u e x)] at a
    simpa only [stock,extraLoss,loss,mul_sum,mul_sub] using a
  let es := entries M D P.toList u
  have wit : 3 * (((es.map (witness D)).sum:ℤ):ℝ) ≤ D * cost P z M s + 6*(D:ℝ) := by
    have w := witness_thirds M s D P.toList u hd nd pl up
    rw [CapShift.cap_interval_sum] at w
    have a := (Int.cast_le (R := ℝ)).mpr w
    simpa only [Int.cast_mul,Int.cast_ofNat,Int.cast_add,Int.cast_sum,site,es,
      layer,cost,mul_sum] using a
  have sp := fee_split D es (actual_good up)
  have left : (D:ℝ) * (fees P z + remainder P z M) ≤
      ((es.map (fee D)).sum:ℝ) + (∑ p ∈ P, (stockSum M D P.toList u p:ℝ)) -
      ((es.map (first D)).sum:ℝ) := by
    unfold fees remainder es entries
    rw [List.map_map,List.map_map,← List.sum_toFinset _ nd,← List.sum_toFinset _ nd,
      toList_toFinset,Int.cast_sum,Int.cast_sum,← sum_add_distrib,mul_sum,
      ← sum_add_distrib,← sum_sub_distrib]
    apply sum_le_sum
    intro p hp
    have m := mem_toList.mpr hp
    have l := pure_le_stock M D P.toList u p _ hd m (pr p hp) (up p m) (e p hp)
    simp only [Function.comp_apply,first,fee,ledgerEntry,Int.cast_min,Int.cast_sub,
      Int.cast_natCast,mul_add,mul_max_of_nonneg _ _ dp.le,mul_sub,mul_one,mul_zero,e p hp]
    rcases le_total ((D:ℝ) - u p) (stockSum M D P.toList u p:ℝ) with h|h
    · rw [min_eq_left h]
      exact add_le_of_le_sub_left (max_le (by linarith) (by linarith))
    · rw [min_eq_right h,max_eq_right (by linarith)]
      linarith
  have a := congrArg (fun x : ℤ => (x:ℝ)) sp
  simp only [Int.cast_add] at a
  apply le_of_mul_le_mul_left _ dp
  rw [mul_add _ _ (_ / _),mul_div_cancel₀ _ dp.ne']
  change _ ≤ _ + ((es.map (residual D)).sum:ℝ)
  linarith

end
end Erdos708.IntegralBound.Root

/-! ## Root Balance -/

namespace Erdos708.IntegralBound.Root
open Finset Filter
noncomputable section

structure Data (n : ℕ) (A : Finset ℕ) (M s T : ℕ) (b : ℕ → ℕ)
    (z : ℕ → ℝ) (D : ℤ) (u : ℕ → ℕ) : Prop where
  demand : Demand A M s (g n) T
  alloc : Allocation A T b
  prices : Prices T M s (g n) z
  pos : 0 < D
  scale : ∀ p ∈ T.primeFactors, (D:ℝ)*z p = u p

variable {C n M s T : ℕ} {A : Finset ℕ} {b : ℕ → ℕ} {z : ℕ → ℝ} {D : ℤ} {u : ℕ → ℕ}

theorem Record.data (r : Record C n A M s) (hm : 2401 ≤ M) :
    ∃ T b z D u, Data n A M s T b z D u := by
  obtain ⟨T,d⟩ := r.demand
  obtain ⟨b,a⟩ := allocate A T d.divides
  obtain ⟨z,h⟩ := d.prices r.bound hm
  obtain ⟨D,u,p,e⟩ := h.scaled
  exact ⟨T,b,z,D,u,d,a,h,p,e⟩

def allowance (n M T : ℕ) (D : ℤ) (u : ℕ → ℕ) :=
  (deficit n:ℝ) + 2 + (remaining T.primeFactors M D u:ℝ) / D

/-- The retained part of the rounding inequality. No sieve or row
estimates enter this statement. -/
theorem Data.balance (a : Data n A M s T b z D u) (r : Record C n A M s) (hm : 2401 ≤ M) :
    gap T.primeFactors z M s / 3 + remainder T.primeFactors z M + extraLoss T.primeFactors z M +
      shortfall A T.primeFactors z b ≤ allowance n M T D u := by
  have p : ∀ q ∈ T.primeFactors, Nat.Prime q := fun _ h => (Nat.mem_primeFactors.mp h).1
  have hi := fun q h => (a.prices.unit q h).2
  have x := split_budget T.primeFactors M s z D u a.pos a.scale p hi
  have y := a.prices.budget a.alloc r.size (fun i h => mem_Ioc.mpr
    ⟨(show 0 < 2 by decide).trans_le (r.bound i h).1,(r.bound i h).2⟩)
  have l := comparison _ z M s hm p (a.demand.bound r.bound) hi a.prices.scaled
  unfold allowance
  linarith

theorem Data.low_le (a : Data n A M s T b z D u) (r : Record C n A M s) :
    ((low A T.primeFactors z).card:ℝ) ≤ 20 * shortfall A T.primeFactors z b := by
  let P := T.primeFactors
  have sub : low A P z ⊆ A := filter_subset _ _
  let f := fun i => max (2 - mass P z (b i)) 0
  have h : ∑ _i ∈ low A P z, (1:ℝ) ≤ ∑ i ∈ low A P z, 20 * f i := by
    apply sum_le_sum
    intro i hi
    obtain ⟨m,l⟩ := mem_filter.mp hi
    have t := mass_mono P z (fun q h => (a.prices.unit q h).1)
      ((show 0 < 2 by decide).trans_le (r.bound i m).1) (a.alloc.divides i m)
    unfold f
    linarith [le_max_left (2 - mass P z (b i)) 0]
  have le := sum_le_sum_of_subset_of_nonneg (f := f) sub (fun _ _ _ => le_max_right _ _)
  rw [← mul_sum,sum_const,nsmul_eq_mul,mul_one] at h
  exact h.trans (mul_le_mul_of_nonneg_left le (by norm_num))

/-- The estimates proved in RootSieve concern the residual after rounding, localization
of high prime powers, and the existence of the sieve lists. -/
def ResidualEstimates : Prop :=
  ∀ᶠ C : ℕ in atTop, ∀ n A M s, Record C n A M s → M < (2*n)^5 →
    ∀ T b z D u, Data n A M s T b z D u →
    ∃ (k L : ℕ) (B : ℕ → Finset ℕ),
      100 * k ≤ n.sqrt ∧
      (∀ p ∈ T.primeFactors, ∀ j : ℕ, p^j ≤ M → 33/20 < z p * j → M / p^j ≤ k) ∧
      Lists T.primeFactors z M s L B ∧
      40 * allowance n M T D u ≤ (n:ℝ) ∧
      1200 * (1 + (L:ℝ)^2) *
        (allowance n M T D u - shortfall A T.primeFactors z b) ≤ (n.sqrt:ℝ)

theorem priceEstimates_of_residual (h : ResidualEstimates) : PriceEstimates := by
  unfold PriceEstimates
  unfold ResidualEstimates at h
  filter_upwards [h,eventually_ge_atTop 49] with C hc big
  intro n A M s r narrow
  have sub : A ⊆ Ioc 0 M := fun i m => mem_Ioc.mpr
    ⟨(show 0 < 2 by decide).trans_le (r.bound i m).1,(r.bound i m).2⟩
  have sz := card_le_card sub
  rw [r.size,Nat.card_Ioc] at sz
  have t := (Nat.pow_le_pow_left big 2).trans r.big.le
  have hm : 2401 ≤ M := by omega
  obtain ⟨T,b,z,D,u,a⟩ := r.data hm
  obtain ⟨k,L,B,w,loc,ls,sm,sl⟩ := hc n A M s r narrow T b z D u a
  have pr : ∀ p ∈ T.primeFactors, Nat.Prime p := fun _ m => (Nat.mem_primeFactors.mp m).1
  have pm := a.demand.bound r.bound
  have cp := comparison _ z M s hm pr pm (fun p m => (a.prices.unit p m).2) a.prices.scaled
  have cost0 : 0 ≤ cost T.primeFactors z M s :=
    sum_nonneg fun _ _ => le_min zero_le_one (le_max_right _ _)
  have rem0 : 0 ≤ remainder T.primeFactors z M :=
    sum_nonneg fun _ _ => le_max_right _ _
  have bal := a.balance r hm
  have extra := extra_nonneg T.primeFactors z M
  have extraMul := mul_nonneg (sq_nonneg (L:ℝ)) extra
  have diff : 0 ≤ allowance n M T D u - shortfall A T.primeFactors z b := by linarith
  have aux := mul_nonneg (sq_nonneg (L:ℝ)) diff
  have aux' := mul_le_mul_of_nonneg_left bal (sq_nonneg (L:ℝ))
  have aux'' := mul_nonneg (sq_nonneg (L:ℝ)) rem0
  refine ⟨T.primeFactors,z,k,pr,a.prices.unit,loc,?_,w,?_,pm,a.prices.scaled,?_,L,B,ls,?_⟩
  · have l : 2 * ((low A T.primeFactors z).card:ℝ) ≤ n := by linarith [a.low_le r]
    exact_mod_cast l
  all_goals linarith

theorem squareRootLaw_of_balance (h : ResidualEstimates) : SquareRootLaw :=
  squareRootLaw_of_estimates (priceEstimates_of_residual h)

end
end Erdos708.IntegralBound.Root

/-! ## Root Localization -/

namespace Erdos708.IntegralBound.Root
open Finset Filter
open scoped Classical
noncomputable section

/-- The cofactor contains a second squared prime. Prices at the first
prime are ignored when measuring the cofactor. -/
def quiet (P : Finset ℕ) (z : ℕ → ℝ) (M p j : ℕ) :=
  (Ioc 0 (M/p^j)).filter fun d => mass (P.erase p) z d ≤ 1/2 ∧
    ∃ q : ℕ, q.Prime ∧ p ≠ q ∧ q^2 ∣ d

private theorem twice {q x : ℕ} (pr : q.Prime) (pos : 0 < x) (dv : q^2 ∣ x) :
    2 ≤ x.factorization q := by
  have h := (Nat.factorization_le_iff_dvd (pow_ne_zero 2 pr.ne_zero) pos.ne').mpr dv q
  simpa [pr.factorization_pow] using h

theorem quiet_scaled (P : Finset ℕ) (z : ℕ → ℝ) (M p j : ℕ)
    (m : p ∈ P) (pr : p.Prime) (unit : ∀ q ∈ P, 0 ≤ z q ∧ z q ≤ 1)
    (ε : ℝ) (he : 0 < ε) (le : ε ≤ 1/2) (high : 1+ε < z p * j) :
    ε * ((quiet P z M p j).card:ℝ) ≤ extraLoss P z M := by
  let U := quiet P z M p j
  let f := fun d => p^j*d
  have pp := pow_pos pr.pos j
  have j2 : 2 ≤ j := by
    have hi := (unit p m).2
    by_contra! lo
    rcases (show j = 0 ∨ j = 1 by omega) with rfl|rfl <;> norm_num at high <;> linarith
  have sub : U.image f ⊆ twiceRepeated M := by
    intro x hx
    obtain ⟨d,md,rfl⟩ := mem_image.mp hx
    obtain ⟨i,_,q,pq,ne,dv⟩ := mem_filter.mp md
    obtain ⟨dp,fit⟩ := mem_Ioc.mp i
    have pos : 0 < f d := Nat.mul_pos pp dp
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨pos,by
      unfold f
      rw [mul_comm]
      exact (Nat.le_div_iff_mul_le pp).mp fit⟩,
      p,q,ne,twice pr pos ((pow_dvd_pow p j2).trans (dvd_mul_right _ _)),
      twice pq pos (dv.trans (dvd_mul_left _ _))⟩
  have lower (d) (hd : d ∈ U) : ε ≤ loss P z (f d) := by
    obtain ⟨i,light,_⟩ := mem_filter.mp hd
    have dp := (mem_Ioc.mp i).1
    have away : mass (P.erase p) z (f d) = mass (P.erase p) z d := by
      unfold mass
      apply sum_congr rfl
      intro q hq
      simp [f,Nat.factorization_mul pp.ne' dp.ne',pr.factorization_pow,
        Ne.symm (mem_erase.mp hq).1]
    have cap : hotCapped P z (f d) ≤ 1/2 + 1 := by
      unfold hotCapped
      rw [← sum_erase_add _ _ m]
      exact add_le_add ((capped_le (P.erase p) z (f d)).trans (away.le.trans light)) (min_le_left _ _)
    have raw : 1+ε < mass P z (f d) := by
      have a := mass_mono P z (fun q h => (unit q h).1) (Nat.mul_pos pp dp) (dvd_mul_right (p^j) d)
      apply high.trans_le
      apply le_trans _ a
      unfold mass
      rw [← sum_erase_add _ _ m,pr.factorization_pow]
      simp only [Finsupp.single_eq_same]
      exact le_add_of_nonneg_left (sum_nonneg fun q h =>
        mul_nonneg (unit q (mem_erase.mp h).2).1 (by positivity))
    unfold loss layer
    have vp := (Nat.factorization_le_iff_dvd pp.ne' (Nat.mul_pos pp dp).ne').mpr
      (dvd_mul_right _ _) p
    rw [pr.factorization_pow,Finsupp.single_eq_same] at vp
    have pow := high.trans_le (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr vp) (unit p m).1)
    have diff : hotCapped P z (f d) + ε ≤ mass P z (f d) := by
      have t := capped_le (P.erase p) z (f d)
      unfold hotCapped mass at t ⊢
      rw [← sum_erase_add _ _ m,← sum_erase_add _ _ m]
      unfold f at *
      linarith [min_le_left (1:ℝ) (z p * ((p^j*d).factorization p:ℝ))]
    rw [le_sub_iff_add_le]
    apply le_min
    · linarith [min_le_right (1:ℝ) (max (hotCapped P z (f d)-1) 0),
        max_le (show hotCapped P z (f d)-1 ≤ 1/2 by linarith) (by norm_num : (0:ℝ) ≤ 1/2)]
    · apply le_trans _ (le_max_left _ _)
      have le := min_le_right (1:ℝ) (max (hotCapped P z (f d)-1) 0)
      rcases le_total (hotCapped P z (f d)-1) 0 with h|h
      · rw [max_eq_right h] at le ⊢
        linarith
      · rw [max_eq_left h] at le ⊢
        linarith
  have h := sum_le_sum_of_subset_of_nonneg (f := loss P z) sub (fun i _ _ => loss_nonneg P z i)
  rw [sum_image (show Set.InjOn f U from fun _ _ _ _ e => Nat.eq_of_mul_eq_mul_left pp e)] at h
  have cnt := (sum_le_sum lower).trans h
  rw [sum_const,nsmul_eq_mul] at cnt
  unfold extraLoss
  change ε * (U.card:ℝ) ≤ _
  linarith

theorem quiet_count (P : Finset ℕ) (z : ℕ → ℝ) (M p j : ℕ)
    (m : p ∈ P) (pr : p.Prime) (unit : ∀ q ∈ P, 0 ≤ z q ∧ z q ≤ 1)
    (high : 33/20 < z p * j) :
    ((quiet P z M p j).card:ℝ) ≤ 2 * extraLoss P z M := by
  have h := quiet_scaled P z M p j m pr unit (1/2) (by norm_num) le_rfl (by linarith)
  linarith

theorem Data.localize {C n M s T : ℕ} {A : Finset ℕ} {b : ℕ → ℕ}
    {z : ℕ → ℝ} {D : ℤ} {u : ℕ → ℕ} (a : Data n A M s T b z D u)
    (r : Record C n A M s) (hm : 2401 ≤ M)
    (p j K : ℕ) (m : p ∈ T.primeFactors) (high : 33/20 < z p * j)
    (density : M / p^j ≤ K * (quiet T.primeFactors z M p j).card) :
    ((M / p^j : ℕ):ℝ) ≤ 2 * K *
      (allowance n M T D u - shortfall A T.primeFactors z b) := by
  have pr : ∀ q ∈ T.primeFactors, Nat.Prime q := fun _ h => (Nat.mem_primeFactors.mp h).1
  have cnt := quiet_count _ z M p j m (pr p m) a.prices.unit high
  have cp := comparison _ z M s hm pr (a.demand.bound r.bound)
    (fun q h => (a.prices.unit q h).2) a.prices.scaled
  have cost0 : 0 ≤ cost T.primeFactors z M s :=
    sum_nonneg fun _ _ => le_min zero_le_one (le_max_right _ _)
  have rem0 : 0 ≤ remainder T.primeFactors z M :=
    sum_nonneg fun _ _ => le_max_right _ _
  have l : ((quiet T.primeFactors z M p j).card:ℝ) ≤ 2 *
      (allowance n M T D u - shortfall A T.primeFactors z b) := by
    linarith [a.balance r hm]
  have d := Nat.cast_le (α := ℝ) |>.mpr density
  rw [Nat.cast_mul] at d
  apply d.trans
  rw [mul_comm (2:ℝ) (K:ℝ),mul_assoc]
  exact mul_le_mul_of_nonneg_left l (Nat.cast_nonneg K)

end
end Erdos708.IntegralBound.Root

/-! ## Root Multiplicity -/

namespace Erdos708.IntegralBound.Root
open Finset Erdos708.FactorAllocation Erdos708.SelectedValuation
open Erdos708.MinAllocatedFactor Erdos708.MinimalSizeFromSource
open Erdos708.SmallPrimeSource Erdos708.QuantitativeMultiplicity
open Erdos708.ForcedReplacement

theorem variable_budget
    (A B : Finset ℕ) (M start D p n m : ℕ) (hm : 0 < m)
    (hp : p.Prime)
    (hA : ∀ a ∈ A, 2 ≤ a ∧ a ≤ M)
    (hAcard : A.card = n)
    (hDdiv : D ∣ ∏ a ∈ A, a)
    (hPdiv : p ∣ D)
    (hBI : B ⊆ Ioc start (start+M))
    (hBcard : B.card ≤ m)
    (hTcover : D/p ∣ ∏ b ∈ B, b)
    (hFailure : ∀ C : Finset ℕ, C ⊆ Ioc start (start+M) →
      C.card ≤ m → ¬D ∣ ∏ c ∈ C, c) :
    M^m < (p*D.factorization p)^m * M^n := by
  have hprodApos : 0 < ∏ a ∈ A, a := by
    apply Finset.prod_pos
    intro a ha
    have h := hA a ha
    omega
  have hDpos : 0 < D := by
    by_contra h
    have hz : D = 0 := by omega
    subst D
    have hzero : (∏ a ∈ A, a) = 0 := by simpa using hDdiv
    omega
  have hTpPos : 0 < D/p :=
    Nat.div_pos (Nat.le_of_dvd hDpos hPdiv) hp.pos
  have hDfact : D = p*(D/p) := by
    calc
      D = (D/p)*p := (Nat.div_mul_cancel hPdiv).symm
      _ = p*(D/p) := Nat.mul_comm _ _
  have hEp : 0 < D.factorization p := by
    have hpPow : p^1 ∣ D := by simpa using hPdiv
    exact (hp.pow_dvd_iff_le_factorization hDpos.ne').mp hpPow
  have hBexact : B.card = m :=
    divisor_cover_has_exact_size A B M start D p (m)
      hp hA hDdiv hPdiv hBI hBcard hTcover hFailure
  have hBnonempty : B.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨w,hw⟩ := hBnonempty
  have hBpos : ∀ b ∈ B, 0 < b := by
    intro b hb
    have h := Finset.mem_Ioc.mp (hBI hb)
    omega
  obtain ⟨allocated,halloc,hprod⟩ :=
    allocate_divisor_to_sites B (D/p) hTpPos hTcover
  have hallocpos : ∀ b ∈ B, 0 < allocated b := by
    intro b hb
    exact (halloc b hb).1
  have hallocDvd : ∀ b ∈ B, allocated b ∣ b := by
    intro b hb
    exact (halloc b hb).2
  have hfact : D = p * ∏ b ∈ B, allocated b := by
    rw [hprod]
    exact hDfact
  have hBadB : ¬D ∣ ∏ b ∈ B, b :=
    hFailure B hBI (by omega)
  have hexact : (∑ b ∈ B, b.factorization p) =
      D.factorization p - 1 :=
    exact_prime_deficit B p D hp allocated hBpos
      hallocpos hallocDvd hfact hBadB
  have hFailureB : ∀ C : Finset ℕ, C ⊆ Ioc start (start+M) →
      C.card ≤ B.card → ¬D ∣ ∏ c ∈ C, c := by
    intro C hc hcard
    apply hFailure C hc
    omega
  obtain ⟨b,hb,hmin,hpower⟩ :=
    exists_min_allocated_factor B allocated ⟨w,hw⟩
  have hSourceBound : (∏ a ∈ A, a) ≤ M^(n) := by
    simpa only [hAcard] using source_product_le_power A M
      (fun a ha => (hA a ha).2)
  have hDle : D ≤ ∏ a ∈ A, a :=
    Nat.le_of_dvd hprodApos hDdiv
  have hbudget : p*allocated b^(m) ≤ M^(n) := by
    calc
      p*allocated b^(m) = p*allocated b^B.card := by rw [hBexact]
      _ ≤ p*(∏ x ∈ B, allocated x) := Nat.mul_le_mul_left p hpower
      _ = D := hfact.symm
      _ ≤ ∏ a ∈ A, a := hDle
      _ ≤ M^(n) := hSourceBound
  have hforce : M < (p*allocated b)*(D.factorization p) :=
    forced_integer_product_bound start M D (D.factorization p) p b
      hp hEp B hBI hb allocated (hallocpos b hb)
      hallocDvd (by rw [←hfact]) hFailureB hexact
  have strict := Nat.pow_lt_pow_left hforce hm.ne'
  have bound := (Nat.le_mul_of_pos_left _ hp.pos).trans hbudget
  apply strict.trans_le
  rw [mul_right_comm p, mul_pow]
  exact Nat.mul_le_mul_left _ bound

variable {C n M s T : ℕ} {A : Finset ℕ}

theorem Demand.power (d : Demand A M s (g n) T) (r : Record C n A M s)
    (gm : 1 < g n) (p : ℕ) (m : p ∈ T.primeFactors) :
    M^(g n-1) < (p*T.factorization p)^(g n-1) * M^n := by
  obtain ⟨pr,dv,_⟩ := Nat.mem_primeFactors.mp m
  obtain ⟨B,i,h,sz⟩ := d.minimal (T/p) (Nat.div_dvd_of_dvd dv) (Nat.div_lt_self d.pos pr.one_lt)
  apply variable_budget A B M s T p n (g n-1) (by omega) pr r.bound r.size d.divides dv i
    (by omega) h
  intro X sub small div
  have := d.lower X sub div
  omega

theorem Record.margin (r : Record C n A M s) (hc : 600 ≤ C) :
    n ≤ g n - 1 ∧ (M^(deficit n+1))^19 ≤ 2^(g n-1) := by
  let t := n.sqrt
  have e : C * deficit n ≤ t := Nat.le_sqrt.mpr (by rw [← sq]; exact r.fails.le)
  have dp := deficit_pos n r.pos
  have l := (Nat.mul_le_mul_right (deficit n) hc).trans e
  have sqt : t*t ≤ n := Nat.sqrt_le n
  have high : 600 ≤ t := by omega
  have tn : t ≤ n := (Nat.le_mul_of_pos_left _ (by omega : 0 < t)).trans sqt
  have gn : n ≤ g n - 1 := by unfold deficit at l; omega
  refine ⟨gn,?_⟩
  have sm : 2*n ≤ 2^(3*t) := by
    have a : t+1 ≤ 2^t := Nat.lt_two_pow_self
    have b : n < (t+1)*(t+1) := Nat.lt_succ_sqrt n
    calc
      2*n ≤ 2^t * (2^t * 2^t) := Nat.mul_le_mul (by omega) (b.le.trans (Nat.mul_le_mul a a))
      _ = _ := by rw [← pow_add,← pow_add,show t+(t+t) = 3*t by omega]
  have m := (r.narrow (by omega)).le.trans (Nat.pow_le_pow_left sm 5)
  apply le_trans (Nat.pow_le_pow_left (Nat.pow_le_pow_left m (deficit n+1)) 19)
  rw [← pow_mul,← pow_mul,← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  have v := Nat.mul_le_mul_left t (show 285*(deficit n+1) ≤ t by omega)
  nlinarith

theorem Demand.window (d : Demand A M s (g n) T) (r : Record C n A M s)
    (hc : 600 ≤ C) (p : ℕ) (hp : p ∈ T.primeFactors) :
    M^(g n-1) < ((p*T.factorization p)^2)^(g n-1) * M^(deficit n+1) := by
  have gn := (r.margin hc).1
  have pos := r.pos
  have mp := (r.bound M r.top).1
  have v := Nat.pow_lt_pow_left (d.power r (by omega) p hp) (show 2 ≠ 0 by decide)
  rw [mul_pow,← pow_mul,← pow_mul,← pow_mul] at v
  apply (mul_lt_mul_iff_left₀ (pow_pos (by omega : 0 < M) (g n-1))).mp
  have eq : (g n-1)+(deficit n+1) = n*2 := by
    have := g_lt_two_mul_unconditional n pos
    unfold deficit
    omega
  rw [← pow_add,← pow_mul,mul_assoc, mul_comm (M^(deficit n+1)),← pow_add,eq,
    ← two_mul, mul_comm 2 (g n-1)]
  exact v

theorem Demand.exponent (d : Demand A M s (g n) T) (r : Record C n A M s)
    (hc : 600 ≤ C) (p : ℕ) (hp : p ∈ T.primeFactors)
    (good : 2 ≤ T.factorization p ∨ M < p*p) :
    M^19 < T.factorization p ^ 40 * p ^ 38 := by
  have ep : 0 < T.factorization p := ((Nat.mem_primeFactors.mp hp).1.pow_dvd_iff_le_factorization d.pos.ne').mp (by simpa using (Nat.mem_primeFactors.mp hp).2.1 : p^1 ∣ T)
  rcases good with h|h
  · have v := Nat.pow_lt_pow_left (d.window r hc p hp) (show 19 ≠ 0 by decide)
    rw [mul_pow] at v
    have sm := (r.margin hc).2.trans (Nat.pow_le_pow_left h (g n-1))
    have a := v.trans_le (Nat.mul_le_mul_left _ sm)
    by_contra! no
    apply a.not_ge
    rw [pow_right_comm M, pow_right_comm ((p*T.factorization p)^2),← mul_pow]
    apply Nat.pow_le_pow_left
    apply le_trans _ no
    have b := Nat.pow_le_pow_right ep (show 39 ≤ 40 by decide)
    convert Nat.mul_le_mul_right (p^38) b using 1
    ring
  · apply lt_of_lt_of_le (Nat.pow_lt_pow_left h (show 19 ≠ 0 by decide))
    rw [← sq,← pow_mul]
    exact Nat.le_mul_of_pos_left _ (pow_pos ep _)

end Erdos708.IntegralBound.Root

/-! ## Root Rows -/

namespace Erdos708.IntegralBound.Root
open Finset
noncomputable section

def fringe (T M : ℕ) := T.primeFactors.filter fun p => T.factorization p = 1 ∧ p*p ≤ M

def penalty (T M : ℕ) (D : ℤ) (p : ℕ) : ℕ :=
  if p ∈ fringe T M then 3*D.toNat else 0

variable {C n M s T : ℕ} {A : Finset ℕ} {D : ℤ} {u c : ℕ → ℕ}

theorem Demand.row (d : Demand A M s (g n) T) (r : Record C n A M s)
    (hc : 600 ≤ C) (big : 2401 ≤ M) (pos : 0 < D)
    (up : ∀ p ∈ T.primeFactors, (u p:ℤ) ≤ D)
    (share : ∀ p ∈ T.primeFactors, (↑(T.factorization p * c p) : ℤ) =
      residual D (ledgerEntry M D (primesOf T) u p))
    (xs : List ℕ) (sub : xs ⊆ primesOf T) (size : product xs ≤ M) :
    ((xs.map c).sum:ℤ) ≤ max (2*D - ((xs.map u).sum:ℤ)) 0 +
      ((xs.map (penalty T M D)).sum:ℤ) := by
  let es := entries M D (primesOf T) u
  have pr : ∀ p ∈ primesOf T, Nat.Prime p := fun _ hp =>
    (Nat.mem_primeFactors.mp (mem_toList.mp hp)).1
  have zp := fun p hp => up p (mem_toList.mp hp)
  have hg : ∀ e ∈ es, good D e := actual_good zp
  have h : LedgerBounds M D es u c T.factorization :=
    actual_ledger c T.factorization T.primeFactors.nodup_toList pr zp (fun p hp => share p (mem_toList.mp hp))
  have goodRow (ys : List ℕ) (i : ys ⊆ primesOf T) (fit : product ys ≤ M)
      (regular : ∀ p ∈ ys, p ∉ fringe T M) :
      ((ys.map c).sum:ℤ) ≤ max (2*D - ((ys.map u).sum:ℤ)) 0 := by
    have ok : ∀ p ∈ ys, FactorOK M D.toNat u c T.factorization p := by
      intro p hp
      have m := mem_toList.mp (i hp)
      have prime := pr p (i hp)
      have ep : 1 ≤ T.factorization p := (prime.pow_dvd_iff_le_factorization d.pos.ne').mp
        (by simpa using (Nat.mem_primeFactors.mp m).2.1 : p^1 ∣ T)
      have ex := d.exponent r hc p m (by
        by_contra! bad
        exact regular p hp (mem_filter.mpr ⟨m,by omega,bad.2⟩))
      have mem : ledgerEntry M D (primesOf T) u p ∈ es := List.mem_map_of_mem (i hp)
      exact ledger_factor big h _ mem (hg _ mem) ⟨prime.two_le,prime.eq_two_or_odd⟩ ex
    have test : Tests M D.toNat u c T.factorization ys := by
      intro p hp zs iz hm
      let e := ledgerEntry M D (primesOf T) u p
      have he : e ∈ es := List.mem_map_of_mem (i hp)
      have sb : zs ⊆ es.map Entry.p := by
        rw [show es.map Entry.p = primesOf T from entry_labels _ _ _ _]
        exact fun _ m => i (iz m)
      obtain ⟨V,hs,hd⟩ := h.cofactor e he zs sb hm
      have ht := residual_test D _ V e (hg e he) hs hd
      have eq := share p (mem_toList.mp (i hp))
      change residual D e ≤ max (2*D - (u p:ℤ) - _) 0 at ht
      change _ = residual D e at eq
      omega
    have := row_cost M D.toNat u c T.factorization ys big ok fit test
    omega
  induction l : xs.length using Nat.strongRecOn generalizing xs with
  | ind k ih =>
    by_cases reg : ∀ p ∈ xs, p ∉ fringe T M
    · exact (goodRow xs sub size reg).trans (le_add_of_nonneg_right (by positivity))
    push Not at reg
    obtain ⟨p,hp,m⟩ := reg
    have perm := List.perm_cons_erase hp
    have sm : product (xs.erase p) ≤ M := by
      rw [product_perm perm,product] at size
      exact (Nat.le_mul_of_pos_left _ (pr p (sub hp)).pos).trans size
    have prev := ih (xs.erase p).length (by rw [List.length_erase_of_mem hp]; have := List.length_pos_of_mem hp; omega)
      (xs.erase p) (fun _ hq => sub (List.mem_of_mem_erase hq)) sm rfl
    have cp := share p (mem_filter.mp m).1
    rw [(mem_filter.mp m).2.1,one_mul] at cp
    have he : ledgerEntry M D (primesOf T) u p ∈ es := List.mem_map_of_mem (sub hp)
    have g := hg _ he
    unfold good at g
    unfold residual fee at cp
    have pp : penalty T M D p = 3*D.toNat := if_pos m
    rw [(perm.map c).sum_eq,(perm.map (penalty T M D)).sum_eq]
    simp only [List.map_cons,List.sum_cons,pp,Int.natCast_add]
    omega

end
end Erdos708.IntegralBound.Root

/-! ## Root Residual -/

namespace Erdos708.IntegralBound.Root
open Finset
noncomputable section

theorem factor_price (P : Finset ℕ) (x : ℕ) (sub : x.primeFactorsList ⊆ P.toList)
    (u : ℕ → ℕ) (z : ℕ → ℝ) (D : ℤ) (e : ∀ p ∈ P, (D:ℝ)*z p = u p) :
    ((x.primeFactorsList.map u).sum:ℝ) = D * mass P z x := by
  rw [← cast_price P z D u e]
  have h := price_count_sum P.toList u _ P.nodup_toList sub
  simp only [Nat.primeFactorsList_count_eq] at h
  unfold totalPrice
  rw [h,Int.cast_natCast]

private theorem factor_cost (P : Finset ℕ) (x : ℕ) (sub : x.primeFactorsList ⊆ P.toList)
    (u : ℕ → ℕ) :
    ((x.primeFactorsList.map u).sum:ℝ) = mass P (fun p => (u p:ℝ)) x := by
  simpa using factor_price P x sub u (fun p => (u p:ℝ)) 1 (by simp)

theorem factor_prod (x : ℕ) (h : 0 < x) : product x.primeFactorsList = x := by
  have e (l : List ℕ) : product l = l.prod := by
    induction l with
    | nil => rfl
    | cons a l ih => simp [product,ih]
  rw [e,Nat.prod_primeFactorsList h.ne']

variable {C n M s T : ℕ} {A : Finset ℕ} {b : ℕ → ℕ} {z : ℕ → ℝ} {D : ℤ} {u : ℕ → ℕ}

theorem penalty_mass (M T : ℕ) (D : ℤ) (dp : 0 < D) :
    mass T.primeFactors (fun p => (penalty T M D p : ℝ)) T =
      3 * D * ((fringe T M).card:ℝ) := by
  unfold mass
  rw [← sum_subset (show fringe T M ⊆ T.primeFactors from filter_subset _ _) (by
    intro p _ hp
    simp [penalty,hp])]
  calc
    _ = ∑ _p ∈ fringe T M, 3*(D:ℝ) := by
      apply sum_congr rfl
      intro p hp
      have e := (mem_filter.mp hp).2.1
      simp [penalty,hp,e]
      exact_mod_cast Int.toNat_of_nonneg dp.le
    _ = _ := by simp [mul_comm]

theorem Data.residual_bound (a : Data n A M s T b z D u) (r : Record C n A M s)
    (hc : 600 ≤ C) (big : 2401 ≤ M) :
    (remaining T.primeFactors M D u : ℝ) / D ≤
      shortfall A T.primeFactors z b + 3 * ((fringe T M).card:ℝ) := by
  let P := T.primeFactors
  have dp : 0 < (D:ℝ) := by exact_mod_cast a.pos
  have ep (p) (hp : p ∈ primesOf T) : 0 < T.factorization p := by
    obtain ⟨pr,dv,_⟩ := Nat.mem_primeFactors.mp (mem_toList.mp hp)
    exact (pr.pow_dvd_iff_le_factorization a.demand.pos.ne').mp (by simpa using dv : p^1 ∣ T)
  obtain ⟨L,lp,clear⟩ := clear_residuals M T D (primesOf T) u ep
  let H := (L:ℤ)*D
  let v := fun p => L*u p
  have pos : 0 < H := Int.mul_pos (by exact_mod_cast lp) a.pos
  have scale (p) (m : p ∈ P) : (H:ℝ)*z p = v p := by
    simp only [H,v,Int.cast_mul,Int.cast_natCast,mul_assoc,a.scale p m,Nat.cast_mul]
  have hi (p) (m : p ∈ P) : (v p:ℤ) ≤ H := by
    have t : (v p:ℝ) ≤ H := by
      rw [← scale p m]
      exact mul_le_of_le_one_right (by exact_mod_cast pos.le) (a.prices.unit p m).2
    exact_mod_cast t
  let c := fun p => (residual H (ledgerEntry M H (primesOf T) v p)).toNat / T.factorization p
  have share (p) (m : p ∈ P) : (↑(T.factorization p * c p):ℤ) =
      residual H (ledgerEntry M H (primesOf T) v p) := by
    unfold c
    rw [Nat.mul_div_cancel' (clear p (mem_toList.mpr m))]
    exact Int.toNat_of_nonneg (le_max_right _ _)
  have pay : mass P (fun p => (c p:ℝ)) T = (L:ℝ) * (remaining P M D u:ℝ) := by
    unfold mass remaining entries
    rw [List.map_map,← List.sum_toFinset _ P.nodup_toList,toList_toFinset,Int.cast_sum,mul_sum]
    apply sum_congr rfl
    intro p m
    have t := share p m
    unfold H v at t
    rw [scale_residual] at t
    rw [mul_comm]
    have h := congrArg (fun x : ℤ => (x:ℝ)) t
    simp only [Int.cast_natCast,Int.cast_mul,Nat.cast_mul] at h
    exact h
  have bp (x) (m : x ∈ A) := Nat.pos_of_dvd_of_pos (a.alloc.divides x m)
    ((show 0 < 2 by decide).trans_le (r.bound x m).1)
  have row (x) (m : x ∈ A) :
      mass P (fun p => (c p:ℝ)) (b x) ≤
      (H:ℝ)*max (2-mass P z (b x)) 0 + mass P (fun p => (penalty T M H p:ℝ)) (b x) := by
    have sub : (b x).primeFactorsList ⊆ primesOf T := by
      intro p hp
      obtain ⟨pr,dv⟩ := (Nat.mem_primeFactorsList (bp x m).ne').mp hp
      have div : b x ∣ T := by rw [← a.alloc.total]; exact dvd_prod_of_mem b m
      exact mem_toList.mpr ((Nat.mem_primeFactors_of_ne_zero a.demand.pos.ne').mpr ⟨pr,dv.trans div⟩)
    have fit := (Nat.le_of_dvd ((show 0 < 2 by decide).trans_le (r.bound x m).1)
      (a.alloc.divides x m)).trans (r.bound x m).2
    have t := a.demand.row r hc big pos hi share _ sub (by rwa [factor_prod _ (bp x m)])
    have w := (Int.cast_le (R := ℝ)).mpr t
    simp only [Int.cast_natCast,Int.cast_add,Int.cast_max,Int.cast_sub,Int.cast_mul,
      Int.cast_ofNat,Int.cast_zero,factor_price P _ sub v z H scale,factor_cost P _ sub c,
      factor_cost P _ sub (penalty T M H)] at w
    rw [mul_max_of_nonneg _ _ (by exact_mod_cast pos.le : 0 ≤ (H:ℝ)),mul_sub,mul_zero,mul_comm (H:ℝ) 2]
    exact w
  have total (w : ℕ → ℝ) : ∑ x ∈ A, mass P w (b x) = mass P w T :=
    (mass_product A P w b bp).symm.trans (congrArg _ a.alloc.total)
  have h := sum_le_sum row
  rw [total,sum_add_distrib,← mul_sum,total,pay,penalty_mass M T H pos] at h
  apply (div_le_iff₀ dp).mpr
  apply le_of_mul_le_mul_left _ (by exact_mod_cast lp : 0 < (L:ℝ))
  unfold H at h
  rw [Int.cast_mul,Int.cast_natCast] at h
  unfold shortfall
  exact h.trans (by apply le_of_eq; ring)

end
end Erdos708.IntegralBound.Root
