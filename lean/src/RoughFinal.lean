import RootSieve

/-!
# Bounded overlap and the unrestricted square-root law
-/

/-! ## Rough Band -/

namespace Erdos708.IntegralBound.Root
open Finset Filter Real
noncomputable section
open scoped Classical

def reciprocals (S : Finset ℕ) := ∑ p ∈ S, (1:ℝ)/p

theorem rec_cover (S T U : Finset ℕ) (sub : S ⊆ T ∪ U) :
    reciprocals S ≤ reciprocals T + reciprocals U := by
  unfold reciprocals
  refine (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity)).trans ?_
  have h := sum_union_inter (s₁ := T) (s₂ := U) (f := fun p : ℕ => (1:ℝ)/p)
  linarith [sum_nonneg (s := T ∩ U) (f := fun p : ℕ => (1:ℝ)/p) (fun _ _ => by positivity)]

theorem band_constant (D : ℕ) : ∃ B : ℕ, ∀ Z T : ℕ, 1 ≤ Z → T < (Z+1)^D →
    reciprocals (Nat.primesLE T \ Nat.primesLE Z) ≤ B := by
  obtain ⟨b,h⟩ := eventually_atTop.mp harmonic_tail
  obtain ⟨c,hc⟩ := exists_nat_gt (reciprocals (Nat.primesLE b))
  refine ⟨c+1+D,?_⟩
  intro Z T zp hi
  let t := max b (Z+1)
  have tp : 1 ≤ t := by unfold t; omega
  have v (i : ℕ) : reciprocals (Nat.primesLE (t^(i+1)) \ Nat.primesLE Z) ≤ (c:ℝ)+1+i := by
    induction i with
    | zero =>
      rw [pow_one]
      refine (rec_cover _ (Nat.primesLE b) {Z+1} ?_).trans ?_
      · intro p m
        obtain ⟨a,o⟩ := mem_sdiff.mp m
        obtain ⟨l,pr⟩ := Nat.mem_primesLE.mp a
        have no : ¬ p ≤ Z := fun le => o (Nat.mem_primesLE.mpr ⟨le,pr⟩)
        rw [mem_union,mem_singleton]
        unfold t at l
        by_cases e : p ≤ b
        · exact Or.inl (Nat.mem_primesLE.mpr ⟨e,pr⟩)
        exact Or.inr (by omega)
      simp only [reciprocals,sum_singleton,Nat.cast_zero,add_zero] at *
      exact add_le_add hc.le (div_le_self (by norm_num) (by exact_mod_cast Nat.succ_pos Z))
    | succ i ih =>
      let u := t^(i+1)
      have tu : t ≤ u := Nat.le_self_pow (by omega) _
      have r := h u ((le_max_left _ _).trans tu)
      refine (rec_cover _ (Nat.primesLE u \ Nat.primesLE Z)
        (Nat.primesLE (u*u) \ Nat.primesLE u) ?_).trans ?_
      · intro p m
        obtain ⟨l,o⟩ := mem_sdiff.mp m
        obtain ⟨pz,pr⟩ := Nat.mem_primesLE.mp l
        rw [pow_succ] at pz
        by_cases e : p ∈ Nat.primesLE u
        · exact mem_union.mpr (Or.inl (mem_sdiff.mpr ⟨e,o⟩))
        exact mem_union.mpr (Or.inr (mem_sdiff.mpr
          ⟨Nat.mem_primesLE.mpr ⟨pz.trans (Nat.mul_le_mul_left u tu),pr⟩,e⟩))
      push_cast
      unfold reciprocals at *
      linarith
  have e := hi.le.trans ((Nat.pow_le_pow_left (le_max_right b (Z+1)) D).trans
    (Nat.pow_le_pow_right tp (Nat.le_succ D)))
  refine (sum_le_sum_of_subset_of_nonneg (f := fun p : ℕ => (1:ℝ)/p)
    (t := Nat.primesLE (t^(D+1)) \ Nat.primesLE Z) ?_ (fun _ _ _ => by positivity)).trans ?_
  · intro p m
    obtain ⟨l,o⟩ := mem_sdiff.mp m
    exact mem_sdiff.mpr ⟨Nat.mem_primesLE.mpr ⟨(Nat.mem_primesLE.mp l).1.trans e,
      (Nat.mem_primesLE.mp l).2⟩,o⟩
  push_cast
  exact v D

end
end Erdos708.IntegralBound.Root

/-! ## Rough Count -/

namespace Erdos708.IntegralBound.Root
open Finset Filter Real
noncomputable section
open scoped Classical

def divHits (S : Finset ℕ) (y : ℕ) := (S.filter (fun p => p ∣ y)).card

theorem hit_bound (L Z s N : ℕ) (sv : SieveRange L) (zp : 1 ≤ Z) (S : Finset ℕ)
    (ok : ∀ p ∈ S, Nat.Prime p ∧ Z < p ∧ p*Z^L ≤ N) :
    (∑ y ∈ sift Z s N, (divHits S y:ℝ)) ≤ 4*N*volume Z*reciprocals S := by
  have eq : ∀ y, (divHits S y:ℝ) = ∑ p ∈ S, if p ∣ y then (1:ℝ) else 0 := by
    intro y
    rw [← sum_filter]
    simp [divHits]
  simp_rw [eq]
  rw [sum_comm,reciprocals,mul_sum]
  apply sum_le_sum
  intro p m
  obtain ⟨pr,l,h⟩ := ok p m
  rw [← sum_filter,sift_mul _ _ _ _ pr l,sum_const,nsmul_eq_mul,mul_one]
  have e := (Nat.le_div_iff_mul_le pr.pos).mpr (by rw [mul_comm];exact h : Z^L*p ≤ N)
  have v := (sv Z (s/p) (lengthQ s N p) zp (e.trans (lengthQ_bounds s N p pr.pos).1)).2
  have u : (1:ℝ) ≤ (N:ℝ)/p := by
    rw [le_div_iff₀ (by have := pr.pos; positivity),one_mul]
    exact_mod_cast (Nat.le_mul_of_pos_right p (pow_pos zp L)).trans h
  have b : (lengthQ s N p:ℝ) ≤ 2*((N:ℝ)/p) := by
    linarith [(abs_le.mp (lengthQ_real s N p pr.pos)).2]
  refine (Nat.cast_le.mpr card_image_le).trans (v.trans ?_)
  linarith [mul_le_mul_of_nonneg_right b (vol_pos Z).le,show (N:ℝ)/p=N*(1/(p:ℝ)) by ring,
    show 2*((N:ℝ)/p)*volume Z=2*N*volume Z*(1/(p:ℝ)) by ring]

theorem many_good (L Z s N B : ℕ) (sv : SieveRange L) (zp : 1 ≤ Z) (n : Z^L ≤ N)
    (F G : Finset ℕ) (f : ∀ p ∈ F, Nat.Prime p ∧ Z < p ∧ p*Z^L ≤ N)
    (g : ∀ p ∈ G, Nat.Prime p ∧ Z < p ∧ p*Z^L ≤ N)
    (rf : reciprocals F ≤ 1/32) (rg : reciprocals G ≤ B)
    (Q : Finset ℕ) (keep : ∀ y ∈ sift Z s N, divHits F y = 0 → divHits G y ≤ 32*B → y ∈ Q) :
    (N:ℝ)*volume Z ≤ 4*Q.card := by
  let X := sift Z s N
  let c : ℝ := 32*(B:ℝ)+1
  have cp : 0 < c := by unfold c; positivity
  have h : (∑ _y ∈ X, c) ≤ ∑ y ∈ X,
      ((if y ∈ Q then c else 0) + c*(divHits F y:ℝ) + divHits G y) := by
    apply sum_le_sum
    intro y m
    by_cases q : y ∈ Q
    · rw [if_pos q]
      linarith [mul_nonneg cp.le (Nat.cast_nonneg (α := ℝ) (divHits F y))]
    rw [if_neg q]
    by_cases a : divHits F y = 0
    · have b : 32*B+1 ≤ divHits G y := by
        by_contra! bad
        exact q (keep y m a (by omega))
      have d : 32*(B:ℝ)+1 ≤ divHits G y := by exact_mod_cast b
      unfold c
      rw [a,Nat.cast_zero]
      linarith
    have v : (1:ℝ) ≤ divHits F y := by exact_mod_cast (show 1 ≤ divHits F y by omega)
    linarith [mul_le_mul_of_nonneg_left v cp.le]
  rw [sum_const,nsmul_eq_mul,sum_add_distrib,sum_add_distrib,← sum_filter,sum_const,
    nsmul_eq_mul,← mul_sum] at h
  have u : ((X.filter (· ∈ Q)).card:ℝ) ≤ Q.card := by
    exact_mod_cast card_le_card (show X.filter (· ∈ Q) ⊆ Q from fun _ m => (mem_filter.mp m).2)
  have v := vol_pos Z
  have r := (hit_bound L Z s N sv zp F f).trans (mul_le_mul_of_nonneg_left rf (by positivity))
  have w := (hit_bound L Z s N sv zp G g).trans (mul_le_mul_of_nonneg_left rg (by positivity))
  have d : 4*N*volume Z*B ≤ (N:ℝ)*volume Z*c/8 := by
    unfold c
    linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) N) v.le]
  apply le_of_mul_le_mul_right _ cp
  unfold X at *
  linarith [mul_le_mul_of_nonneg_right (sv Z s N zp n).1 cp.le,
    mul_le_mul_of_nonneg_left r cp.le,mul_le_mul_of_nonneg_right u cp.le]

end
end Erdos708.IntegralBound.Root

/-! ## Rough Sites -/

namespace Erdos708.IntegralBound.Root
open Finset Filter Real
noncomputable section
open scoped Classical

def middleSet (Z T : ℕ) := Nat.primesLE T \ Nat.primesLE Z

theorem mid_mem {p Z T : ℕ} :
    p ∈ middleSet Z T ↔ Nat.Prime p ∧ Z < p ∧ p ≤ T := by
  unfold middleSet
  rw [Finset.mem_sdiff,Nat.mem_primesLE,Nat.mem_primesLE]
  grind

theorem few_divisors (a Z T D : ℕ) (ap : 0 < a) (sm : a < (Z+1)^D) :
    divHits (middleSet Z T) a ≤ D := by
  let S := (middleSet Z T).filter (fun p => p ∣ a)
  have sub : S ⊆ a.primeFactors := by
    intro p m
    obtain ⟨u,d⟩ := mem_filter.mp m
    exact Nat.mem_primeFactors.mpr ⟨(mid_mem.mp u).1,d,ap.ne'⟩
  have l : (Z+1)^S.card ≤ ∏ p ∈ S, p := by
    rw [← prod_const]
    exact prod_le_prod' fun p m => (mid_mem.mp (mem_filter.mp m).1).2.1
  have h := Nat.le_of_dvd ap ((prod_dvd_prod_of_subset _ _ (fun x => x) sub).trans (Nat.prod_primeFactors_dvd a))
  change S.card ≤ D
  by_contra! bad
  exact sm.not_ge ((Nat.pow_le_pow_right (Nat.succ_pos Z) bad.le).trans (l.trans h))

theorem band_estimate (w : Windows) (d y k a Z T D B : ℕ)
    (cut : w.cut k = Z) (top : w.top k = T)
    (ka : d = k*a) (ap : 0 < a) (sm : a < (Z+1)^D)
    (avoid : ∀ p ∈ middleSet Z T, ¬ p ∣ k)
    (few : divHits (middleSet Z T) y ≤ 32*B) :
    (band w k (d*y)).card ≤ D+32*B := by
  let G := middleSet Z T
  have sub : band w k (d*y) ⊆ (G.filter fun p => p ∣ a) ∪ (G.filter fun p => p ∣ y) := by
    intro p m
    obtain ⟨mem,l,u⟩ := mem_filter.mp m
    rw [cut] at l
    rw [top] at u
    obtain ⟨pr,dv,_⟩ := Nat.mem_primeFactors.mp mem
    have pm := mid_mem.mpr ⟨pr,l,u⟩
    rw [ka] at dv
    rcases pr.dvd_mul.mp dv with dd | dy
    · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨pm,(pr.dvd_mul.mp dd).resolve_left (avoid p pm)⟩))
    exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨pm,dy⟩))
  exact (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add (few_divisors a Z T D ap sm) few))

theorem sift_fiber_bound (P : Finset ℕ) (M d L Z : ℕ) (sv : SieveRange L)
    (pr : ∀ q ∈ P, Nat.Prime q) (zp : 1 ≤ Z) (zr : Z ≤ M.sqrt)
    (dp : 0 < d) (n : Z^L ≤ M/d) :
    ((fiber P M d).card:ℝ) ≤ 2*(↑(M/d:ℕ):ℝ)*volume Z := by
  refine (Nat.cast_le.mpr card_image_le).trans ((Nat.cast_le.mpr (card_le_card ?_)).trans
    (sv Z 0 _ zp n).2)
  intro q m
  obtain ⟨u,l,h⟩ := mem_filter.mp m
  have pq := pr q u
  refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨pq.pos,by rw [zero_add]; exact (Nat.le_div_iff_mul_le dp).mpr h⟩,?_⟩
  intro p pm dv
  obtain ⟨pz,pp⟩ := Nat.mem_primesLE.mp pm
  have eq := ((Nat.dvd_prime pq).mp dv).resolve_left pp.ne_one
  subst p
  exact l.not_ge (Nat.le_sqrt.mp (pz.trans zr))

end
end Erdos708.IntegralBound.Root

/-! ## Rough Lift -/

namespace Erdos708.IntegralBound.Root
open Finset Filter Real
noncomputable section
open scoped Classical

theorem lift_sites (w : Windows) (P : Finset ℕ) (M s d k a L Z T D B : ℕ)
    (pr : ∀ q ∈ P, Nat.Prime q) (sv : SieveRange L)
    (dp : 0 < d) (dr : d ≤ M.sqrt) (lab : w.label d = k)
    (cut : w.cut k = Z) (top : w.top k = T) (j : w.J = D+32*B)
    (ka : d = k*a) (ap : 0 < a) (sm : a < (Z+1)^D)
    (smooth : ∀ p ∈ a.primeFactors, p ≤ T)
    (avoid : ∀ p ∈ middleSet Z T, ¬ p ∣ k)
    (zp : 1 ≤ Z) (lp : 1 ≤ L) (fit : Z^L ≤ M.sqrt) (size : T*Z^L ≤ M.sqrt)
    (G : reciprocals (middleSet Z T) ≤ B)
    (F : Finset ℕ) (f : ∀ p ∈ F, Nat.Prime p ∧ Z < p ∧ p*Z^L ≤ M.sqrt)
    (rf : reciprocals F ≤ 1/32)
    (sel : ∀ y, divHits F y = 0 → k = 1 ∨ k = w.select (d*y)) :
    (fiber P M d).card ≤ 8*(sites w M s d).card := by
  let N := lengthQ s M d
  have r : M.sqrt ≤ M/d := (Nat.le_div_iff_mul_le dp).mpr
    ((Nat.mul_le_mul_left _ dr).trans (Nat.sqrt_le M))
  have u : M/d ≤ N := (lengthQ_bounds s M d dp).1
  have rn := r.trans u
  have z := (Nat.le_self_pow (by omega : L ≠ 0) Z).trans fit
  have h := sift_fiber_bound P M d L Z sv pr zp z dp (fit.trans r)
  let Q := (sift Z (s/d) N).filter fun y => d*y ∈ sites w M s d
  have sub : Q.image (fun y => d*y) ⊆ sites w M s d := by
    intro x m
    obtain ⟨y,l,rfl⟩ := mem_image.mp m
    exact (mem_filter.mp l).2
  have card := card_le_card sub
  rw [card_image_of_injOn (fun _ _ _ _ e => Nat.eq_of_mul_eq_mul_left dp e)] at card
  have v : (N:ℝ)*volume Z ≤ 4*Q.card := by
    refine many_good L Z (s/d) N B sv zp (fit.trans rn) F (middleSet Z T)
      (fun p m => ⟨(f p m).1,(f p m).2.1,(f p m).2.2.trans rn⟩) ?_ rf G Q ?_
    · intro p m
      obtain ⟨pm,l,b⟩ := mid_mem.mp m
      exact ⟨pm,l,((Nat.mul_le_mul_right _ b).trans size).trans rn⟩
    intro y m ok few
    refine mem_filter.mpr ⟨m,mem_filter.mpr ⟨?_,?_⟩⟩
    · have eq : s/d + N = (s+M)/d := Nat.add_sub_of_le (Nat.div_le_div_right (by omega : s ≤ s+M))
      have i := mem_Ioc.mp (mem_filter.mp m).1
      rw [eq,Nat.div_lt_iff_lt_mul dp,Nat.le_div_iff_mul_le dp] at i
      rw [mul_comm]
      exact mem_Ioc.mpr i
    unfold eligible
    rw [lab]
    dsimp only
    refine ⟨sel y ok,?_,a,y,ka,rfl,?_,?_,?_⟩
    · rw [j]
      exact band_estimate w d y k a Z T D B cut top ka ap sm avoid few
    · rw [cut,j]
      exact sm.trans_le (Nat.pow_le_pow_right (by omega) (by omega))
    · rwa [top]
    rw [cut]
    intro p pm
    obtain ⟨pp,dv,_⟩ := Nat.mem_primeFactors.mp pm
    exact lt_of_not_ge fun le => (mem_filter.mp m).2 p (Nat.mem_primesLE.mpr ⟨le,pp⟩) dv
  have q := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr u : (↑(M/d:ℕ):ℝ) ≤ N) (vol_pos Z).le
  have t : ((fiber P M d).card:ℝ) ≤ 8*(Q.card:ℝ) := by linarith
  exact (show (fiber P M d).card ≤ 8*Q.card by exact_mod_cast t).trans (Nat.mul_le_mul_left _ card)

end
end Erdos708.IntegralBound.Root

/-! ## Rough Labels -/

namespace Erdos708.IntegralBound.Root
open Finset Filter Real
noncomputable section
open scoped Classical

def leaders (S : Finset ℕ) (x : ℕ) := S.filter fun p => p ∣ x

def leader (S : Finset ℕ) (x : ℕ) :=
  if h : (leaders S x).Nonempty then (leaders S x).min' h else 1

theorem leader_mem (S : Finset ℕ) (x : ℕ) (e : leader S x ≠ 1) :
    leader S x ∈ S ∧ leader S x ∣ x := by
  unfold leader at *
  split at * <;> rename_i h
  · simp only [dif_pos h]
    exact mem_filter.mp (min'_mem _ h)
  contradiction

theorem leader_small (S : Finset ℕ) (x p : ℕ) (m : p ∈ S) (d : p ∣ x) :
    leader S x ≤ p := by
  have a : p ∈ leaders S x := mem_filter.mpr ⟨m,d⟩
  rw [leader,dif_pos (show (leaders S x).Nonempty from ⟨_,a⟩)]
  exact min'_le _ _ a

def earlier (S : Finset ℕ) (k : ℕ) := S.filter fun p => p < k

theorem leader_mul (S : Finset ℕ) (x y k : ℕ) (pr : ∀ p ∈ S, Nat.Prime p)
    (l : leader S x = k) (ne : k ≠ 1) (ok : divHits (earlier S k) y = 0) :
    k = leader S (x*y) := by
  subst k
  obtain ⟨m,d⟩ := leader_mem S x ne
  have a : leader S x ∈ leaders S (x*y) := mem_filter.mpr ⟨m,d.trans (dvd_mul_right _ _)⟩
  have h : (leaders S (x*y)).Nonempty := ⟨_,a⟩
  apply le_antisymm _ (leader_small S (x*y) _ m (d.trans (dvd_mul_right _ _)))
  change leader S x ≤ (if b : (leaders S (x*y)).Nonempty then (leaders S (x*y)).min' b else 1)
  rw [dif_pos h]
  let p := (leaders S (x*y)).min' h
  obtain ⟨mp,dv⟩ := mem_filter.mp (min'_mem _ h)
  rcases (pr p mp).dvd_mul.mp dv with dx|dy
  · exact leader_small S x p mp dx
  by_contra! lt
  have c : 0 < divHits (earlier S (leader S x)) y :=
    card_pos.mpr ⟨p,mem_filter.mpr ⟨mem_filter.mpr ⟨mp,lt⟩,dy⟩⟩
  omega

theorem large_bright (P : Finset ℕ) (z : ℕ → ℝ) (M d p U : ℕ)
    (sm : SmallMass P z M) (hot : 1 < hotCapped P z d) (dp : 0 < d)
    (dr : d ≤ M.sqrt) (u : U^10 ≤ M.sqrt) (up : 0 < U)
    (m : p ∈ d.primeFactors) (l : M.sqrt/U < p) : p ∈ bright P z M := by
  obtain ⟨pr,dv,_⟩ := Nat.mem_primeFactors.mp m
  have pl := (Nat.le_of_dvd dp dv).trans dr
  obtain ⟨a,eq⟩ := dv
  have ap := Nat.pos_of_mul_pos_left (eq ▸ dp : 0 < p*a)
  have au : a ≤ U := by
    have b := (Nat.div_lt_iff_lt_mul up).mp l
    rw [eq] at dr
    by_contra! bad
    exact b.not_ge ((Nat.mul_le_mul_left _ bad.le).trans dr)
  have h := sm (a^10) (by positivity) (Nat.le_sqrt.mp ((Nat.pow_le_pow_left au _).trans u))
  rw [mass_power P z a 10 ap] at h
  norm_num at h
  have r := hot.trans_le (show hotCapped P z d ≤ mass P z d from sum_le_sum fun _ _ => min_le_right _ _)
  rw [eq,mass_mul P z pr.ne_zero ap.ne',prime_mass P z pr] at r
  by_cases e : p ∈ P
  · rw [if_pos e] at r
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨e,Nat.le_sqrt.mp pl⟩,by linarith⟩
  rw [if_neg e] at r
  linarith

end
end Erdos708.IntegralBound.Root

/-! ## Rough Final -/

namespace Erdos708.IntegralBound.Root
open Finset Filter Real
noncomputable section
open scoped Classical

def cutoff (L X : ℕ) := Nat.findGreatest (fun n => n^L ≤ X) X

theorem cutoff_spec (L X : ℕ) (lp : 1 ≤ L) (xp : 1 ≤ X) :
    1 ≤ cutoff L X ∧ (cutoff L X)^L ≤ X ∧ X < (cutoff L X+1)^L := by
  refine ⟨Nat.le_findGreatest xp (by simpa using xp),
    Nat.findGreatest_spec (P := fun n => n^L ≤ X) (m := 1) xp (by simpa using xp),?_⟩
  by_contra! h
  have b := (Nat.le_self_pow (by omega : L ≠ 0) (cutoff L X+1)).trans h
  have e : cutoff L X+1 ≤ cutoff L X := Nat.le_findGreatest b h
  omega

def makeWindows (S : Finset ℕ) (R U L B : ℕ) : Windows where
  label := leader S
  select := leader S
  cut := fun k => cutoff L (if k = 1 then U else R/k)
  top := fun k => if k = 1 then R/U else R/k
  J := L*10+32*B

theorem rough_quotients : RoughQuotients := by
  obtain ⟨L,lp,sv⟩ := sieve_range
  obtain ⟨B,bc⟩ := band_constant (L*10)
  let J := L*10+32*B
  let K := 32+2*(J+1)^J
  have big : 32 ≤ K := by unfold K; omega
  refine ⟨K,by omega,?_⟩
  intro P z M s bound pr _ sm brightCost
  let R := M.sqrt
  obtain ⟨U,up,lo,hi⟩ := root_cut 10 R (by decide) (by unfold R; omega)
  have ur : U ≤ R := (Nat.le_self_pow (by decide : 10 ≠ 0) _).trans lo
  have uh : U ≤ R/U := by
    apply (Nat.le_div_iff_mul_le up).mpr
    rw [← sq]
    exact (Nat.pow_le_pow_right up (by decide : 2 ≤ 10)).trans lo
  let S := (bright P z M).filter fun p => R/U < p
  let w := makeWindows S R U L B
  have sp : ∀ p ∈ S, Nat.Prime p := fun p m =>
    pr p (mem_filter.mp (mem_filter.mp (mem_filter.mp m).1).1).1
  refine ⟨w,show 2*(J+1)^J ≤ K by unfold K;omega,?_⟩
  intro d m hot
  obtain ⟨i,ds⟩ := mem_filter.mp m
  have dp := (mem_Ioc.mp i).1
  have dr : d ≤ R := Nat.le_sqrt.mpr ds
  refine le_trans (b := 8*(sites w M s d).card) ?_ (Nat.mul_le_mul_right _ (by omega))
  by_cases e : leader S d = 1
  · let Z := cutoff L U
    obtain ⟨zp,fit,hz⟩ := cutoff_spec L U lp up
    have lim : R < (Z+1)^(L*10) := by
      rw [pow_mul]
      exact hi.trans_le (Nat.pow_le_pow_left hz 10)
    have below : R/U < (Z+1)^(L*10) := (Nat.div_le_self _ _).trans_lt lim
    refine lift_sites w P M s d 1 d L Z (R/U) (L*10) B pr sv dp dr e
      (by simp [w,makeWindows,Z]) (by simp [w,makeWindows]) rfl (one_mul d).symm
      dp (dr.trans_lt lim) ?_ ?_ zp lp (fit.trans ur)
      ((Nat.mul_le_mul_left _ fit).trans (Nat.div_mul_le_self _ _))
      (bc Z _ zp below) ∅ (by simp) (by simp [reciprocals]) (fun _ _ => Or.inl rfl)
    · intro p pm
      by_contra! large
      have b := large_bright P z M d p U sm hot dp dr lo up pm large
      have a : p ∈ leaders S d := mem_filter.mpr
        ⟨mem_filter.mpr ⟨b,large⟩,(Nat.mem_primeFactors.mp pm).2.1⟩
      have ex : (leaders S d).Nonempty := ⟨_,a⟩
      rw [leader,dif_pos ex] at e
      exact (sp _ (mem_filter.mp (min'_mem _ ex)).1).ne_one e
    intro p pm dv
    exact (mid_mem.mp pm).1.ne_one (Nat.eq_one_of_dvd_one dv)
  let k := leader S d
  obtain ⟨km,kd⟩ := leader_mem S d e
  have kp := sp k km
  have kh : R/U < k := (mem_filter.mp km).2
  have kr := (Nat.le_of_dvd dp kd).trans dr
  let Y := R/k
  have yp : 1 ≤ Y := (Nat.le_div_iff_mul_le kp.pos).mpr (by simpa using kr)
  have yu : Y < U := (Nat.div_lt_iff_lt_mul kp.pos).mpr (by
    rw [mul_comm]; exact (Nat.div_lt_iff_lt_mul up).mp kh)
  have yk : Y < k := by omega
  let Z := cutoff L Y
  obtain ⟨zp,fit,hz⟩ := cutoff_spec L Y lp yp
  have lim : Y < (Z+1)^(L*10) := hz.trans_le (Nat.pow_le_pow_right
    (Nat.succ_pos Z) (by omega : L ≤ L*10))
  have size : k*Z^L ≤ R := (Nat.mul_le_mul_left _ fit).trans (Nat.mul_div_le R k)
  have fr : reciprocals (earlier S k) ≤ 1/32 := by
    have sub : earlier S k ⊆ bright P z M := fun _ h => (mem_filter.mp (mem_filter.mp h).1).1
    have h := sum_le_sum_of_subset_of_nonneg (f := fun p : ℕ => (1:ℝ)/p) sub (fun _ _ _ => by positivity)
    have u := mul_le_mul_of_nonneg_right (show (32:ℝ) ≤ K by exact_mod_cast big)
      (sum_nonneg (s := bright P z M) (f := fun p : ℕ => (1:ℝ)/p) (fun _ _ => by positivity))
    unfold reciprocals
    linarith
  obtain ⟨a,ka⟩ := kd
  have ap := Nat.pos_of_mul_pos_left (ka ▸ dp : 0 < k*a)
  have ay : a ≤ Y := (Nat.le_div_iff_mul_le kp.pos).mpr (by rw [mul_comm,← ka];exact dr)
  refine lift_sites w P M s d k a L Z Y (L*10) B pr sv dp dr rfl
    (by simp [w,makeWindows,Z,Y,show k ≠ 1 from e]) (by simp [w,makeWindows,Y,show k ≠ 1 from e])
    rfl ka ap (ay.trans_lt lim) (fun p pm => (Nat.le_of_dvd ap (Nat.mem_primeFactors.mp pm).2.1).trans ay)
    ?_ zp lp (fit.trans (Nat.div_le_self _ _)) ((Nat.mul_le_mul_right _ yk.le).trans size)
    (bc Z _ zp lim) (earlier S k) ?_ fr (fun y ok => Or.inr (leader_mul S d y k sp rfl e ok))
  · intro p pm dv
    obtain ⟨pp,_,py⟩ := mid_mem.mp pm
    exact (py.trans_lt yk).ne (((Nat.dvd_prime kp).mp dv).resolve_left pp.ne_one)
  intro p pm
  obtain ⟨ps,pk⟩ := mem_filter.mp pm
  have ph : R/U < p := (mem_filter.mp ps).2
  have zy : Z ≤ Y := (Nat.le_self_pow (by omega : L ≠ 0) Z).trans fit
  exact ⟨sp p ps,by omega,(Nat.mul_le_mul_right _ pk.le).trans size⟩

theorem squareRootLaw : SquareRootLaw := squareRootLaw_of_rough rough_quotients

end
end Erdos708.IntegralBound.Root
