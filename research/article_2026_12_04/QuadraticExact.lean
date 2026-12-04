import IntervalCounts

namespace Erdos708.QuadraticExact

open Finset

/-- Pair intersections of three comparable divisor banks have two useful bounds.
Taking the mean of the resulting union estimates gives the factor 9/4. -/
theorem three_bank_bound {u v w x y z n union : ℝ}
    (hv : n ≤ v) (hw : n ≤ w)
    (xDistance : x ≤ u-v+1) (yDistance : y ≤ u-w+1) (zDistance : z ≤ v-w+1)
    (xHalf : x ≤ v/2+1) (yHalf : y ≤ w/2+1) (zHalf : z ≤ w/2+1)
    (bonferroni : u+v+w-3-x-y-z ≤ union) :
    (9/4)*n-6 ≤ union := by
  have byDistance : -u+v+3*w-6 ≤ union := by linarith
  have byHalf : u+v/2-6 ≤ union := by linarith
  linarith only [hv,hw,byDistance,byHalf]

/-- Use the two consecutive distance bounds and the half bound on the
outer pair. The consecutive differences telescope. -/
theorem three_bank_five_halves {u v w x y z n union : ℝ}
    (hv : n ≤ v) (hw : n ≤ w) (xDistance : x ≤ u-v+1)
    (zDistance : z ≤ v-w+1) (yHalf : y ≤ w/2+1)
    (bonferroni : u+v+w-3-x-y-z ≤ union) :
    (5/2)*n-6 ≤ union := by
  linarith only [hv,hw,xDistance,zDistance,yHalf,bonferroni]

/-- The pair estimate pays for the cofactor requests for both labels. -/
theorem two_bank_bound {u v x n s t union : ℝ}
    (ordered : v ≤ u) (cofactorBudget : s+t ≤ n)
    (xHalf : x ≤ v/2+1)
    (bonferroni : u+v-2-x ≤ union)
    (withCofactors : 2*n+s+t-2-x ≤ union) :
    n+s+t+n/4-3 ≤ union := by
  by_cases h : v ≤ 3*n/2
  · linarith
  · linarith

/-- The multiples of a divisor in the target interval. -/
def bank (s M d : ℕ) : Finset ℕ := (Ioc s (s+M)).filter (fun b => d ∣ b)

private theorem bank_count (s M d : ℕ) : IntervalCounts.count d s M = (bank s M d).card := by
  change (∑ b ∈ Ioc s (s+M), if d ∣ b then (1:ℝ) else 0) = _
  simp [bank]

private theorem bank_discrepancy {d : ℕ} (hd : 0 < d) (s M : ℕ) :
    (M:ℝ)/d - 1 ≤ (bank s M d).card ∧ (bank s M d).card ≤ (M:ℝ)/d + 1 := by
  rw [←bank_count]
  exact IntervalCounts.discrepancy hd s M

private theorem bank_inter (s M x y : ℕ) :
    bank s M x ∩ bank s M y = bank s M (x.lcm y) := by
  ext b
  simp only [bank,mem_inter,mem_filter,Nat.lcm_dvd_iff]
  tauto

/-- Two distinct divisors with neither dividing the other. -/
theorem incomparable_bank_inter_bounds {s M x y : ℕ}
    (hx : 0 < x) (hxy : x < y) (incomp : ¬ x ∣ y) :
    ((bank s M x ∩ bank s M y).card:ℝ) ≤ (M:ℝ)/x-(M:ℝ)/y+1 ∧
    ((bank s M x ∩ bank s M y).card:ℝ) ≤ ((M:ℝ)/y)/2+1 := by
  have hy := hx.trans hxy
  have hl := Nat.lcm_pos hx hy
  have xR : (0:ℝ) < x := by exact_mod_cast hx
  have yR : (0:ℝ) < y := by exact_mod_cast hy
  have lR : (0:ℝ) < x.lcm y := by exact_mod_cast hl
  rw [bank_inter]
  have unit := (bank_discrepancy hl s M).2
  have gcd : (x.gcd y:ℝ) ≤ (y:ℝ)-x := by
    have h := Nat.le_of_dvd (Nat.sub_pos_of_lt hxy)
      (Nat.dvd_sub (Nat.gcd_dvd_right x y) (Nat.gcd_dvd_left x y))
    have hc : (x.gcd y:ℝ) ≤ ((y-x:ℕ):ℝ) := by exact_mod_cast h
    simpa only [Nat.cast_sub hxy.le] using hc
  have gcdLcm : (x.gcd y:ℝ)*(x.lcm y:ℝ) = (x:ℝ)*y := by
    exact_mod_cast Nat.gcd_mul_lcm x y
  have recip : (1:ℝ)/(x.lcm y) = (x.gcd y:ℝ)/((x:ℝ)*y) := by
    apply (eq_div_iff (mul_ne_zero xR.ne' yR.ne')).2
    rw [←gcdLcm]
    field_simp
  have lowerLcm : 2*y ≤ x.lcm y := by
    by_contra! hlt
    have he := Nat.eq_of_dvd_of_lt_two_mul hl.ne' (Nat.dvd_lcm_right x y) hlt
    exact incomp (he ▸ Nat.dvd_lcm_left x y)
  have lowerReal : 2*(y:ℝ) ≤ (x.lcm y:ℝ) := by exact_mod_cast lowerLcm
  have half : (M:ℝ)/(x.lcm y) ≤ ((M:ℝ)/y)/2 := by
    calc
      _ ≤ (M:ℝ)/(2*y) :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg M) (by positivity) lowerReal
      _ = _ := by ring
  have dist : (M:ℝ)/(x.lcm y) ≤ (M:ℝ)/x-(M:ℝ)/y := by
    calc
      _ = (M:ℝ)*((x.gcd y:ℝ)/((x:ℝ)*y)) := by rw [←recip]; ring
      _ ≤ (M:ℝ)*(((y:ℝ)-x)/((x:ℝ)*y)) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right gcd (by positivity)) (by positivity)
      _ = _ := by field_simp
  exact ⟨unit.trans (add_le_add dist (le_refl (1:ℝ))),unit.trans (add_le_add half (le_refl (1:ℝ)))⟩

private theorem not_dvd_of_long {x y : ℕ} (xlt : x < y) (close : y < 2*x) :
    ¬ x ∣ y := fun dvd => (Nat.ne_of_gt xlt) (Nat.eq_of_dvd_of_lt_two_mul (by omega) dvd close)

/-- The two bounds for long divisors in a common interval of ratio less than two. -/
private theorem bank_inter_bounds {s M x y : ℕ} (hx : 0 < x) (hxy : x < y)
    (close : y < 2*x) :
    ((bank s M x ∩ bank s M y).card:ℝ) ≤ (M:ℝ)/x-(M:ℝ)/y+1 ∧
      ((bank s M x ∩ bank s M y).card:ℝ) ≤ ((M:ℝ)/y)/2+1 :=
  incomparable_bank_inter_bounds hx hxy (not_dvd_of_long hxy close)

/-- Two long divisors have enough distinct multiples to pay both cofactor
demands with room for the small exceptional ordinary demand. -/
theorem interval_two_bank_bound {s M x y : ℕ} {n t₁ t₂ : ℝ}
    (hx : 0 < x) (hxy : x < y) (close : y < 2*x) (cofactors : t₁+t₂ ≤ n)
    (left : n+t₁-1 ≤ (bank s M x).card) (right : n+t₂-1 ≤ (bank s M y).card) :
    n+t₁+t₂+n/4-3 ≤ ((bank s M x ∪ bank s M y).card:ℝ) := by
  have ord : (M:ℝ)/y ≤ (M:ℝ)/x := div_le_div_of_nonneg_left
    (Nat.cast_nonneg M) (by exact_mod_cast hx) (by exact_mod_cast hxy.le)
  have equality : ((bank s M x ∪ bank s M y).card:ℝ) + (bank s M x ∩ bank s M y).card =
      (bank s M x).card + (bank s M y).card := by
    exact_mod_cast card_union_add_card_inter (bank s M x) (bank s M y)
  exact two_bank_bound ord cofactors (bank_inter_bounds hx hxy close).2
    (by
      have loX := (bank_discrepancy hx s M).1
      have loY := (bank_discrepancy (hx.trans hxy) s M).1
      generalize (M:ℝ)/x = U at loX ⊢
      generalize (M:ℝ)/y = V at loY ⊢
      linarith only [equality,loX,loY])
    (by linarith only [equality,left,right])

/-- Three pairwise incomparable divisors have at least 5n/2-6 multiples in their union. -/
theorem interval_three_incomparable_bound {s M x y z : ℕ} {n : ℝ}
    (hx : 0 < x) (hxy : x < y) (hyz : y < z)
    (dxy : ¬ x ∣ y) (dxz : ¬ x ∣ z) (dyz : ¬ y ∣ z)
    (hn : n ≤ (M:ℝ)/z) :
    (5/2)*n-6 ≤ ((bank s M x ∪ bank s M y ∪ bank s M z).card:ℝ) := by
  let X := bank s M x
  let Y := bank s M y
  let Z := bank s M z
  have sum_eq : ((X ∪ Y ∪ Z).card:ℝ) + ((X ∪ Y) ∩ Z).card + (X ∩ Y).card =
      X.card + Y.card + Z.card := by
    exact_mod_cast (show (X ∪ Y ∪ Z).card + ((X ∪ Y) ∩ Z).card + (X ∩ Y).card =
      X.card + Y.card + Z.card by
        rw [card_union_add_card_inter]
        have := card_union_add_card_inter X Y
        omega)
  have sub : (((X ∪ Y) ∩ Z).card:ℝ) ≤ (X ∩ Z).card + (Y ∩ Z).card := by
    rw [union_inter_distrib_right]
    exact_mod_cast card_union_le (X ∩ Z) (Y ∩ Z)
  have h1 := (bank_discrepancy hx s M).1
  have h2 := (bank_discrepancy (hx.trans hxy) s M).1
  have h3 := (bank_discrepancy (hx.trans (hxy.trans hyz)) s M).1
  have bound : (M:ℝ)/x+(M:ℝ)/y+(M:ℝ)/z-3 - (X ∩ Y).card - (X ∩ Z).card - (Y ∩ Z).card ≤
      ((X ∪ Y ∪ Z).card:ℝ) := by
    change (M:ℝ)/x-1 ≤ X.card at h1
    change (M:ℝ)/y-1 ≤ Y.card at h2
    change (M:ℝ)/z-1 ≤ Z.card at h3
    generalize (M:ℝ)/x = U at h1 ⊢
    generalize (M:ℝ)/y = V at h2 ⊢
    generalize (M:ℝ)/z = W at h3 ⊢
    linarith only [h1,h2,h3,sum_eq,sub]
  have ny : n ≤ (M:ℝ)/y := hn.trans (div_le_div_of_nonneg_left
    (Nat.cast_nonneg M) (by exact_mod_cast hx.trans hxy) (by exact_mod_cast hyz.le))
  have xy := incomparable_bank_inter_bounds (s:=s) (M:=M) hx hxy dxy
  have xz := incomparable_bank_inter_bounds (s:=s) (M:=M) hx (hxy.trans hyz) dxz
  have yz := incomparable_bank_inter_bounds (s:=s) (M:=M) (hx.trans hxy) hyz dyz
  exact three_bank_five_halves ny hn xy.1 yz.1 xz.2 bound

/-- Three long divisors have at least 9n/4-6 distinct multiples in their union. -/
theorem interval_three_bank_bound {s M x y z : ℕ} {n : ℝ}
    (hx : 0 < x) (hxy : x < y) (hyz : y < z) (close : z < 2*x)
    (hn : n ≤ (M:ℝ)/z) :
    (9/4)*n-6 ≤ ((bank s M x ∪ bank s M y ∪ bank s M z).card:ℝ) := by
  have bound := interval_three_incomparable_bound (s:=s) hx hxy hyz (not_dvd_of_long hxy (hyz.trans close))
    (not_dvd_of_long (hxy.trans hyz) close) (not_dvd_of_long hyz (by omega)) hn
  by_cases nonnegative : 0 ≤ n
  · exact (by linarith only [nonnegative] : (9/4)*n-6 ≤ (5/2)*n-6).trans bound
  · exact (by linarith only [lt_of_not_ge nonnegative] : (9/4)*n-6 ≤ 0).trans
      (Nat.cast_nonneg _)

/-- A tight cofactor uses every first factor between the cutoff and its cap. -/
theorem tight_first_factors {labels : Finset ℕ} {n cap : ℕ}
    (hsub : labels ⊆ Icc n cap) (ncap : n ≤ cap)
    (tight : labels.card + n = cap + 1) :
    labels = Icc n cap := by
  apply eq_of_subset_of_card_le hsub
  rw [Nat.card_Icc]
  omega

/-- Consecutive multiples cannot both be in the excluded divisor's bank
unless that divisor divides their step. -/
theorem consecutive_multiples_avoid {d k x : ℕ} (avoid : ¬ x ∣ d) :
    ¬ x ∣ d*k ∨ ¬ x ∣ d*(k+1) := by
  by_cases h : x ∣ d*k
  · apply Or.inr
    intro hnext
    have divDiff := Nat.dvd_sub hnext h
    rw [Nat.mul_add, Nat.mul_one, Nat.add_sub_cancel_left] at divDiff
    exact avoid divDiff
  · exact Or.inl h

/-- The only long proper divisor of n which can divide every multiple of n is n/2. -/
theorem long_dvd_first {x n : ℕ} (near : n ≤ 2*x) (proper : x < n) (dvd : x ∣ n) :
    n = 2*x := by
  obtain ⟨k,hk⟩ := dvd
  have hx : 0 < x := by omega
  have k₂ : k ≤ 2 := by
    have : k*x ≤ 2*x := by simpa only [Nat.mul_comm k x,←hk] using near
    exact Nat.le_of_mul_le_mul_right this hx
  have k₁ : 2 ≤ k := by
    by_contra! h
    have cap := Nat.mul_le_mul_left x (show k ≤ 1 by omega)
    rw [mul_one,←hk] at cap
    omega
  rw [hk, show k = 2 by omega, mul_comm]

/-- Count occurrences of a factor in the two assigned factors of each row. -/
def occurrences (R : Finset ℕ) (left right : ℕ → ℕ) (x : ℕ) : ℕ :=
  ∑ a ∈ R, ((if left a = x then 1 else 0) + (if right a = x then 1 else 0))

private theorem occurrences_insert {R : Finset ℕ} {a : ℕ} (ha : a ∉ R)
    (left right : ℕ → ℕ) (x : ℕ) :
    occurrences (insert a R) left right x =
      (if left a = x then 1 else 0) + (if right a = x then 1 else 0) +
        occurrences R left right x := by
  simp [occurrences, sum_insert ha]

private theorem occurrences_le_card {R : Finset ℕ} {left right : ℕ → ℕ} {x : ℕ}
    (noDouble : ∀ a ∈ R, left a = x → right a ≠ x) :
    occurrences R left right x ≤ R.card := by
  unfold occurrences
  calc
    _ ≤ ∑ _a ∈ R, (1 : ℕ) := by
      apply sum_le_sum
      intro a ha
      by_cases l : left a = x
      · simp [l, noDouble a ha l]
      · simp [l]; split <;> omega
    _ = R.card := by simp

/-- If a divisor occurs more than once per ordinary row on average, the
unique square row uses it twice and every other row uses it exactly once. -/
private theorem overfull_type {R : Finset ℕ} {left right : ℕ → ℕ} {x : ℕ}
    (prodEq : ∀ a ∈ R, left a * right a = a)
    (overfull : R.card < occurrences R left right x) :
    x*x ∈ R ∧ left (x*x) = x ∧ right (x*x) = x ∧
      ∀ a ∈ R, left a = x ∨ right a = x := by
  classical
  have existsDouble : ∃ a ∈ R, left a = x ∧ right a = x := by
    by_contra! h
    exact (not_le_of_gt overfull) (occurrences_le_card h)
  obtain ⟨a,ha,la,ra⟩ := existsDouble
  have ax : a = x*x := by rw [←prodEq a ha, la, ra]
  subst a
  refine ⟨ha,la,ra,?_⟩
  intro b hb
  by_contra! lacks
  have ba : b ≠ x*x := fun h => lacks.1 (h ▸ la)
  have ha' : x*x ∈ R.erase b := mem_erase.mpr ⟨Ne.symm ba,ha⟩
  have hR : insert b (insert (x*x) ((R.erase b).erase (x*x))) = R := by
    rw [insert_erase ha',insert_erase hb]
  have hU : (((R.erase b).erase (x*x))).card + 2 = R.card := by
    rw [card_erase_of_mem ha',card_erase_of_mem hb]
    have two : 1 ≤ (R.erase b).card := card_pos.mpr ⟨x*x,ha'⟩
    rw [card_erase_of_mem hb] at two
    omega
  have hu : occurrences ((R.erase b).erase (x*x)) left right x ≤
      ((R.erase b).erase (x*x)).card := by
    apply occurrences_le_card
    intro c hc lc rc
    have e := prodEq c (erase_subset _ _ (erase_subset _ _ hc))
    rw [lc,rc] at e
    exact (mem_erase.mp hc).1 e.symm
  have he : occurrences R left right x =
      occurrences ((R.erase b).erase (x*x)) left right x + 2 := by
    conv_lhs => rw [←hR]
    rw [occurrences_insert (by rw [insert_erase ha']; exact notMem_erase _ _),
      occurrences_insert (notMem_erase _ _)]
    simp [lacks,la,ra]
    omega
  omega

/-- At most one square needs a reserved position. The loss of that position
is offset on every other singleton bank by deletion of the square row. -/
theorem reserve_for_singletons (R : Finset ℕ) (left right supply extra : ℕ → ℕ)
    (base : ℕ) (prodEq : ∀ a ∈ R, left a * right a = a)
    (singleCapacity : ∀ x, base + R.card + extra x ≤ supply x) :
    (∀ x, base + occurrences R left right x + extra x ≤ supply x) ∨
    ∃ x, x*x ∈ R ∧ left (x*x) = x ∧ right (x*x) = x ∧
      ∀ y, base + 1 + occurrences (R.erase (x*x)) left right y + extra y ≤ supply y := by
  classical
  by_cases good : ∀ x, base + occurrences R left right x + extra x ≤ supply x
  · exact Or.inl good
  · push Not at good
    obtain ⟨x,hx⟩ := good
    have many : R.card < occurrences R left right x := by
      have := singleCapacity x
      omega
    obtain ⟨xsq,leftx,rightx,contains⟩ := overfull_type prodEq many
    refine Or.inr ⟨x,xsq,leftx,rightx,?_⟩
    intro y
    have noDouble : ∀ a ∈ R.erase (x*x), left a = y → right a ≠ y := by
      intro a ha ly ry
      have all := contains a (erase_subset _ _ ha)
      have yx : y = x := by simpa only [ly,ry,or_self] using all
      have eq := prodEq a (erase_subset _ _ ha)
      rw [ly,ry,yx] at eq
      exact (mem_erase.mp ha).1 eq.symm
    have occult := occurrences_le_card noDouble
    rw [card_erase_of_mem xsq] at occult
    have nonempty := card_pos.mpr ⟨_,xsq⟩
    have := singleCapacity y
    omega

/-- When all rows have two factors, one full row can be reserved without
leaving a saturated long divisor among the remaining factor requests. -/
theorem reserve_ordinary_row (R : Finset ℕ) (left right : ℕ → ℕ)
    (long : ℕ → Prop) (large : 3 < R.card)
    (prodEq : ∀ a ∈ R, left a * right a = a)
    (bounded : ∀ x, long x → occurrences R left right x ≤ R.card) :
    ∃ a ∈ R, ∀ x, long x → occurrences (R.erase a) left right x ≤ R.card-1 := by
  classical
  let row (x a : ℕ) : ℕ := (if left a = x then 1 else 0) + (if right a = x then 1 else 0)
  have unique (x y : ℕ) (xSat : occurrences R left right x = R.card)
      (ySat : occurrences R left right y = R.card) : x = y := by
    by_contra ne
    have leTwo (a : ℕ) : row x a + row y a ≤ 2 := by
      dsimp [row]
      split_ifs <;> omega
    have saturated (a : ℕ) (ha : a ∈ R) : row x a + row y a = 2 := by
      by_contra! notEqual
      have h := sum_lt_sum (fun b _ => leTwo b)
        ⟨a,ha,lt_of_le_of_ne (leTwo a) notEqual⟩
      change (∑ b ∈ R, (row x b + row y b)) < (∑ _b ∈ R, (2 : ℕ)) at h
      rw [sum_add_distrib] at h
      change occurrences R left right x + occurrences R left right y < _ at h
      simp [xSat,ySat] at h
      omega
    have sub : R ⊆ ({x*x,x*y,y*y} : Finset ℕ) := by
      intro a ha
      have eq := saturated a ha
      have hitL : left a = x ∨ left a = y := by
        by_contra! misses
        dsimp [row] at eq
        simp only [misses,if_false,zero_add] at eq
        split_ifs at eq <;> omega
      have hitR : right a = x ∨ right a = y := by
        by_contra! misses
        dsimp [row] at eq
        simp only [misses,if_false,add_zero] at eq
        split_ifs at eq <;> omega
      rw [←prodEq a ha]
      rcases hitL with hL | hL <;> rcases hitR with hR | hR <;> simp [hL,hR,mul_comm]
    exact (not_le_of_gt large) ((card_le_card sub).trans card_le_three)
  have findRow (x : ℕ) (saturated : occurrences R left right x = R.card) :
      ∃ a ∈ R, 1 ≤ row x a := by
    by_contra! h
    have zero : (∑ a ∈ R, row x a) = 0 :=
      sum_eq_zero (fun a ha => by have := h a ha; omega)
    change occurrences R left right x = 0 at zero
    omega
  have chooseRow : ∃ a ∈ R, ∀ x, long x → occurrences R left right x = R.card →
      1 ≤ row x a := by
    by_cases h : ∃ x, long x ∧ occurrences R left right x = R.card
    · obtain ⟨x,_,xs⟩ := h
      obtain ⟨a,ha,hit⟩ := findRow x xs
      exact ⟨a,ha,fun y _ ys => unique x y xs ys ▸ hit⟩
    · obtain ⟨a,ha⟩ := card_pos.mp (show 0 < R.card by omega)
      exact ⟨a,ha,fun x hx hs => (h ⟨x,hx,hs⟩).elim⟩
  obtain ⟨a,ha,hit⟩ := chooseRow
  refine ⟨a,ha,?_⟩
  intro x hx
  have balance := occurrences_insert (notMem_erase a R) left right x
  rw [insert_erase ha] at balance
  change occurrences R left right x = row x a + occurrences (R.erase a) left right x at balance
  by_cases sat : occurrences R left right x = R.card
  · have := hit x hx sat
    omega
  · have := bounded x hx
    omega

#print axioms three_bank_bound
#print axioms three_bank_five_halves
#print axioms two_bank_bound
#print axioms incomparable_bank_inter_bounds
#print axioms interval_two_bank_bound
#print axioms interval_three_incomparable_bound
#print axioms interval_three_bank_bound
#print axioms tight_first_factors
#print axioms consecutive_multiples_avoid
#print axioms long_dvd_first
#print axioms reserve_for_singletons
#print axioms reserve_ordinary_row

end Erdos708.QuadraticExact
