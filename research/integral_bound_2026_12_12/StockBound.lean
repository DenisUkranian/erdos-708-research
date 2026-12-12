import FinalReduction

namespace Erdos708.IntegralBound

/-- The contribution of a single pure power or mixed product to the stock of q. -/
def stockTerm (M : Nat) (D : Int) (z : Nat → Nat) (q p j : Nat) : Int :=
  if p = q then
    if p ^ j ≤ M then capped D ((j : Int) * z p) else 0
  else
    if p ^ j * q ≤ M then min (D - (z q : Int)) (hinge D ((j : Int) * z p)) else 0

def stockBase (M : Nat) (D : Int) (z : Nat → Nat) (q p : Nat) : Int :=
  ((List.range' 2 (M - 1)).map (stockTerm M D z q p)).sum

/-- Sum over all bases in ps and exponents 2 through M, as in the residual lemma. -/
def stockSum (M : Nat) (D : Int) (ps : List Nat) (z : Nat → Nat) (q : Nat) : Int :=
  (ps.map (stockBase M D z q)).sum

/-- V evaluated on a list of factors with multiplicity. -/
def cappedPrice (D : Int) (ps : List Nat) (z : Nat → Nat) (ys : List Nat) : Int :=
  (ps.map (fun p => min D ((ys.count p : Int) * z p))).sum

private theorem stock_parts (xs : List Nat) (f : Nat → Int)
    (nn : ∀ x ∈ xs, 0 ≤ f x) :
    0 ≤ (xs.map f).sum ∧ ∀ x ∈ xs, f x ≤ (xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨s, t⟩ := ih (fun y h => nn y (List.mem_cons_of_mem x h))
    have a := nn x List.mem_cons_self
    simp only [List.map_cons, List.sum_cons]
    refine ⟨by omega, ?_⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl | h
    · omega
    · have := t y h
      omega

theorem base_parts (M : Nat) (D : Int) (z : Nat → Nat) (q p : Nat)
    (h : (z q : Int) ≤ D) :
    0 ≤ stockBase M D z q p ∧ ∀ j ∈ List.range' 2 (M - 1),
      stockTerm M D z q p j ≤ stockBase M D z q p := by
  apply stock_parts
  intro j _
  unfold stockTerm capped hinge
  split <;> split <;> omega

theorem stock_parts_le (M : Nat) (D : Int) (ps : List Nat) (z : Nat → Nat) (q : Nat)
    (h : (z q : Int) ≤ D) :
    0 ≤ stockSum M D ps z q ∧ ∀ p ∈ ps, stockBase M D z q p ≤ stockSum M D ps z q :=
  stock_parts ps _ (fun p _ => (base_parts M D z q p h).1)

theorem mem_stock_range {M p j : Nat} (hp : 2 ≤ p) (hj : 2 ≤ j)
    (hm : p ^ j ≤ M) : j ∈ List.range' 2 (M - 1) := by
  have lt : j < p ^ j := Nat.lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_left hp j)
  exact List.mem_range'_1.mpr ⟨hj, by omega⟩

/-- A pure power fitting under M contributes its capped excess to its own stock. -/
theorem stock_power (M : Nat) (D : Int) (ps : List Nat) (z : Nat → Nat) (q j : Nat)
    (_nd : ps.Nodup) (lo : ∀ p ∈ ps, 2 ≤ p) (zp : ∀ p ∈ ps, (z p : Int) ≤ D)
    (hq : q ∈ ps) (hj : 2 ≤ j) (hm : q^j ≤ M) :
    capped D (↑j * ↑(z q)) ≤ stockSum M D ps z q := by
  have h := (base_parts M D z q q (zp q hq)).2 j (mem_stock_range (lo q hq) hj hm)
  have b := (stock_parts_le M D ps z q (zp q hq)).2 q hq
  simpa only [stockTerm, if_pos rfl, if_pos hm] using Int.le_trans h b

private theorem power_in_product (p : Nat) (ys : List Nat)
    (lo : ∀ y ∈ ys, 2 ≤ y) : p ^ ys.count p ≤ product ys := by
  induction ys with
  | nil => simp [product]
  | cons x ys ih =>
    have h := ih fun y hy => lo y (List.mem_cons_of_mem x hy)
    rw [product]
    by_cases hx : x = p
    · subst x
      rw [List.count_cons_self, Nat.pow_succ']
      exact Nat.mul_le_mul_left p h
    · rw [List.count_cons_of_ne hx]
      have := lo x List.mem_cons_self
      exact Nat.le_trans h (Nat.le_mul_of_pos_left _ (by omega))

private theorem price_cons (ps : List Nat) (z : Nat → Nat) (ys : List Nat) (x : Nat)
    (nd : ps.Nodup) (hx : x ∈ ps) :
    (ps.map (fun p => ((x :: ys).count p : Int) * z p)).sum =
      (z x : Int) + (ps.map (fun p => (ys.count p : Int) * z p)).sum := by
  induction ps with
  | nil => simp at hx
  | cons p ps ih =>
    obtain ⟨hn, hd⟩ := List.nodup_cons.mp nd
    simp only [List.map_cons, List.sum_cons]
    by_cases he : x = p
    · subst x
      have eq : ps.map (fun t => ((p :: ys).count t : Int) * z t) =
          ps.map (fun t => (ys.count t : Int) * z t) := by
        apply List.map_congr_left
        intro t ht
        have h : p ≠ t := by intro e; exact hn (e ▸ ht)
        rw [List.count_cons_of_ne h]
      rw [eq, List.count_cons_self, Int.natCast_add, Int.add_mul, Int.natCast_one, Int.one_mul]
      omega
    · rw [List.count_cons_of_ne he, ih hd ((List.mem_cons.mp hx).resolve_left he)]
      omega

theorem price_count_sum (ps : List Nat) (z : Nat → Nat) (ys : List Nat)
    (nd : ps.Nodup) (sub : ys ⊆ ps) :
    (ps.map (fun p => (ys.count p : Int) * z p)).sum = (↑(ys.map z).sum : Int) := by
  induction ys with
  | nil =>
    clear sub nd
    induction ps with
    | nil => simp
    | cons p ps ih => simp only [List.map_cons, List.sum_cons, ih]; simp
  | cons x ys ih =>
    rw [price_cons ps z ys x nd (sub List.mem_cons_self),
      ih (fun _ h => sub (List.mem_cons_of_mem x h)), List.map_cons, List.sum_cons,
      Int.natCast_add]

private theorem sum_split_le (ps : List Nat) (f g h : Nat → Int)
    (H : ∀ p ∈ ps, f p ≤ g p + h p) :
    (ps.map f).sum ≤ (ps.map g).sum + (ps.map h).sum := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    have a := H p List.mem_cons_self
    have b := ih (fun y hy => H y (List.mem_cons_of_mem p hy))
    simp only [List.map_cons, List.sum_cons]
    omega

/-- Before the stock reaches the fee, each base separately covers its excess.
For p = q the pure power with exponent j already suffices, since q^j ≤ q^j q. -/
private theorem base_covers (M : Nat) (D : Int) (z : Nat → Nat) (q p j : Nat)
    (hq : 2 ≤ q) (hp : 2 ≤ p) (zq : (z q : Int) ≤ D) (zp : (z p : Int) ≤ D)
    (hm : p ^ j * q ≤ M) (hs : stockBase M D z q p < D - (z q : Int)) :
    (j : Int) * z p ≤ stockBase M D z q p + min D ((j : Int) * z p) := by
  obtain ⟨nn, term⟩ := base_parts M D z q p zq
  by_cases hj : 2 ≤ j
  · have fit := Nat.le_trans (Nat.le_mul_of_pos_right _ (show 0 < q by omega)) hm
    have h := term j (mem_stock_range hp hj fit)
    unfold stockTerm capped hinge at h
    rw [if_pos fit, if_pos hm] at h
    split at h <;> omega
  · have small : j = 0 ∨ j = 1 := by omega
    rcases small with rfl | rfl <;> simp only [Int.natCast_zero, Int.natCast_one,
      Int.zero_mul, Int.one_mul] <;> omega

/-- For every fitting cofactor, the stock either pays all uncapped excess or
already meets the full fee of q. -/
theorem stock_cofactor (M : Nat) (D : Int) (ps : List Nat) (z : Nat → Nat)
    (q : Nat) (ys : List Nat) (nd : ps.Nodup) (lo : ∀ p ∈ ps, 2 ≤ p)
    (zp : ∀ p ∈ ps, (z p : Int) ≤ D) (hq : q ∈ ps)
    (sub : ys ⊆ ps) (hm : q * product ys ≤ M) :
    stockSum M D ps z q ≥ (↑(ys.map z).sum : Int) - cappedPrice D ps z ys ∨
    stockSum M D ps z q ≥ D - (z q : Int) := by
  by_cases hs : stockSum M D ps z q ≥ D - (z q : Int)
  · exact Or.inr hs
  left
  have per : ∀ p ∈ ps, (ys.count p : Int) * z p ≤
      stockBase M D z q p + min D ((ys.count p : Int) * z p) := by
    intro p hp
    have hpow := power_in_product p ys (fun y hy => lo y (sub hy))
    have top := (stock_parts_le M D ps z q (zp q hq)).2 p hp
    apply base_covers M D z q p _ (lo q hq) (lo p hp) (zp q hq) (zp p hp)
    · rw [Nat.mul_comm]
      exact Nat.le_trans (Nat.mul_le_mul_left _ hpow) hm
    · omega
  have paid := sum_split_le ps (fun p => (ys.count p : Int) * z p)
    (stockBase M D z q) (fun p => min D ((ys.count p : Int) * z p)) per
  rw [price_count_sum ps z ys nd sub] at paid
  unfold stockSum cappedPrice
  omega

end Erdos708.IntegralBound
