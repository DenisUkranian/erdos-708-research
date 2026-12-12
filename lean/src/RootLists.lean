import RootWidth

namespace Erdos708.IntegralBound.Root
open Finset
open scoped Classical
noncomputable section

/-- For a fixed site, the ordinary divisor class has label 1.
A second class can use one selected prime divisor of the site. -/
structure Windows where
  label : ℕ → ℕ
  select : ℕ → ℕ
  cut : ℕ → ℕ
  top : ℕ → ℕ
  J : ℕ

def band (w : Windows) (k x : ℕ) :=
  x.primeFactors.filter fun q => w.cut k < q ∧ q ≤ w.top k

def eligible (w : Windows) (d x : ℕ) : Prop :=
  let k := w.label d
  (k = 1 ∨ k = w.select x) ∧
    (band w k x).card ≤ w.J ∧
    ∃ a y : ℕ, d = k*a ∧ x = d*y ∧ a < (w.cut k + 1)^(w.J+1) ∧
      (∀ p ∈ a.primeFactors, p ≤ w.top k) ∧
      (∀ p ∈ y.primeFactors, w.cut k < p)

def sites (w : Windows) (M s d : ℕ) := (Ioc s (s+M)).filter (eligible w d)

private theorem encode (w : Windows) (d x k : ℕ) (xp : 0 < x)
    (e : eligible w d x) (l : w.label d = k) :
    ∃ a, d = k*a ∧ 0 < a ∧
      (∀ p ∈ band w k x, a.factorization p ≤ w.J) ∧
      ∀ p ∉ band w k x, a.factorization p =
        if p ≤ w.cut k then x.factorization p - k.factorization p else 0 := by
  subst k
  obtain ⟨_,_,a,y,h,r,sm,hi,lo⟩ := e
  have dp : 0 < d := Nat.pos_of_mul_pos_right (r ▸ xp : 0 < d*y)
  have yp := Nat.pos_of_mul_pos_left (r ▸ xp : 0 < d*y)
  have ap := Nat.pos_of_mul_pos_left (h ▸ dp : 0 < w.label d*a)
  have kp := Nat.pos_of_mul_pos_right (h ▸ dp : 0 < w.label d*a)
  refine ⟨a,h,ap,?_,?_⟩
  · intro p hp
    have m := (mem_filter.mp hp).2.1
    have fit := Nat.le_of_dvd ap (Nat.ordProj_dvd a p)
    by_contra! bad
    exact sm.not_ge ((Nat.pow_le_pow_left m (w.J+1)).trans
      ((Nat.pow_le_pow_right (by omega : 0 < p) bad).trans fit))
  · intro p out
    split
    · rename_i le
      have z : y.factorization p = 0 := by
        by_contra ne
        have t : p ∈ y.primeFactors := by rwa [← Nat.support_factorization,Finsupp.mem_support_iff]
        exact le.not_gt (lo p t)
      rw [r,Nat.factorization_mul dp.ne' yp.ne',Finsupp.add_apply,z,
        show d.factorization = (w.label d).factorization + a.factorization from
          (congrArg Nat.factorization h).trans (Nat.factorization_mul kp.ne' ap.ne'),Finsupp.add_apply]
      omega
    · rename_i gt
      by_contra ne
      have t : p ∈ a.primeFactors := by rwa [← Nat.support_factorization,Finsupp.mem_support_iff]
      obtain ⟨pr,dv,_⟩ := Nat.mem_primeFactors.mp t
      have dx : a ∣ x := by rw [r]; exact (show a ∣ d from h.symm ▸ dvd_mul_left _ _).trans (dvd_mul_right _ _)
      exact out (mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨pr,dv.trans dx,xp.ne'⟩,lt_of_not_ge gt,hi p t⟩)

theorem class_bound (w : Windows) (x k : ℕ) (xp : 0 < x) (S : Finset ℕ)
    (ok : ∀ d ∈ S, eligible w d x ∧ w.label d = k) :
    S.card ≤ (w.J+1)^w.J := by
  by_cases empty : S.Nonempty
  case neg => simp [not_nonempty_iff_eq_empty.mp empty]
  obtain ⟨d,hd⟩ := empty
  have bound : (band w k x).card ≤ w.J := by
    rw [← (ok d hd).2]
    exact (ok d hd).1.2.1
  let B := band w k x
  choose a ha using fun i : S => encode w i x k xp (ok i i.2).1 (ok i i.2).2
  let f : S → B → Fin (w.J+1) := fun i p =>
    ⟨(a i).factorization p,Nat.lt_succ_of_le ((ha i).2.2.1 p p.2)⟩
  have inj : Function.Injective f := by
    intro i j h
    have eq : a i = a j := by
      apply Nat.eq_of_factorization_eq (ha i).2.1.ne' (ha j).2.1.ne'
      intro p
      by_cases hp : p ∈ B
      · exact congrArg Fin.val (congrFun h ⟨p,hp⟩)
      · rw [(ha i).2.2.2 p hp,(ha j).2.2.2 p hp]
    exact Subtype.ext ((ha i).1.trans ((congrArg (k * ·) eq).trans (ha j).1.symm))
  have cnt := Fintype.card_le_of_injective f inj
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_coe,Fintype.card_coe] at cnt
  exact cnt.trans (Nat.pow_le_pow_right (by omega) bound)

def width (w : Windows) := 2 * (w.J+1)^w.J

theorem overlap_bound (w : Windows) (M s x : ℕ) (hx : x ∈ Ioc s (s+M)) :
    ((cofactors M).filter fun d => x ∈ sites w M s d).card ≤ width w := by
  let S := (cofactors M).filter fun d => x ∈ sites w M s d
  let F := fun k => S.filter fun d => w.label d = k
  have ok (d) (m : d ∈ S) := (mem_filter.mp (mem_filter.mp m).2).2
  have b (k) := class_bound w x k ((Nat.zero_le s).trans_lt (mem_Ioc.mp hx).1) (F k)
    (fun d m => ⟨ok d (mem_filter.mp m).1,(mem_filter.mp m).2⟩)
  have sub : S ⊆ F 1 ∪ F (w.select x) := by
    intro d m
    rcases (ok d m).1 with h|h
    · exact mem_union_left _ (mem_filter.mpr ⟨m,h⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨m,h⟩)
  unfold width
  rw [two_mul]
  exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add (b _) (b _)))

def Abundant (w : Windows) (P : Finset ℕ) (z : ℕ → ℝ) (M s K : ℕ) :=
  ∀ d ∈ cofactors M, 1 < hotCapped P z d → (fiber P M d).card ≤ K * (sites w M s d).card

theorem build_lists {w : Windows} {P : Finset ℕ} {z : ℕ → ℝ} {M s K : ℕ}
    (many : Abundant w P z M s K) :
    Lists P z M s (max K (width w)) (sites w M s) := by
  constructor
  · intro d _ x hx
    obtain ⟨i,_,_,a,y,_,h,_⟩ := mem_filter.mp hx
    exact ⟨i,y,h⟩
  · intro d m l
    exact (many d m l).trans (Nat.mul_le_mul_right _ (le_max_left _ _))
  · intro x hx
    exact (overlap_bound w M s x hx).trans (le_max_right _ _)

end
end Erdos708.IntegralBound.Root
