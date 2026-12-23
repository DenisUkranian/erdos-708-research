import Fees17

/-! The short cover obtained by removing one row forces every multiple of
the missing divisor into the cover. This gives a valuation bound for
each prime in the missing divisor, including repeated prime factors. -/
namespace Erdos708.IntegralBound.Explicit
open Finset Root Erdos708.ForcedMultiples Erdos708.Endgame17

variable {n M s T p x d : ℕ} {A : Finset ℕ} {b : ℕ → ℕ} {z : ℕ → ℝ} {D : ℤ} {u : ℕ → ℕ}

private theorem short_cover (r : Obstruction n A M s) (a : Data n A M s T b z D u)
    (hx : x ∈ A) (hp : p ∈ T.primeFactors) (ep : T.factorization p = 1)
    (eq : b x = p*d) :
    ∃ B ⊆ Ioc s (s+M), B.card+1 < g n ∧ T ∣ d * (∏ y ∈ B, y) := by
  have hn := r.size_lb
  have pr := Nat.prime_of_mem_primeFactors hp
  let U := A.erase x
  have sub : U ⊆ A := erase_subset _ _
  have size : U.card+1 = n := (card_erase_add_one hx).trans r.size
  have ne : U.Nonempty := card_pos.mp (by omega)
  let m := U.max' ne
  have top : m ∈ U := U.max'_mem ne
  have small := (r.bound m (sub top)).2
  have src : ∀ y ∈ U, 2 ≤ y ∧ y ≤ m := fun y h =>
    ⟨(r.bound y (sub h)).1, U.le_max' y h⟩
  obtain ⟨B,bi,bs,bd⟩ := tau_attained U m s src
  have wide : B ⊆ Ioc s (s+M) := bi.trans (Ioc_subset_Ioc_right (Nat.add_le_add_left small _))
  have l : tau U m s ≤ g (n-1) := (g_isGreatest _ (by omega : 0 < n-1)).2
    ⟨U,m,s,by omega,top,src,rfl⟩
  have short : B.card + 1 < g n := by have := r.previous; omega
  let R := ∏ i ∈ U, b i
  have prod : p*d*R = T := by rw [← eq]; exact (mul_prod_erase A b hx).trans a.alloc.total
  have t : R ∣ ∏ y ∈ B, y :=
    (Finset.prod_dvd_prod_of_dvd _ _ (fun i hi => a.alloc.divides i (sub hi))).trans bd
  have priv : ¬ p ∣ R := by
    intro v
    have hh : p^2 ∣ T := by rw [← prod,sq]; exact Nat.mul_dvd_mul (dvd_mul_right _ _) v
    have := (pr.pow_dvd_iff_le_factorization a.demand.pos.ne').mp hh
    omega
  have pos : 0 < p*d := Nat.pos_of_dvd_of_pos (dvd_of_mul_right_dvd (prod ▸ dvd_refl _ :
    p*d*R ∣ T)) a.demand.pos
  have fit := (Nat.le_of_dvd ((show 0 < 2 by decide).trans_le (r.bound x hx).1)
    (a.alloc.divides x hx)).trans (r.bound x hx).2
  rw [eq] at fit
  obtain ⟨y,hy,dy⟩ : ∃ y ∈ Ioc s (s+M), p*d ∣ y := by
    by_contra! no
    have := forced_divisor_count s M _ pos ∅ (fun y h div => (no y h div).elim)
    simp only [card_empty] at this
    exact (Nat.div_pos fit pos).not_ge this
  have inc : y ∈ B := by
    by_contra miss
    have h : T ∣ ∏ i ∈ insert y B,i := by
      rw [prod_insert miss,← prod]
      exact Nat.mul_dvd_mul dy t
    have := a.demand.lower _ (insert_subset hy wide) h
    rw [card_insert_of_notMem miss] at this
    omega
  have dv : p ∣ ∏ i ∈ B,i := (dvd_mul_right p d).trans (dy.trans (dvd_prod_of_mem _ inc))
  have both := (pr.coprime_iff_not_dvd.mpr priv).mul_dvd_of_dvd_of_dvd dv t
  refine ⟨B,wide,short,?_⟩
  rw [← prod,show p*d*R = d*(p*R) by ring]
  exact Nat.mul_dvd_mul_left d both

theorem need (r : Obstruction n A M s) (a : Data n A M s T b z D u)
    (hx : x ∈ A) (hp : p ∈ T.primeFactors) (ep : T.factorization p = 1)
    (eq : b x = p*d) :
    ∃ k v : ℕ, d = k*v ∧ 0 < k ∧ 0 < v ∧ p*v < g n-1 ∧
      ∀ q ∈ k.primeFactors, p*k.factorization q < T.factorization q := by
  obtain ⟨B,bi,bs,bd⟩ := short_cover r a hx hp ep eq
  let P := ∏ y ∈ B, y
  let G := Nat.gcd T P
  let k := T/G
  have gp : 0 < G := Nat.gcd_pos_of_pos_left P a.demand.pos
  have gt : G ∣ T := Nat.gcd_dvd_left _ _
  have gp' : G ∣ P := Nat.gcd_dvd_right _ _
  have pp : 0 < P := prod_pos fun i hi => (Nat.zero_le _).trans_lt (mem_Ioc.mp (bi hi)).1
  have kp : 0 < k := Nat.div_pos (Nat.le_of_dvd a.demand.pos gt) gp
  have kd : k ∣ d := by
    apply (Nat.coprime_div_gcd_div_gcd (m := T) (n := P) gp).dvd_of_dvd_mul_right
    apply (Nat.div_dvd_iff_dvd_mul gt gp).mpr
    rw [mul_left_comm,Nat.mul_div_cancel' gp']
    exact bd
  have forced (i : ℕ) (hi : i ∈ Ioc s (s+M)) (ki : k ∣ i) : i ∈ B := by
    by_contra miss
    have dv : T ∣ ∏ t ∈ insert i B,t := by
      rw [prod_insert miss]
      exact (show T ∣ k * G by rw [show k*G = T from Nat.div_mul_cancel gt]).trans
        (Nat.mul_dvd_mul ki gp')
    have h := a.demand.lower _ (insert_subset hi bi) dv
    rw [card_insert_of_notMem miss] at h
    omega
  let C := B.filter (fun i => k ∣ i)
  have hc : M/k ≤ C.card :=
    forced_divisor_count s M k kp C fun i hi ki => mem_filter.mpr ⟨forced i hi ki,ki⟩
  have le : M/k ≤ B.card := hc.trans (card_le_card (filter_subset _ _))
  have fit := (Nat.le_of_dvd ((show 0 < 2 by decide).trans_le (r.bound x hx).1)
    (a.alloc.divides x hx)).trans (r.bound x hx).2
  obtain ⟨v,rfl⟩ := kd
  have vp : 0 < v := Nat.pos_of_mul_pos_left (Nat.pos_of_mul_pos_left
    (eq ▸ Nat.pos_of_dvd_of_pos (a.alloc.divides x hx)
      ((show 0 < 2 by decide).trans_le (r.bound x hx).1) : 0 < p*(k*v)))
  have vl : p*v ≤ M/k := (Nat.le_div_iff_mul_le kp).mpr (by rwa [mul_assoc,mul_comm v k,← eq])
  refine ⟨k,v,rfl,kp,vp,by omega,?_⟩
  intro q hq
  have kq : k.factorization q ≠ 0 := Finsupp.mem_support_iff.mp (by
    rw [Nat.support_factorization]; exact hq)
  have lt : P.factorization q < T.factorization q := by
    change (T/G).factorization q ≠ 0 at kq
    rw [Nat.factorization_div gt,show G = T.gcd P by rfl,
      Nat.factorization_gcd a.demand.pos.ne' pp.ne',Finsupp.tsub_apply,Finsupp.inf_apply] at kq
    change T.factorization q - min (T.factorization q) (P.factorization q) ≠ 0 at kq
    omega
  apply lt_of_le_of_lt _ lt
  have pv : p ≤ C.card := (Nat.le_mul_of_pos_right p vp).trans (vl.trans hc)
  have sz : k^C.card ∣ P := by
    rw [← prod_const]
    have d1 : (∏ _i ∈ C,k) ∣ ∏ i ∈ C,i :=
      prod_dvd_prod_of_dvd _ _ (fun i hi => (mem_filter.mp hi).2)
    exact d1.trans (prod_dvd_prod_of_subset C B (fun i => i) (filter_subset _ _))
  have h := ((Nat.factorization_le_iff_dvd (pow_ne_zero _ kp.ne') pp.ne').mpr sz) q
  rw [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul] at h
  exact (Nat.mul_le_mul_right _ pv).trans h

end Erdos708.IntegralBound.Explicit
