import SiftVolume
import RootSieve
namespace Erdos708.IntegralBound.Root
open Finset Filter Real
noncomputable section
open scoped Classical

theorem root_cut (D R : ℕ) (dp : 1 ≤ D) (rp : 1 ≤ R) :
    ∃ z : ℕ, 1 ≤ z ∧ z^D ≤ R ∧ R < (z+1)^D := by
  let z := Nat.findGreatest (fun n => n^D ≤ R) R
  refine ⟨z,Nat.le_findGreatest rp (by simpa using rp),
    Nat.findGreatest_spec (P := fun n => n^D ≤ R) (m := 1) rp (by simpa using rp),?_⟩
  by_contra! h
  have b := (Nat.le_self_pow (by omega : D ≠ 0) (z+1)).trans h
  have e : z+1 ≤ z := Nat.le_findGreatest b h
  omega

theorem log_scale (n L z : ℕ) (lo : 2 ≤ z) (lp : 1 ≤ L)
    (hn : 1 ≤ n) (hi : n.sqrt < (z+1)^(2*L)) :
    log (2*n) ≤ 10*L*log z := by
  have b : n ≤ z^(8*L) := by
    have s := Nat.lt_succ_sqrt n
    refine s.le.trans ((Nat.mul_le_mul hi hi).trans ?_)
    rw [← sq,← pow_mul]
    have a := Nat.pow_le_pow_left (show z+1 ≤ z^2 by nlinarith) (2*L*2)
    rw [← pow_mul,show 2*(2*L*2)=8*L by ring] at a
    exact a
  have l : 2*n ≤ z^(10*L) := by
    have d := (lo.trans (Nat.le_self_pow (by omega : 2*L ≠ 0) z))
    rw [show 10*L=2*L+8*L by omega,pow_add]
    exact Nat.mul_le_mul d b
  have q := log_le_log (by positivity : (0:ℝ) < ↑(2*n:ℕ))
    (by exact_mod_cast l : (↑(2*n:ℕ):ℝ) ≤ (z:ℝ)^(10*L))
  rw [log_pow] at q
  push_cast at q
  exact q

theorem prime_window (L n R d z : ℕ) (sv : SieveRange L) (lp : 1 ≤ L)
    (zp : 2 ≤ z) (np : 1 ≤ n) (hi : n.sqrt < (z+1)^(2*L)) :
    (window n R d).card ≤ 5*z^L + 400*L*d := by
  let x : ℝ := 20*d*log (2*n)
  let N := z^L + ⌊x⌋₊ + 1
  let s := R-N
  have sub : window n R d ⊆ Ioc 0 z ∪ sift z s N := by
    intro p m
    obtain ⟨m,l⟩ := mem_filter.mp m
    obtain ⟨u,pr⟩ := Nat.mem_primesLE.mp m
    by_cases b : p ≤ z
    · exact mem_union.mpr (Or.inl (mem_Ioc.mpr ⟨pr.pos,b⟩))
    have e : (R:ℝ)-p < N := by
      have f : ⌊x⌋₊+1 ≤ N := by unfold N; omega
      exact (l.trans_lt (Nat.lt_floor_add_one x)).trans_le (by exact_mod_cast f)
    have v : R < N+p := by exact_mod_cast (sub_lt_iff_lt_add.mp e)
    refine mem_union.mpr (Or.inr (mem_filter.mpr ⟨mem_Ioc.mpr (by unfold s; have := pr.pos; omega),?_⟩))
    intro q h dv
    obtain ⟨qz,pq⟩ := Nat.mem_primesLE.mp h
    exact b ((((Nat.dvd_prime pr).mp dv).resolve_left pq.ne_one) ▸ qz)
  have h := (card_le_card sub).trans (card_union_le _ _)
  simp only [Nat.card_Ioc,tsub_zero] at h
  have u := (sv z s N (by omega) (by unfold N; omega)).2
  have l := log_scale n L z zp lp np hi
  have v := vol_pos z
  have xp : 0 ≤ x := by
    have e : (1:ℝ) ≤ 2*n := by exact_mod_cast (show 1 ≤ 2*n by omega)
    unfold x
    exact mul_nonneg (by positivity) (log_nonneg e)
  have w : (N:ℝ) ≤ (z:ℝ)^L+20*d*(10*L*log z)+1 := by
    unfold N
    push_cast
    exact add_le_add_left (add_le_add_right ((Nat.floor_le xp).trans
      (mul_le_mul_of_nonneg_left l (by positivity))) _) _
  have b : (z:ℝ) ≤ (z:ℝ)^L := by exact_mod_cast Nat.le_self_pow (by omega : L ≠ 0) z
  have a : (2:ℝ) ≤ z := by exact_mod_cast zp
  have f : ((window n R d).card:ℝ) ≤ z+(↑(sift z s N).card:ℝ) := by exact_mod_cast h
  suffices ((window n R d).card:ℝ) ≤ 5*(z:ℝ)^L+400*L*d by exact_mod_cast this
  linarith [mul_le_mul_of_nonneg_right w v.le,vol_one z,
    mul_le_mul_of_nonneg_left (vol_one z) (by positivity : (0:ℝ) ≤ (z:ℝ)^L),
    mul_le_mul_of_nonneg_left (vol_log z (by omega)) (by positivity : (0:ℝ) ≤ (L:ℝ)*d)]



theorem short_intervals : ShortIntervals := by
  obtain ⟨L,lp,sv⟩ := sieve_range
  intro K
  filter_upwards [eventually_ge_atTop (2^(2*L)),eventually_ge_atTop ((10*K)^2),
    eventually_ge_atTop (800*K*L)] with C c1 c2 c3
  intro n R d cn _ cd
  have cr := Nat.le_sqrt.mpr (show C*C ≤ n by rw [← sq]; exact cn.le)
  have np : 1 ≤ n := by omega
  obtain ⟨z,_,lo,hi⟩ := root_cut (2*L) n.sqrt (by omega) (by have := Nat.two_pow_pos (2*L); omega)
  have zp : 2 ≤ z := by
    by_contra! bad
    exact hi.not_ge ((Nat.pow_le_pow_left bad (2*L)).trans (c1.trans cr))
  have l := prime_window L n R d z sv lp zp np hi
  have o : 10*K*z^L ≤ n.sqrt := by
    rw [mul_comm 2 L,pow_mul] at lo
    rcases le_total (10*K) (z^L) with a|a
    · exact (Nat.mul_le_mul_right _ a).trans (by rw [← sq]; exact lo)
    exact (Nat.mul_le_mul_left _ a).trans (by rw [← sq]; exact c2.trans cr)
  have p := (Nat.mul_le_mul_right d c3).trans cd
  exact (Nat.mul_le_mul_left K l).trans (by linarith)

theorem squareRootLaw_of_rough (rough : RoughQuotients) : SquareRootLaw :=
  squareRootLaw_of_sieves short_intervals rough

end
end Erdos708.IntegralBound.Root
