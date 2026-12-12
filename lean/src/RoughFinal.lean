import RoughLabels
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
