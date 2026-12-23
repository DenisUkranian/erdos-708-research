import Tight708
import NarrowCover708
import Reduction17

/-! Two units of saving for a short interval. -/
namespace Erdos708.IntegralBound
open Finset Article

theorem narrow_two {M s : ℕ} {A : Finset ℕ} (ha : A ⊆ Ioc 0 M)
    (hn : 2 ≤ A.card) (small : M ≤ 2400) :
    ∃ C ⊆ Ioc s (s+M), C.card + 2 ≤ 2*A.card ∧ (∏ a ∈ A,a) ∣ ∏ c ∈ C,c := by
  have hM : 2 ≤ M := by
    have h := card_le_card ha
    rw [Nat.card_Ioc] at h
    omega
  obtain ⟨H,hs,hc,W,wi,wc,hw,hf⟩ := Tight.two_sites ha hn (base_hall_all M hM small) s
  exact base_two_finish A H W M s ha hs hc wi wc hw hf

theorem Explicit.narrow {n M s : ℕ} {A : Finset ℕ} (r : Explicit.Obstruction n A M s)
    (one : deficit n = 1) : 2400 < M := by
  by_contra! small
  have hn := r.size_lb
  have sub : A ⊆ Ioc 0 M := fun i hi => mem_Ioc.mpr
    ⟨(by have := (r.bound i hi).1; omega),(r.bound i hi).2⟩
  obtain ⟨C,CI,saved,dvd⟩ := narrow_two (s := s) sub (by rw [r.size]; omega) small
  have l := Nat.sInf_le (s := coverSizes A M s) (m := C.card) ⟨C,CI,rfl,dvd⟩
  change tau A M s ≤ C.card at l
  rw [r.attains] at l
  rw [r.size] at saved
  unfold deficit at one
  omega

end Erdos708.IntegralBound
