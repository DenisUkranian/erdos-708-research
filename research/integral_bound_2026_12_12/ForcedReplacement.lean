import PrimeTopUp
import Mathlib.Tactic

/-!
The *replacement* half of the minimal-failing-divisor argument (section 1
of the 12 Dec manuscript).  Unlike the earlier PrimeTopUp module, the
forcing of ALL p*d multiples is proved from the failure of a size-m cover.

The data "allocated" encode a factor of D/p allotted to every selected
site.  No pairwise coprimality is assumed between allocated factors.
-/
namespace Erdos708.ForcedReplacement
open Finset Erdos708.ForcedMultiples

private theorem allocated_product_dvd
    (S : Finset ℕ) (allocated : ℕ → ℕ)
    (h : ∀ y ∈ S, allocated y ∣ y) :
    (∏ y ∈ S, allocated y) ∣ ∏ y ∈ S, y := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      have hhead : allocated a ∣ a := h a (by simp)
      have htail : ∀ y ∈ S, allocated y ∣ y := by
        intro y hy
        exact h y (by simp [hy])
      exact Nat.mul_dvd_mul hhead (ih htail)

/-- If the assigned factors already multiply to a multiple of D/p,
replacing site b with ANY unused multiple of p*allocated(b) would
immediately give a product-divisibility cover of D of the same size. -/
theorem replacement_covers
    (B : Finset ℕ) (allocated : ℕ → ℕ)
    (D p b x : ℕ)
    (hb : b ∈ B) (hx : x ∉ B)
    (halloc : ∀ y ∈ B, allocated y ∣ y)
    (hD : D ∣ p * ∏ y ∈ B, allocated y)
    (hpx : p * allocated b ∣ x) :
    D ∣ ∏ y ∈ insert x (B.erase b), y := by
  classical
  have hrest : ∀ y ∈ B.erase b, allocated y ∣ y := by
    intro y hy
    exact halloc y (erase_subset _ _ hy)
  have hrestprod := allocated_product_dvd (B.erase b) allocated hrest
  have hfac : p * (∏ y ∈ B, allocated y) =
      (p * allocated b) * (∏ y ∈ B.erase b, allocated y) := by
    rw [← Finset.mul_prod_erase B allocated hb]
    ac_rfl
  have hDrest : D ∣ (p * allocated b) * ∏ y ∈ B.erase b, allocated y := by
    rw [← hfac]
    exact hD
  have hnew : D ∣ x * ∏ y ∈ B.erase b, y :=
    dvd_trans hDrest (Nat.mul_dvd_mul hpx hrestprod)
  have hxnot : x ∉ B.erase b := fun he => hx (erase_subset _ _ he)
  rw [Finset.prod_insert hxnot]
  exact hnew

/-- Main replacement-forcing lemma: if NO cover of size <= |B| can
cover D, then every interval site divisible by p*allocated(b)
must already be in B. -/
theorem forced_multiples_of_failed_cover
    (I B : Finset ℕ) (D p b : ℕ) (allocated : ℕ → ℕ)
    (hBI : B ⊆ I) (hb : b ∈ B)
    (halloc : ∀ y ∈ B, allocated y ∣ y)
    (hD : D ∣ p * ∏ y ∈ B, allocated y)
    (failure : ∀ C : Finset ℕ, C ⊆ I → C.card ≤ B.card →
      ¬ D ∣ ∏ y ∈ C, y) :
    ∀ x ∈ I, p * allocated b ∣ x → x ∈ B := by
  classical
  intro x hxI hpx
  by_contra hxB
  let C : Finset ℕ := insert x (B.erase b)
  have hxnot : x ∉ B.erase b := fun he => hxB (erase_subset _ _ he)
  have hCI : C ⊆ I := by
    intro y hy
    rcases mem_insert.mp hy with rfl | hy
    · exact hxI
    · exact hBI (erase_subset _ _ hy)
  have hc : C.card ≤ B.card := by
    have hBpos : 0 < B.card := Finset.card_pos.mpr ⟨b, hb⟩
    dsimp [C]
    rw [Finset.card_insert_of_notMem hxnot, card_erase_of_mem hb]
    omega
  have hd : D ∣ ∏ y ∈ C, y :=
    replacement_covers B allocated D p b x hb hxB halloc hD hpx
  exact failure C hCI hc hd

/-- Consequence of the swap argument and exact interval divisibility
count: no real logarithms or unproved forcing hypothesis remains.
The precise p-valuation of the chosen sites is an explicit premise. -/
theorem forced_prime_exponent_from_failure
    (s M D E p b : ℕ) (hp : p.Prime) (hE : 0 < E)
    (B : Finset ℕ) (hBI : B ⊆ Ioc s (s+M))
    (hb : b ∈ B) (allocated : ℕ → ℕ)
    (hd : 0 < allocated b)
    (halloc : ∀ y ∈ B, allocated y ∣ y)
    (hD : D ∣ p * ∏ y ∈ B, allocated y)
    (failure : ∀ C : Finset ℕ, C ⊆ Ioc s (s+M) →
      C.card ≤ B.card → ¬ D ∣ ∏ y ∈ C, y)
    (hexact : (∑ y ∈ B, y.factorization p) = E - 1) :
    M / (p * allocated b) < E := by
  apply forced_exponent_lower E p (allocated b) s M hp hd hE B hBI
  · exact forced_multiples_of_failed_cover (Ioc s (s+M)) B D p b
      allocated hBI hb halloc hD failure
  · exact hexact

/-- Convert the floor estimate to the useful *integer product* form.
It is valid even when p divides the allocated factor b. -/
theorem forced_integer_product_bound
    (s M D E p b : ℕ) (hp : p.Prime) (hE : 0 < E)
    (B : Finset ℕ) (hBI : B ⊆ Ioc s (s+M))
    (hb : b ∈ B) (allocated : ℕ → ℕ)
    (hd : 0 < allocated b)
    (halloc : ∀ y ∈ B, allocated y ∣ y)
    (hD : D ∣ p * ∏ y ∈ B, allocated y)
    (failure : ∀ C : Finset ℕ, C ⊆ Ioc s (s+M) →
      C.card ≤ B.card → ¬ D ∣ ∏ y ∈ C, y)
    (hexact : (∑ y ∈ B, y.factorization p) = E - 1) :
    M < (p * allocated b) * E := by
  let q := p * allocated b
  have hq : 0 < q := Nat.mul_pos hp.pos hd
  have hfloor : M / q < E := by
    simpa [q] using forced_prime_exponent_from_failure s M D E p b hp hE
      B hBI hb allocated hd halloc hD failure hexact
  have hEbound : M / q + 1 ≤ E := by omega
  have hdiv : M = (M / q) * q + M % q := by
    simpa [Nat.add_comm, Nat.mul_comm] using (Nat.mod_add_div M q).symm
  have hstrict : M < (M / q + 1) * q := by
    calc
      M = (M / q) * q + M % q := hdiv
      _ < (M / q) * q + q := Nat.add_lt_add_left (Nat.mod_lt M hq) _
      _ = (M / q + 1) * q := by ring
  have hbound : M < q * E := by
    calc
      M < (M / q + 1) * q := hstrict
      _ ≤ E * q := Nat.mul_le_mul_right q hEbound
      _ = q * E := Nat.mul_comm E q
  simpa [q] using hbound

#print axioms replacement_covers
#print axioms forced_multiples_of_failed_cover
#print axioms forced_prime_exponent_from_failure
#print axioms forced_integer_product_bound
end Erdos708.ForcedReplacement
