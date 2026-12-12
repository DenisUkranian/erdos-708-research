import WideRangeBridge

namespace Erdos708.IntegralBound

/-- The first q multiples of d strictly after start give distinct sites in
the layer. Their f-values need not be distinct. -/
theorem witness_multiples (M start q d : Nat) (f : Nat → Int) (t : Int)
    (hd : 0 < d) (hm : q*d ≤ M)
    (ht : ∀ i ∈ List.range' (start+1) M, d ∣ i → t ≤ f i) :
    (q : Int) ≤ layerCount ((List.range' (start+1) M).map f) t := by
  let J := (List.range' (start / d + 1) q).map (fun k => k*d)
  have nd : J.Nodup :=
    List.Nodup.map (fun _ _ h => Nat.mul_right_cancel hd h) (List.nodup_range' 1)
  unfold layerCount
  rw [List.filter_map, List.length_map, Nat.cast_le]
  have size : J.length = q := by simp only [J, List.length_map, List.length_range']
  rw [← size]
  apply List.Subperm.length_le
  apply List.subperm_of_subset nd
  intro i hi
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hi
  rw [List.mem_range'_1] at hk
  have site : k*d ∈ List.range' (start+1) M := by
    rw [List.mem_range'_1]
    have lo := Nat.lt_mul_div_succ start hd
    rw [Nat.mul_comm] at lo
    have lo' := Nat.mul_le_mul_right d hk.1
    have hi' := Nat.mul_le_mul_right d (show k ≤ start / d + q by omega)
    rw [Nat.add_mul] at hi'
    have := Nat.div_mul_le_self start d
    omega
  exact List.mem_filter.mpr ⟨site, decide_eq_true (ht _ site (Nat.dvd_mul_left d k))⟩

#print axioms witness_multiples
end Erdos708.IntegralBound
