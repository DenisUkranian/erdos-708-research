import IntegralLedger
import LayerCount
import StrictPower
import SamplingGap

/-!
Scaled sums for Lemmas 5 and 8. A common denominator D can also clear the
finite averages. The comparison of the sampled sums across intervals is
a hypothesis of the reduction, distinct from the pointwise remainder.
-/
namespace Erdos708.IntegralBound

structure SampledSite where
  bases : List Nat
  w : Nat → Int
  samples : List (Nat → Int)
  avg : Int
  raw : Int

def SampledSite.full (a : SampledSite) := (a.bases.map a.w).sum
def SampledSite.loss (a : SampledSite) := a.raw - a.full

structure SampleOK (D : Int) (a : SampledSite) : Prop where
  bounded : ∀ p ∈ a.bases, a.w p ≤ D
  subs : ∀ s ∈ a.samples, ∀ p ∈ a.bases, 0 ≤ s p ∧ s p ≤ a.w p
  symm : (a.samples.map (complement a.w)).Perm a.samples
  nonempty : 0 < a.samples.length
  avg_eq : (a.samples.map (fun s => sampleIncr D a.w s 0 a.bases)).sum =
    (a.samples.length : Int) * a.avg
  cap : a.full = a.raw ∨ D ≤ a.full ∧ a.full ≤ a.raw

theorem sum_le {α : Type} (xs : List α) (f g : α → Int)
    (h : ∀ i ∈ xs, f i ≤ g i) : (xs.map f).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have ha := h x (by simp)
    have hb := ih (fun y hy => h y (by simp [hy]))
    simp only [List.map_cons, List.sum_cons]
    omega

def targetHinge (D : Int) (a : SampledSite) := hinge D a.raw
def weight (D : Int) (a : SampledSite) := capped D a.full

/-- Pointwise remainder summed before applying the interval comparison. -/
theorem target_gap (D : Int) (hD : 0 < D) (sites : List SampledSite)
    (ok : ∀ a ∈ sites, SampleOK D a) :
    2 * (sites.map SampledSite.avg).sum + 2 * (sites.map SampledSite.loss).sum +
    (sites.map (weight D)).sum ≤ 2 * (sites.map (targetHinge D)).sum := by
  induction sites with
  | nil => simp
  | cons a sites ih =>
    have ha := ok a (by simp)
    have ht := ih (fun y hy => ok y (by simp [hy]))
    have h := sampling_gap D (by omega) a.w a.bases ha.bounded a.samples ha.subs ha.symm
    rw [ha.avg_eq, ← Int.mul_assoc, Int.mul_comm 2 (a.samples.length : Int),
        Int.mul_assoc] at h
    have hi : 2*a.avg ≤ 2*hinge D a.full - weight D a :=
      Int.le_of_mul_le_mul_left h (by exact_mod_cast ha.nonempty)
    have eq : targetHinge D a = hinge D a.full + a.loss := by
      have := ha.cap
      unfold targetHinge hinge SampledSite.loss
      omega
    simp only [List.map_cons, List.sum_cons]
    omega

/-- Witness counts for each individual prime, with no disjointness condition. -/
structure WitnessOK (D : Int) (ps : List Entry) (ws : List Int) (w2 w3 : Int) : Prop where
  distinct : (ps.map Entry.p).Nodup
  parity : ∀ e ∈ ps, 2 ≤ e.p ∧ (e.p = 2 ∨ e.p % 2 = 1)
  many : ∀ e ∈ ps, ∀ t : Int, 0 < t → t ≤ witness D e → (e.p : Int) ≤ layerCount ws t
  two : ∀ e ∈ ps, e.p = 2 → witness D e ≤ w2
  three : ∀ e ∈ ps, e.p = 3 → witness D e ≤ w3

theorem overlap (D : Int) (ps : List Entry) (ws : List Int) (w2 w3 : Int)
    (hp : ∀ e ∈ ps, good D e) (hw : ∀ v ∈ ws, 0 ≤ v)
    (h2 : 0 ≤ w2) (h3 : 0 ≤ w3) (h : WitnessOK D ps ws w2 w3) :
    2 * (ps.map (witness D)).sum ≤ ws.sum + min w2 w3 := by
  apply layer_cake _ _ _ _ _ hw h2 h3
  · intro t ht
    let active := ps.filter (fun e => decide (t ≤ witness D e))
    let n := (ws.filter (fun v => decide (t ≤ v))).length
    have hd : (active.map Entry.p).Nodup :=
      (List.filter_sublist.map Entry.p).nodup h.distinct
    have mem : ∀ p ∈ active.map Entry.p, ∃ e ∈ ps, e.p = p ∧ t ≤ witness D e := by
      intro p hq
      obtain ⟨e,he,rfl⟩ := List.mem_map.mp hq
      obtain ⟨hm,hv⟩ := List.mem_filter.mp he
      exact ⟨e,hm,rfl,of_decide_eq_true hv⟩
    have hc := prime_layer_count (active.map Entry.p) n t w2 w3 hd (by
      intro p hq
      obtain ⟨e,he,rfl,hte⟩ := mem p hq
      have hh : (e.p : Int) ≤ n := h.many e he t ht hte
      exact ⟨(h.parity e he).1,(h.parity e he).2,by omega⟩)
      (by intro hh; obtain ⟨e,he,he2,hte⟩ := mem 2 hh; exact Int.le_trans hte (h.two e he he2))
      (by intro hh; obtain ⟨e,he,he3,hte⟩ := mem 3 hh; exact Int.le_trans hte (h.three e he he3))
    rw [List.length_map] at hc
    unfold layerCount
    rw [List.filter_map, List.length_map]
    exact hc
  · intro v hv
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hv
    have := hp e he
    unfold good at this
    unfold witness
    omega

/-- Explicit hypotheses on the exceptional prime, in the notation of Lemma 8. -/
structure PowerData (D w2 w3 E : Int) where
  X : Int
  K : Int
  z : Int
  z2 : Int
  floor : 1 ≤ X
  price : 0 ≤ z ∧ z ≤ D
  top : K ≤ 2*D
  high : 2*D < K+z
  third : 4*D < 3*K
  small : X < 2 → 91*D < 50*K
  middle : 2 ≤ X → X < 4 → 82*D < 50*K
  two : 0 ≤ w2 ∧ w2 ≤ D
  three : 0 ≤ w3 ∧ w3 ≤ D
  price2 : 0 < w2 → 6*z2 < D
  mixed : 0 < min w2 w3 → 2 ≤ X → w2 ≤ 2*D-K
  pure : K-D + max (K-D-z) 0 - (D-z) ≤ E
  four : 0 < min w2 w3 → 4 ≤ X → min (D-2*z2) (K-D) ≤ E

/-- Equation (10) from the sampled comparison, cap transfer, witness and
power estimates. excess is the canonical sum of (W-2D)₊. -/
theorem strict_surplus (D excess E w2 w3 : Int) (sites : List SampledSite)
    (ps : List Entry) (hD : 0 < D) (hp : ∀ e ∈ ps, good D e)
    (ok : ∀ a ∈ sites, SampleOK D a)
    (transfer : excess + (ps.map (first D)).sum + E ≤
      (sites.map SampledSite.avg).sum + (sites.map SampledSite.loss).sum)
    (hw : WitnessOK D ps (sites.map (weight D)) w2 w3)
    (p : PowerData D w2 w3 E) :
    (ps.map (first D)).sum + (ps.map (witness D)).sum <
      (sites.map (targetHinge D)).sum - excess := by
  have gap := target_gap D hD sites ok
  have ov := overlap D ps (sites.map (weight D)) w2 w3 hp (by
    intro v hv
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hv
    unfold weight capped hinge
    omega) p.two.1 p.three.1 hw
  have st := strict_power D p.X p.K p.z p.z2 w2 w3 E hD p.floor p.price p.top p.high
    p.third p.small p.middle p.two p.three p.price2 p.mixed p.pure p.four
  omega

end Erdos708.IntegralBound

