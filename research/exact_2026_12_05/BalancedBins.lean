import Std

namespace EP708

/-- A nonempty bin has its maximum atom in `head`, with all other atoms
in `body`. The empty bin is represented by (1, 1). -/
structure Bin where
  head : Nat
  body : Nat

def Bin.total (b : Bin) : Nat := b.head * b.body

def Bin.push (b : Bin) (x : Nat) : Bin :=
  if b.head ≤ x then ⟨x, b.total⟩ else ⟨b.head, b.body * x⟩

theorem Bin.push_total (b : Bin) (x : Nat) :
    (b.push x).total = b.total * x := by
  unfold Bin.push
  split <;> simp [Bin.total, Nat.mul_comm, Nat.mul_left_comm]

theorem Bin.push_body_le (b : Bin) (x : Nat) : (b.push x).body ≤ b.total := by
  unfold Bin.push
  split
  · exact Nat.le_refl _
  · rename_i h
    change b.body * x ≤ b.head * b.body
    rw [Nat.mul_comm b.head]
    exact Nat.mul_le_mul_left b.body (Nat.le_of_lt (Nat.lt_of_not_ge h))

structure Bins where
  left : Bin
  right : Bin

def Bins.add (s : Bins) (x : Nat) : Bins :=
  if s.left.total ≤ s.right.total then ⟨s.left.push x, s.right⟩
  else ⟨s.left, s.right.push x⟩

def Bins.good (s : Bins) : Prop :=
  s.left.body ≤ s.right.total ∧ s.right.body ≤ s.left.total

theorem Bins.add_good (s : Bins) (x : Nat) (hx : 1 ≤ x) (hs : s.good) :
    (s.add x).good := by
  unfold Bins.add
  split
  · rename_i h
    exact ⟨Nat.le_trans (s.left.push_body_le x) h,
      Nat.le_trans hs.2 (by simpa [Bin.push_total] using
        (Nat.mul_le_mul_left s.left.total hx))⟩
  · rename_i h
    exact ⟨Nat.le_trans hs.1 (by simpa [Bin.push_total] using
        (Nat.mul_le_mul_left s.right.total hx)),
      Nat.le_trans (s.right.push_body_le x) (Nat.le_of_lt (Nat.lt_of_not_ge h))⟩

theorem Bins.add_total (s : Bins) (x : Nat) :
    (s.add x).left.total * (s.add x).right.total =
      (s.left.total * s.right.total) * x := by
  unfold Bins.add
  split <;> simp [Bin.push_total, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]

def splitBins : List Nat → Bins
  | [] => ⟨⟨1,1⟩, ⟨1,1⟩⟩
  | x :: xs => (splitBins xs).add x

theorem splitBins_spec (xs : List Nat) (h : ∀ x ∈ xs, 1 ≤ x) :
    (splitBins xs).good ∧ (splitBins xs).left.total * (splitBins xs).right.total = xs.prod := by
  induction xs with
  | nil => exact ⟨⟨Nat.le_refl 1, Nat.le_refl 1⟩, rfl⟩
  | cons x xs ih =>
    obtain ⟨hgood, htotal⟩ := ih (fun y hy => h y (by simp [hy]))
    exact ⟨Bins.add_good _ _ (h x (by simp)) hgood,
      by simp [splitBins, Bins.add_total, htotal, Nat.mul_comm]⟩

/-- Each balanced ticket with head q and body u has q*u² ≤ total source
product, which is the endpoint-error bound in the Hall estimates. -/
theorem splitBins_body_sq (xs : List Nat) (h : ∀ x ∈ xs, 1 ≤ x) :
    let s := splitBins xs
    s.left.head * s.left.body * s.left.body ≤ xs.prod ∧
    s.right.head * s.right.body * s.right.body ≤ xs.prod := by
  obtain ⟨hg, ht⟩ := splitBins_spec xs h
  rw [← ht]
  constructor
  · exact Nat.mul_le_mul_left _ hg.1
  · change (splitBins xs).right.total * (splitBins xs).right.body ≤
      (splitBins xs).left.total * (splitBins xs).right.total
    rw [Nat.mul_comm (splitBins xs).left.total]
    exact Nat.mul_le_mul_left _ hg.2

#print axioms splitBins_body_sq
end EP708
