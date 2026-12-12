import RootRange

namespace Erdos708.IntegralBound
open Finset

/-- Edges are indexed by their products. They are ordered with the smaller prime first. -/
structure SPGraph where
  A : Finset ℕ
  M : ℕ
  s : ℕ
  p : ℕ → ℕ
  q : ℕ → ℕ
  f : ℕ → ℕ
  P : ∀ a ∈ A, (p a).Prime
  Q : ∀ a ∈ A, (q a).Prime
  ord : ∀ a ∈ A, p a ≤ q a
  row : ∀ a ∈ A, a = p a * q a
  bound : ∀ a ∈ A, 2 ≤ a ∧ a ≤ M
  site : ∀ a ∈ A, f a ∈ Ioc s (s+M)
  fit : ∀ a ∈ A, a ∣ f a

namespace SPGraph
variable (G : SPGraph)
def sites := G.A.image G.f
def rows (x : ℕ) := G.A.filter (fun a => G.f a = x)
def labels (x : ℕ) := (G.rows x).image G.p ∪ (G.rows x).image G.q
def primes := G.A.image G.p ∪ G.A.image G.q
def demand (p : ℕ) := (∏ a ∈ G.A, a).factorization p
def used (p : ℕ) := (G.sites.filter (fun x => p ∈ G.labels x)).card
def S := ∑ x ∈ G.sites, ((G.labels x).card - 1)
def T := G.primes.filter (fun p => p^2 ∈ G.A ∨
  (p^2 ≤ G.M ∧ G.used p + 2 ≤ G.demand p))

end SPGraph
end Erdos708.IntegralBound
