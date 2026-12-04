# Lean formalization and exact covering bounds

The pinned Lean theorem by [@begcdn](https://github.com/begcdn/erdos-708/tree/bb2a4ae9851a5fb7dca7388cc872395f7dbbe42f) proves the corrected universal at-most-cardinality upper asymptotic for positive target intervals. [SignedAsymptotic.lean](SignedAsymptotic.lean) applies the local signed-interval transfer to this theorem. The [article's Lean development](../article_2026_12_04/) formalizes the classical lower bound and assembles the limit $g(n)/n\to2$. The strong inequality $g(n)\le2n$ for arbitrary sources and all $n$ remains open.

## Checked statements

[Mathematical explanations of these modules](HUMAN_PROOF.md).

| Module | What Lean checks |
| --- | --- |
| [CoverBudget](CoverBudget.lean) and [SignedAndFinite](SignedAndFinite.lean) | Repository-owned positive budget definition and transfer by reflection and zero. The finite proofs give $g(1)=1$, $g(2)=2$ and signed $2n$ covers for $M\le2n$ or average distinct-prime count at most two. |
| [SignedAsymptotic](SignedAsymptotic.lean) | Application of the transfer to the credited positive-interval upper theorem. |
| [IntervalCounts](IntervalCounts.lean) | Exact floor counts, error at most one, and two-base inclusion-exclusion for coprime bases. For bases at least two, the surviving count is at least $M/(3d)-4$. |
| [PairCoverPipeline](PairCoverPipeline.lean) and [IntervalLevelCover](IntervalLevelCover.lean) | Finite Hall matching, forest accounting at shared sites, restoration by highest valuations, conversion of prime-power level covers to product divisibility, and an unconditional $2n$ cover if every source element has at most two distinct prime factors. |
| [HallOccupancy](HallOccupancy.lean) | Reducing Hall's condition to grouped demands, and bounding the size of a candidate union by finite first and second moments. |
| [OccupancyAnalytic](OccupancyAnalytic.lean) | The finite occupancy identities and the analytic comparison from the specified moments and empty-site bounds through $\lambda=1.7$. This covers both the low-intensity comparison and the full $[1.5,1.7]$ band. |
| [LargeMean](LargeMean.lean) | A short variance-only hinge comparison above mean $11/3$ and a canonical raw-moment comparison above mean $2$. The latter checks the exact shifted comparison for arbitrary capped prices when a pool satisfying $|Q|^2\le M$ already has mean at least $2$. |
| [AdaptiveTransfer](AdaptiveTransfer.lean) | Adaptive reciprocal mass budgets, one-sided hinge bounds, squarefree modulus counting and moment discrepancy, finite Bernoulli exponential and absolute moment bounds, and assembly of the finite comparison. |
| [MomentObstruction](MomentObstruction.lean) | Matching rational moments through rank two, impossibility of improving the hinge factor by a compatible polynomial in this abstract model, and finite valuation covering and pruning bounds. |
| [ExactFiniteScreen](ExactFiniteScreen.lean) and [ExactFiniteLifting](ExactFiniteLifting.lean) | All five finite screens run using kernel reduction. Lean also checks prime-unit and divisor augmentation, the large-prime row step, and a repair using $\gcd(D,a)$ when a multiple of the row $a$ is already selected. The written [finite covering argument](exact-finite-screen.md) joins the screens and lifting to obtain upper bounds $16,19,22,25,28$ at sizes $10,11,12,13,14$ from $g(9)\le13$. |
| [ExactFiniteCutoff](ExactFiniteCutoff.lean) | The numerical contradiction for four terminal groups and the bound that fits a group into every divisor slot. |
| [IndependentRestoration](IndependentRestoration.lean) | Restore a peeled row with a sufficiently large designated prime at cost at most two positions. The initial covered demand may already contain the designated primes. This gives exact covers when the retained core has average distinct-prime count at most two. |

## Remaining formal proof dependencies

- The earlier computer-assisted upper bound at nine still needs a complete Lean proof in this repository.
- The [exact finite argument](exact-finite-screen.md) still needs a Lean theorem assembling the five screens, including termination of the factor coalescing procedure and the highest-valuation union bound for the computed hard sets.
- The [four-distinct-prime theorem](../alternative_routes_2026_12_04/three-prime-factors.md) uses arithmetic Hall estimates uniform in $M$ and the shift. The Hall-to-cover implication is formalized, while the full arithmetic construction verifying its hypotheses remains in the written proof.
- The [occupancy proof](../alternative_routes_2026_12_04/occupancy-route.md) still uses written interval moment and sieve estimates. The upper occupancy band $1.7<\lambda\le2.171$ uses the separately replayed exact-arithmetic certificate. Applying the finite moment and discrepancy bounds to the actual prime cutoffs and periodic loads, and deriving the final asymptotic rate for the [adaptive transfer](../alternative_routes_2026_12_04/adaptive-transfer.md), remain in the written proof.
- The [synthetic interval construction](../alternative_routes_2026_12_04/synthetic-interval-obstruction.md) still uses written probabilistic generation and prime estimates. Its finite covering bounds and the separate rank-two moment obstruction have Lean checks.

## Reproduce the Lean checks

Use Python 3.9 or later and a Lean toolchain manager. The pinned checkout selects Lean and Mathlib 4.33.1.

```sh
git clone https://github.com/begcdn/erdos-708.git /tmp/erdos708-upstream
git -C /tmp/erdos708-upstream checkout bb2a4ae9851a5fb7dca7388cc872395f7dbbe42f
(cd /tmp/erdos708-upstream && lake exe cache get && lake build)
python3 research/formalization_2026_12_04/replay.py /tmp/erdos708-upstream
```

The replay compiles the modules in dependency order and checks the reported axioms. The accepted axioms are `propext`, `Classical.choice`, and `Quot.sound`. The budget and finite signed results, interval counts, and restoration also build with only Mathlib and local module imports. [Independent upper-route audit](../article_2026_12_04/upper-route-audit.md).
