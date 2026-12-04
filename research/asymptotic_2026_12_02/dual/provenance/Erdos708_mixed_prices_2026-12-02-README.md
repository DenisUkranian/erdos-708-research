# Mixed prices and reciprocal mass

The results compare the canonical interval [1,M] with an arbitrary interval of M consecutive integers. A row load is the sum of its prime valuations weighted by prices in [0,1]. The unrestricted asymptotic remains open.

| Result | Proof | Lean verification |
| --- | --- | --- |
| All positive exterior prices at least 1/2, with arbitrary prices on primes up to $M^{o(1)}$. | [SubpowerCore_RU.md](../SubpowerCore_RU.md), [RootedMixedFull_RU.md](../RootedMixedFull_RU.md) | [GrowingCore.lean](../GrowingCore.lean), [RootedMixedFull.lean](../RootedMixedFull.lean) |
| Quantitative constraints on the remaining mixed case. | [RemainingPrices_RU.md](../RemainingPrices_RU.md) | Uses both small-core comparisons |
| All positive prices at least 1/2 on an arbitrary support, with arbitrary prices on a fixed finite set of primes. | [FixedCore_RU.md](../FixedCore_RU.md), [RootedMixedFull_RU.md](../RootedMixedFull_RU.md) | [RootedMixedFull.lean](../RootedMixedFull.lean), [MixedHalfOverlap.lean](../MixedHalfOverlap.lean) |
| For weighted reciprocal mass at least 1.263 the dual value is at most $2n−M/4000+o(M)$ for arbitrary prices and shifts. | [MassThreshold_RU.md](../MassThreshold_RU.md) | [MassThreshold.lean](../MassThreshold.lean) |
| All positive exterior prices at least 0.605, with a small-prime core. | [SplitTriangle_RU.md](../SplitTriangle_RU.md) | [SplitTriangle.lean](../SplitTriangle.lean) |
| Independent proof with exterior prices at least 0.62. | [AdaptivePairs_RU.md](../AdaptivePairs_RU.md) | [AdaptivePairs.lean](../AdaptivePairs.lean) |
| Independent local certificate for prices at least 1/2 on primes at least $M^{1/10}$. | [RootedTenth_RU.md](../RootedTenth_RU.md) | [RootedTenth.lean](../RootedTenth.lean) |
| Prices at least 1/2 on primes at least $M^{1/9}$. | [RootedNinth_RU.md](../RootedNinth_RU.md) | [RootedNinth.lean](../RootedNinth.lean), [MixedHalfOverlap.lean](../MixedHalfOverlap.lean) |
| Unit and light prices under a bound on the reciprocal mass of predecessors. | [UnitAnchors_RU.md](../UnitAnchors_RU.md) | [UnitAnchors.lean](../UnitAnchors.lean) |
| Bound $2n−n²/(5M)+o(M)$ for saturated prime-pair graphs, with an explicit residual deficit for general subfamilies. | [WeightedGraph_RU.md](../WeightedGraph_RU.md) | [WeightedGraph.lean](../WeightedGraph.lean) |

`Erdos708.lean` states the problem and the conditional deduction of the asymptotic. Written proofs supply the sieve, Mertens estimates, probability comparisons and limiting arguments. Lean checks the combinatorial algebra and finite certificates.

Use Lean 4.30.0. Run `lean MassThreshold.lean`, `lean SplitTriangle.lean` and the other individual files in the parent directory. The Python verification at threshold $M^{1/9}$ uses only the standard library.
