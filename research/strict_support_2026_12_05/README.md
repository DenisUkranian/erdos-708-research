# Strict covers at positive density and with restricted prime support

Let $A\subseteq[2,M]$ consist of $n$ distinct integers and let $I$ be any interval of $M$ consecutive integers. Write $\tau(A,I)$ for the smallest number of distinct positions in $I$ whose product is a multiple of $\prod A$. The interval length $M$ may equal or exceed the largest source entry. Each eventual bound below is uniform in the shift.

| Hypothesis | Conclusion |
|---|---|
| $n/M\ge0.1473$ | For sufficiently large $M$, there is a fixed positive proportional saving below $2n$, hence $\tau\le2n-2$. More generally this holds above any fixed density greater than the integral $\kappa$ specified in the proof. The argument refines the comparison in begcdn's asymptotic. [Proof and rational check](density-threshold.md). |
| All source prime factors exceed $\exp((\log M)^{1-\delta})$ for a sufficiently small absolute $\delta>0$ | For sufficiently large $M$ and $n\ge2$, a layerwise cover uses at most $2n-2$ positions. This also works for all rows with an identical part supported on the smaller primes. [Proof](rough-exact-proof.md). |
| Each source row has either at most $(\log\log M)/3$ prime factors or many prime factors exceeding the same cutoff | For sufficiently large $M$ and $n\ge2$, a layerwise cover uses at most $2n-2$ positions. In particular it suffices to have at most $(\log\log M)/4$ distinct prime factors at or below the cutoff in every row. [Precise hypotheses and proof](high-macro-exact-proof.md). |
| For fixed $\delta>0$ and sufficiently small fixed $\epsilon>0$, every row has a full power with base above $M^\epsilon$ and all such powers are at least $M^\delta$ | For sufficiently large $M$ and $n\ge2$, a layerwise cover uses at most $2n-2$ positions. This includes positive-density examples and permits arbitrarily many prime factors in the small part. [Proof](separated-support.md). |

The three direct matching proofs build on the primary and backup placement of Chen Zhisui (zsc907). For the transition regime of his manuscript, a separate third-moment argument gives a strict Hall margin for the two-choice special tickets. It removes dummy requests in that matching and gives a precise sufficient condition for mixing in one-choice tickets. This is a step within the construction. The ledger of small factors still needs an exact bound in general. [Matching argument and remaining hypotheses](paired-head-margin.md) · [Chen's pinned manuscript](https://github.com/zsc907/Erdos_708_solution/blob/ee6aa1381f356ab527f8626c54e4698ab930e268/paper/erdos-708-paper-arxiv-en.tex#L99-L178).

## Verification

The exact rational threshold check runs with `python3 verify_density_threshold.py`. The new Lean 4.33.1 modules [HalfSamplingGap](HalfSamplingGap.lean) and [LighterBin](LighterBin.lean) check the pointwise threshold gap and the divisor and intersection inequalities for the lighter bin. Each can be checked with `lake env lean /path/to/module.lean` from the pinned [Mathlib project](../external_asymptotic_2026_12_04/). The density cutoff, moment transfer, sieve, and matching estimates have written proofs. The [fixed-prime pricing lemma](dual-rigidity.md) records the dependence on begcdn's periodic half-sampling certificate.

The unrestricted exact problem remains open. In particular the new density theorem leaves densities such as $n/M=1/10$ with no extra restriction on prime support. The earlier [finite Hall proof](../exact_2026_12_05/finite-cofactor-hall.md) checks all $n\le100$ at unrestricted lengths. See the [proof status](../../STATUS.md) for the other ranges.
