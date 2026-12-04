# Coefficient two at density at least 3/8

**Status update.** This directory records the earlier partial results. The [external Lean proof and its analysis](../external_asymptotic_2026_12_04/) now give the unrestricted asymptotic.

Let $A$ be a set of $n$ distinct integers in $[2,M]$ with $M=\max A$. Put $\rho=n/M$. For an interval $I$ of $M$ consecutive integers, let $\tau(A,I)$ be the minimum number of elements whose product is divisible by $\prod_{a\in A}a$.

**Theorem.** For all sufficiently large $M$, uniformly over $A$ and $I$, if $\rho\ge3/8$ then $\tau(A,I)\le 2n$. On $[0.3750,0.3920]$ the fractional covering optimum is at most $2n-5\cdot10^{-10}M$, and the integral cover is at most $2n-2.5\cdot10^{-10}M$. No effective initial $M$ is asserted.

[Density proof](dual-density.md) · [Strict margin and padding below 3/8](strict-margin.md) · [Target estimates](target-estimates.md) · [Compatible prefixes](compatible-prefix.md) · [Recorded certificate](replay.txt)

## Scope of the finite computation

The previous analytic and finite certificate covered $\rho\ge0.3920$. The new closed interval is $[0.3750,0.3920]$. The integer verifier uses the harmonic mean-load parameter $\mu$ defined in the [proof](dual-density.md). Both branches are needed for an unrestricted statement.

| Density interval | Mean branch | Traversals | Visited boxes |
| --- | --- | ---: | ---: |
| $[0.3750,0.3920]$ | $\mu\ge1$ | 4 | 490,000,996 |
| $[0.3750,0.3920]$ | $\mu\le1$ | 3 | 4,959,533 |
| $[0.3700,0.3750]$ | $\mu\le1$ only | 1 | 102,427,895 |

The third row supplies only the low-mean branch. The separate saving in the theorem gives the eventual integral bound down to $3/8-10^{-10}$ by enlarging the source. That extension does not require an additional traversal. The full asymptotic at every smaller positive density is open.

## Replay

Run these commands in this directory with Python 3.9+ and a C++17 compiler.

```sh
python3 check_constants.py
python3 replay.py
```

The first command checks 72 logarithmic enclosures and their aggregate capacity using rational arithmetic. The second compiles all three verifiers, replays the eight closed density bands, compares the recorded node and Schur-leaf counts, and checks coverage. A default replay uses one thread. With OpenMP, use `DENSITY_THREADS=4 python3 replay.py`. The full replay traverses 597,388,424 boxes. Each box contains a continuum of real moment parameters. The [target estimates](target-estimates.md) and [prefix bounds](compatible-prefix.md) give the arithmetic bounds used for signed 64-bit products.

With Lean 4.30.0, the following files check finite rational identities and sign estimates. The uniform sieve transfer, passage to real limits, and LP argument have written proofs.

```sh
lean PairCorrection.lean
lean PrefixBounds.lean
lean Pulse.lean
lean DualRoundingCurve.lean
```

## Results below the density threshold

- [Common random rounding](pulse-bound.md) gives the uniform upper bound $2n+(5-2\sqrt6)M+o(M)$. The note includes the obstruction to a smaller uniform per-row error.
- [A fixed-density curve](density-curve.md) gives $\tau(A,I)/M\le(1+5\rho-\sqrt{1-2\rho+9\rho^2})/2+o(1)$ for $0<\rho\le1/2$.
- [Limitation of these particular moments](moment-obstruction.md) exhibits a feasible parameter point for the relaxed tests. The subsequent [mixed-incidence work](../mixed_incidences_2026_12_04/) adds information about the source.
- [Further analytic bounds and partial rational alignment](additional-bounds.md) cover reciprocal mass at least $1.26$, improve the coefficient three at fixed density, and give small covers under stated congruence conditions. Run `python3 verify_mass.py` and `lean Erdos708Checks.lean` for the supplementary exact checks.
