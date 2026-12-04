# Erdős–Surányi Problem 708

**Status on 4 December 2026.** The external Lean proof by **@begcdn**, with OpenAI Codex assistance, establishes $g(n)=(2+o(1))n$ when combined with the classical lower bound. It supplies the uniform hinge comparison missing from the earlier approach in this repository. The exact all-$n$ bound $g(n)\le 2n$ remains open. The catalogue submission against its corrected statement is pending.

[Full asymptotic and verification](research/external_asymptotic_2026_12_04/) · [Lean formalization and exact covers](research/formalization_2026_12_04/) · [Alternative proofs and quantitative bounds](research/alternative_routes_2026_12_04/) · [Proof status](STATUS.md) · [Density certificate](research/density_2026_12_04/) · [Mixed prime divisors](research/mixed_incidences_2026_12_04/) · [Eleven-percent theorem for the low-mass family](research/mixed_incidences_2026_12_04/eleven-percent.md) · [2 December results and verification](research/asymptotic_2026_12_02/README.md) · [Erdős Problem 708](https://www.erdosproblems.com/708)

## Problem

Let $A$ consist of $n$ distinct integers at least 2, and let $M=\max A$. For an interval $I$ of $M$ consecutive positive integers, $\tau(A,I)$ is the least size of a subset $B\subseteq I$ satisfying
$$
\prod_{a\in A}a\mid\prod_{b\in B}b.
$$
Then $g(n)=\sup_{A,I}\tau(A,I)$. Erdős and Surányi proved the lower bound $g(n)\ge(2-o(1))n$ and $g(3)=4$. See the [problem record and historical references](https://www.erdosproblems.com/708).

A level cover requires at least as many multiples of each prime power in $B$ as in $A$. Its minimum size is denoted $H(A,I)$, with $\tau(A,I)\le H(A,I)$.

<a id="proved-regimes-and-bounds"></a>

## Earlier results in this repository

| Range or hypothesis | Result | Proof |
| --- | --- | --- |
| Arbitrary source, density, and shift | $H(A,I)\le(3+o(1))n$ | [Uniform coefficient three](research/uniform_three_2026_11_26/README.md) |
| $n/M\ge3/8$, sufficiently large $M$ | $\tau(A,I)\le2n$ | [Density proof and finite certificate](research/density_2026_12_04/) |
| $M\ge n^{10000/8201}$, sufficiently large $n$ | $H(A,I)\le2n+O(n^{1-c})$ for an absolute $c>0$ | [Sparse-source transfer](research/sparse_threshold_2026_11_26/TRIPLE_TRANSFER.md) |
| $M\ge(n-0.0001n^{1/4})^2$, sufficiently large $n$ | $\tau(A,I)\le2n-0.001n^{1/4}$, with a stronger saving for $M\ge4n^2$ | [Near-quadratic theorem](research/asymptotic_2026_12_02/foundations/quadratic/proof.md) |
| Fixed $n/M\ge\rho>0$ | $\tau(A,I)\le(3-\rho^2/400)n+o_\rho(n)$ | [Positive-density improvement](research/asymptotic_2026_12_02/dual/BelowThree_RU.md) |

These are project results under the stated hypotheses. The links identify which steps have an exact replay or Lean check. The [claim ledger](research/asymptotic_2026_12_02/CLAIMS.md) records the remaining proof dependencies.

## 4 December results

- The [Lean formalization](research/formalization_2026_12_04/) checks the signed reduction, the exact cases $g(1)=1$ and $g(2)=2$, exact $2n$ covers for sources of at most two distinct prime factors per element, and several analytic and combinatorial components of the alternative proofs. A [new finite screen](research/formalization_2026_12_04/exact-finite-screen.md) gives upper bounds for sizes ten through fourteen from the previously computed upper bound at nine.
- The [density certificate](research/density_2026_12_04/) proves an eventual integral cover of size at most $2n$ for $n/M\ge3/8$ with arbitrary prices and shifts. Its full replay requires both mean branches.
- The [mixed incidence theorem](research/mixed_incidences_2026_12_04/) measures the contribution of two heavy primes and one light prime, or one heavy prime and at least three light primes. The same-prime overlap test gives a separate necessary condition at a dual optimum.
- The [three-price criterion](research/mixed_incidences_2026_12_04/rank-three-cap.md) proves the coefficient two if $Q_A/2+T_A/3\le\rho+o(1)$ or $Q_A\le3\rho/2+o(1)$. Counting divisors at each [price level](research/mixed_incidences_2026_12_04/price-levels.md) extends the family $\mu\le4\rho$ to $\rho\le\sqrt3/16$. [Combining two savings in the triple count](research/mixed_incidences_2026_12_04/eleven-percent.md) extends this sufficient range to $\rho\le11/100$. These restrictions concern price vectors. The density theorem covers all price vectors in its range.

## Earlier December results

- [Optimal prices up to one third](research/asymptotic_2026_12_02/dual/OptimalThird_RU.md). A fixed-gap positive-density counterexample must have a positive quadratic reciprocal moment of prices at most $1/3$ in every optimal dual vector. The proof gives an explicit lower bound and also treats concentrated background load.
- [Mixed external prices and a growing small-prime core](research/asymptotic_2026_12_02/dual/FullMixedCore_RU.md). The two-threshold comparison is proved for external prices in $[0,1/2]\cup\{1\}$ with arbitrary prices on primes $\le M^{o(1)}$. Further comparisons cover [a wider mixed band near unit prices](research/asymptotic_2026_12_02/dual/WideNearUnitCore_RU.md), [all nonzero external prices from $511/1026$](research/asymptotic_2026_12_02/dual/BelowHalfWide_RU.md), and [large weighted reciprocal mass](research/asymptotic_2026_12_02/dual/MassThreshold_RU.md).
- [Exact $2n$ covers with arbitrary cofactors](research/asymptotic_2026_12_02/dual/ColoredProfiles_RU.md). There are additional exact covers for [two largest primes near the cubic scale](research/asymptotic_2026_12_02/dual/NearCubicPairs_RU.md) and for [compatible mixtures of several cofactor families](research/asymptotic_2026_12_02/dual/SeparatedCore_RU.md).
- [Foundations and finite computations](research/asymptotic_2026_12_02/foundations/README.md). Includes uniform bounds near the quadratic threshold, families with coefficient one, semiprimes, a finite all-$n$ bound, and an exact exclusion of one branch of the $g(9)$ search.

## Finite cases — provenance matters

| $n$ | Status in this archive |
| --- | --- |
| 6 | $g(6)=8$ in the [finite-case package](research/finite_bounds_g6_g9/), with its stated prior dependencies. |
| 7 | [Computer-assisted claim $g(7)=9$](research/g7_exact/) with exact certificates and upstream finite-case bounds. The complete verifier has no new replay in this release. |
| 8 | [Computer-assisted $g(8)=11$](research/g8_exact/). The lower bound is unconditional. The replayed upper certificate uses $g(7)\le9$, $g(6)\le8$, and $g(5)\le6$. |
| 9 | [$12\le g(9)\le13$](research/g9_12_or_13/). The lower witness is unconditional; the replayed upper bound uses $g(8)\le11$ and its dependencies. The [December computation](research/asymptotic_2026_12_02/foundations/g9/README.md) excludes one branch of a possible upper-12 proof. The exact value remains open here. |
| 10–14 | [Upper bounds $16,19,22,25,28$](research/formalization_2026_12_04/exact-finite-screen.md) in increasing order of size, from $g(9)\le13$. Lean verifies the finite screens. |

## Core weighted approach

For prices $0\le w_p\le1$, set $X_w(v)=\sum_{p\le M}w_p v_p(v)$ and
$$
\Phi_A(w)=\sum_{a\in A}X_w(a)-\sum_{b\in I}(X_w(b)-1)_+.
$$
At fixed positive density the maximum of $\Phi_A$ is the fractional product-cover cost, and rounding a vertex adds at most $\pi(M)=o(n)$. The external two-threshold comparison gives the uniform $2n+o(M)$ bound for this maximum. The [proof overview](research/external_asymptotic_2026_12_04/) explains how the finite divisor certificate supplies that step, and how to join it with the separate vanishing-density proof chain.

## Earlier research and reproducibility

- [November archive and original correction ledger](research/archive_2026_11_24/) · [recovered packages](research/recovered_2026_11_25/) · [research index at the November checkpoint](https://github.com/DenisUkranian/erdos-708-research/tree/ba57dc6cbd75a8bae687a4ba697a2a3554574a5d#what-is-included).
- [Earlier density and gluing results](research/density_and_gluing_2026_11_26/) · [progression selection](research/fiber_selection_2026_11_26/) · [twelve proof routes](research/twelve_routes_2026_11_26/) · [unrestricted shifts](research/unrestricted_shifts_2026_11_26/) · [cofactor matching](research/cofactor_flow_2026_11_26/).
- [December replay instructions](research/asymptotic_2026_12_02/VERIFY.md) · [current file hashes](MANIFEST_SHA256.txt).

## Known failed shortcuts

Local inequalities must account for the use of the same target positions by different source groups. The [two-bin archive](research/two_bin_certificate/) and [December claim ledger](research/asymptotic_2026_12_02/CLAIMS.md) record failed transfers and the hypotheses that keep the corrected arguments valid. These are counterexamples to intermediate statements.

## Editorial policy

Public research material and commit messages are in English. Publish verified project advances with their hypotheses, evidence, and remaining open questions. Earlier work is indexed separately. Some English translations retain a historical `_RU` filename so that published links continue to resolve. The [original editions](https://github.com/DenisUkranian/erdos-708-research/tree/520ee3ce44b47c2dc05aceb359ad73c8fed6eaae) preserve provenance. See the [contribution instructions](AGENTS.md) and [public-source exclusions](EXCLUDED_THIRD_PARTY.md).
