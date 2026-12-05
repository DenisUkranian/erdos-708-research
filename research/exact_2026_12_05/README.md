# Strict bounds for the Erdős–Surányi interval-product problem

For $n$ distinct integers $A\subseteq[2,M]$ and an interval $I$ of $M$ consecutive integers, write $\tau(A,I)$ for the least number of positions whose product is divisible by $\prod A$. For $g(n)$ one takes the worst case with $M=\max A$. The bounds below count distinct positions, include the endpoints of the stated finite ranges, and hold for every shift. The unrestricted inequality $g(n)<2n$ remains open.

| Hypothesis | Conclusion | Proof and verification |
|---|---|---|
| $2\le n\le100$, or $M\le2400$ at any cardinality $n\ge2$ | $\tau\le2n-2$ | Finite Hall certificates cover blocks of lengths through $1{,}999{,}999$; a written argument covers every larger length. No historical small-$n$ bound is used. [Proof and Python replay](finite-cofactor-hall.md). |
| $M\le2n$, for every $n\ge1$ | $\tau\le2n-1$ | At $M=2n$, a finite inequality for pairs of coprime moduli guarantees a position can be deleted with every prime demand still met. [Direct proof](dense-endpoint.md). |
| $M\le(2+\kappa)n$ for some absolute $\kappa>0$, $n\ge2$ and sufficiently large $M$ | $\tau\le2n-2$ | A third-moment estimate and a probabilistic deletion argument give a fixed proportional saving near the dense endpoint. [Written proof](dense-polynomial-window.md). |
| $2\le n\le43$ | $g(n)\le2n-2$ | Two-site lifting from the elementary two-row theorem. [Proof and both implementations](finite-lifting.md). |
| $9\le n\le53$ | $g(n)\le2n-5$ | The same lifting uses the earlier computer-assisted $g(9)\le13$ and its upstream finite bounds. C++ reached 53 and agrees with Python through 47. [New checks](finite-lifting.md) · [Starting certificate](../g9_12_or_13/). |
| $2\le n\le M/(\log M)^C$, all sufficiently large $M$ and an absolute $C$ | $\tau\le2n-2$ | A two-site refinement using Chen Zhisui's written capacity and projection estimates. [Proof and exact source revision](chen-sparse.md). |
| All $\omega(a)\le(\log\log M)/3$, for sufficiently large $M$ and $n\ge2$ | $\tau\le2n-2$ | Here $\omega$ counts distinct prime divisors. Two groups of full powers per row and simultaneous bounds on candidate sets give a written proof. [Proof and Lean scope](rank-bounds.md). |
| After two rows are removed the other rows average at most two distinct prime factors | $\tau\le2n-2$ | Lean theorem for signed intervals, arbitrary size and length. [Lean](TwoAnchorSigned.lean) · [Elementary proof and extensions](extending-a-core.md). |
| $\lfloor\sqrt M\rfloor\ge4n/5+3$ for sufficiently large $n$ | $\tau\le2n-1$ | Weighted and ordinary Hall matching, building on Qingzhen Hu's and Ziming Wang's work. [Written proof and limits of this method](quadratic-matching.md). |

The [core extension](extending-a-core.md) also proves strictness for arbitrarily large $n$ with $\tau\le2n-2$ whenever $n\ge2$ and at most 100 rows have more than two distinct prime factors. More generally the explicit sufficient condition $M\ge2r^3$ uses $r=\max(2,\#\{a\in A:\omega(a)>2\})$.

## Verification

The two-site lifting proof uses a fresh multiple of a divisor when one is available. If all its multiples are already selected, their product contributes a multiple of a factorial. Separate Python and C++ implementations check the finite implications. The [proof note](finite-lifting.md) exhibits a concrete family on which this induction fails even with exact prime demands. The [Hall computation](finite-cofactor-hall.md) uses a different argument, selecting distinct multiples for cofactors and completing the remaining prime powers later.

A clean Lean 4.33.1 replay rebuilt all eight new modules and five local prerequisites. The kernel checked the [integer floor and second-moment estimates](DenseVarianceArithmetic.lean), balanced products, the numerical [Hall margin](HallMargin.lean), two-row covers, the signed-interval bound, saturated factorials, and soundness of recursive repair strategies. The published finite enumerations and the analytic Hall estimates have the verification described in their respective notes. To rebuild the Lean modules, use a Lake project with the [pinned Mathlib dependency](../external_asymptotic_2026_12_04/) and cached dependency oleans.

```sh
python3 replay_lean.py /path/to/begcdn/erdos-708
```

## Contributions and the remaining case

Chen Zhisui (zsc907) supplied the sparse ticket construction, including the exact $2n$ statement in Lemma 2.1. The separate unrestricted asymptotic upper bound by begcdn uses a fractional comparison and rounding. This project's previous sparse work draws on redlydi; the long-interval arguments draw on Hu's decomposition and Wang's matching constructions. The finite computations above can be run independently of those asymptotic inputs. [Chen's manuscript](https://github.com/zsc907/Erdos_708_solution/blob/ee6aa1381f356ab527f8626c54e4698ab930e268/paper/erdos-708-paper-arxiv-en.tex) · [begcdn's formal upper bound](https://github.com/begcdn/erdos-708/blob/bb2a4ae9851a5fb7dca7388cc872395f7dbbe42f/PrizeStatement.lean) · [Earlier sparse arguments and references](../article_2026_12_04/sparse-counting.md) · [Hu and the local quadratic argument](../article_2026_12_04/quadratic-exact.md) · [Wang's results](https://github.com/science-prince/erdos-708-interval-divisor-covers/blob/fc929346e7dbe0e818070ef90e4dfbfa06169527/docs/RESULTS.md).

In Chen's general zero-density argument the allowed number of unmatched requests can grow with $n$ even though it is $o(n)$. In the positive-density approach a rounding term also remains. In particular these results do not yield a strict integral bound for every sequence with $n/M\to0$ above the ultra-sparse threshold, or for unrestricted sources throughout the positive-density range. The finite checks exclude whole sizes and lengths, while the unrestricted asymptotic $g(n)=(2+o(1))n$ is recorded separately. [Overall proof status](../../STATUS.md).
