# Proof status

Updated 12 December 2026. The [strict upper bound](research/integral_bound_2026_12_12/StrictResult.lean) has passed a clean local Lean 4.30.0 build. [Problem and notation](README.md#problem).

## Strict bound in the at-most formulation

**Unconditional Lean theorem.** The [final module](research/integral_bound_2026_12_12/StrictResult.lean) supplies all three inputs of the original reduction and proves $g(n)\le 2n-1$ for every $n\ge 1$. The [proof guide](research/integral_bound_2026_12_12/LEAN.md) covers the Hall certificates, the rational vertex and the shift inequality. The [audit](research/integral_bound_2026_12_12/strict-replay.txt) gives exact types and axiom dependencies, including a separate result for signed intervals. The theorem establishes an upper bound and leaves the exact values of $g(n)$ as a separate question.

The [12 December manuscript](research/integral_bound_2026_12_12/EP708_Integral_Bound.pdf) claims that for $n\ge1$ distinct integers $A\subseteq\{2,\ldots,M\}$ and every interval $I$ of $M$ consecutive integers, some $B\subseteq I$ satisfies $|B|\le 2n-1$ and $\prod_{a\in A} a\mid\prod_{b\in B}b$. This would imply $g(n)\le2n-1$.

- **Written argument.** A minimal failing divisor forces lower bounds on prime multiplicities. Lemmas 5 and 7–9 compare the cost of rounding with the slack in the valuation program, accounting for overlapping sets of multiples. The sampling argument builds on @begcdn's work. Appendix A uses explicit estimates of Rosser and Schoenfeld.
- **Replayed computations.** Two implementations checked the scalar inequality for every $9\le N\le2{,}000{,}000$. The smallest margin was $1/4$, first attained at $N=13$. The [bounded-length Hall calculation](research/exact_2026_12_05/finite-cofactor-hall.md) passed for $2\le M\le2400$. A separate script checks the numerical constants by rational arithmetic.
- **Verification scope.** This AI-assisted research draft awaits independent mathematical review. The Lean proof uses a weighted Chebyshev argument for large lengths. It does not rely on the explicit prime-counting estimates cited by the manuscript. Independent review of statement fidelity is welcome. See the [source, programs and reproduction instructions](research/integral_bound_2026_12_12/) and [replay logs](research/integral_bound_2026_12_12/logs/).

## Square-root deficit

* **All sources.** For every $n\ge1$ the [two-band construction](research/integral_bound_2026_12_12/BandCount.lean) proves $D(D+1)<6n$ for $D=2n-g(n)$. Combined with the strict bound this gives $2n-\sqrt{6n}+1/2<g(n)\le2n-1$ and a [second Lean proof](research/integral_bound_2026_12_12/SquareRootLimit.lean) of $g(n)/n\to2$.
* **Restricted extrema.** [Semiprimes including squares](research/integral_bound_2026_12_12/SPResult.lean) satisfy $g_{\rm sp}(n)=2n-\sqrt{6n}+O(1)$. [Two-sided bounds](research/integral_bound_2026_12_12/ScopedLaw.lean) give a deficit of order $\sqrt n$ for $M\ge(2n)^5$ and several other classes. [The transfer theorem](research/integral_bound_2026_12_12/SPTransfer.lean) saves at least $\lceil\sqrt n/8\rceil$ when $n\ge4096$ and $\sum_{a\in A}\Omega(a)\le2n+2\lfloor\sqrt n\rfloor$.
* **Distinct prime factors.** Write $\omega(a)$ for the number of different primes dividing $a$. For $n\ge 2^{128}$ a [second estimate](research/integral_bound_2026_12_12/SupportSaving.lean) saves $t=\lfloor\sqrt n/256\rfloor$ if $\sum_{a\in A}\omega(a)\le2n+t$. The [enlarged class](research/integral_bound_2026_12_12/SupportLaw.lean) satisfies a two-sided square-root law.
* **Open upper estimate.** The eventual saving $\max(2,\lfloor\sqrt n/20\,000\,000\rfloor)$ is equivalent to the corresponding estimate on [a reduced family](research/integral_bound_2026_12_12/SupportCore.lean). The unrestricted $\Theta(\sqrt n)$ deficit requires such an estimate with some fixed denominator. See the [proof guide](research/integral_bound_2026_12_12/SQUARE_ROOT.md) and [Lean transcript](research/integral_bound_2026_12_12/square-root-replay.txt).

<a id="what-remains-to-the-asymptotic"></a>
<a id="how-the-asymptotic-is-completed"></a>

## Unrestricted asymptotic

1. **Upper bound.** The corrected theorem `Erdos708.PrizeStatement.main` by @begcdn gives an eventual uniform cover of size at most $(2+\varepsilon)n$ for every $\varepsilon>0$. The independent build at `bb2a4ae` and the corrected catalogue type both passed Lean. [Theorem and verification](research/external_asymptotic_2026_12_04/#verification-and-attribution).
2. **Lower bound and limit.** An independent Lean proof of the classical construction gives $g(n)\ge(2-o(1))n$ using only Mathlib. The assembled theorem joins it with the attributed upper proof and states $g(n)/n\to2$. [Short paper and Lean](research/article_2026_12_04/).
3. **Alternative route.** Chen Zhisui's occupancy comparison handles positive density. The audited sparse chain handles $n/M\to0$. The occupancy and sparse estimates in this route use written proofs, with separately identified exact-arithmetic and Lean checks. [Occupancy comparison](research/alternative_routes_2026_12_04/occupancy-route.md) · [Sparse proof](research/asymptotic_continuation_2026_12_02/VanishingDensityAudit.md).

<a id="positive-density"></a>
<a id="vanishing-density"></a>

The external proof compares weighted prime-valuation excess across intervals and rounds a fractional cover. The [proof outline](research/external_asymptotic_2026_12_04/) explains the positive- and vanishing-density cases. The separate integral argument above proves the strict bound.

The [local sparse integral bridge](research/article_2026_12_04/independent-sparse-bridge.md) checks rounding and restoration under a fractional hypothesis on the small-prime core. The [local upper reduction](research/article_2026_12_04/UpperReduction.lean) requires both analytic comparisons only for $2n<M<2n^3$. The [alternative upper-route audit](research/article_2026_12_04/upper-route-audit.md) records the remaining Lean inputs for an unrestricted proof along the written occupancy route.

<a id="established-in-the-written-arguments"></a>

## Exact covering results

| When $\tau(A,I)\le 2n$ | Evidence |
| --- | --- |
| $n/M\ge0.1473$ and sufficiently large $M$ | $2n-2$ with a fixed positive proportional saving below $2n$. The written proof refines begcdn's half-sampling comparison. [Density theorem](research/strict_support_2026_12_05/density-threshold.md). |
| Sources with very large prime factors, or with separated ranges of full prime powers | $2n-2$ for $n\ge2$ and sufficiently large $M$ under the stated source hypotheses. The written Hall proofs build on Chen Zhisui's primary and backup placement. [Precise hypotheses](research/strict_support_2026_12_05/). |
| $M\le2400$ or $n\le100$, for $n\ge2$ and all shifts | $2n-2$ by finite Hall certificates and an elementary large-length proof. The same bound holds for arbitrary $n$ if at most 100 rows have more than two distinct prime factors. [Proof and replay](research/exact_2026_12_05/finite-cofactor-hall.md) · [Extension to a larger source](research/exact_2026_12_05/extending-a-core.md). |
| $2\le n\le M/(\log M)^C$, for a sufficiently large absolute $C$ and sufficiently large $M$ | $2n-2$ by reserving two positions in Chen Zhisui's construction. This uses the written ticket estimates in his Section 2. [Proof and upstream sources](research/exact_2026_12_05/chen-sparse.md). |
| Every row has at most $(\log\log M)/3$ distinct prime divisors, for sufficiently large $M$ | $2n-2$ for $n\ge2$ by a written Hall argument. The balanced partition and two reserved rows have Lean proofs. [Proof](research/exact_2026_12_05/rank-bounds.md). |
| Two rows can be removed leaving average distinct-prime count at most two | $2n-2$, for $n\ge2$ and every $M$, by a two-row layerwise cover and prime-wise completion. [Signed-interval Lean theorem](research/exact_2026_12_05/TwoAnchorSigned.lean). |
| $\lfloor\sqrt M\rfloor\ge4n/5+3$, for sufficiently large $n$ | $2n-1$ for arbitrary numbers of composite first factors, by a written simultaneous matching argument. [Proof](research/exact_2026_12_05/quadratic-matching.md). |
| $M\le(2+\kappa)n$, for an absolute $\kappa>0$, $n\ge2$ and sufficiently large $M$ | $2n-2$ via written moment estimates and simultaneous deletion. The proof gives no numerical starting threshold. [Proof](research/exact_2026_12_05/dense-polynomial-window.md). |
| $M\le2n$ | $2n-1$ for all $n\ge1$. At equality a direct finite variance inequality gives a removable site. [Written proof](research/exact_2026_12_05/dense-endpoint.md). The earlier non-strict bound is the Lean theorem `dense_exact`. [Source](research/formalization_2026_12_04/SignedAndFinite.lean). |
| $M\ge(199/200)n^2$, for sufficiently large $n$ | Written proof of $2n-1$ with Lean checks of weighted matching and the quantitative lemmas. [Proof](research/article_2026_12_04/subquadratic-exact.md) · [Lean](research/article_2026_12_04/SubquadraticExact.lean). |
| $\lfloor\sqrt M\rfloor\ge4n/5+3$ and fewer than $n/20$ composite first-factor rows, for sufficiently large $n$ | The same $2n-1$ bound. [Decomposition and proof](research/article_2026_12_04/subquadratic-exact.md#5-a-farther-range-with-few-composite-first-factors). |
| $M\ge n(n-1)$, for sufficiently large $n$ | Written proof of $2n-1$ with Lean-verified multiple-union estimates, row reservations and tight-factor calculations. [Proof](research/article_2026_12_04/quadratic-exact.md) · [Lean](research/article_2026_12_04/QuadraticExact.lean). |
| $M\ge 2n^3$ | Lean theorem `cover_wide_interval`. [Proof](research/article_2026_12_04/wide-interval-upper.md) · [Lean](research/article_2026_12_04/WideIntervalUpper.lean). |
| $\sum_{a\in A}\omega(a)\le 2n$, where $\omega(a)$ counts distinct prime factors | Lean theorem `average_rank_two_signed`. This includes every source with at most two prime factors per row, with arbitrary exponents. [Source](research/formalization_2026_12_04/SignedAndFinite.lean). |
| $\omega(a)\le4$ for every $a\in A$, for sufficiently large $M$ | Written proof, uniform in the shift. Lean checks the conditional Hall-to-cover step. [Proof](research/alternative_routes_2026_12_04/three-prime-factors.md). |
| $n/M\ge3/8$, for sufficiently large $M$ | Written proof and exact-arithmetic density certificate. [Certificate](research/density_2026_12_04/). |
| Cofactors satisfying the cycle-capacity test | A written argument bounds the size by $2n-1$, including arbitrary-rank sources whose cofactor graph is a forest. [Proof](research/article_2026_12_04/cofactor-cycles.md). |
| A core of average distinct-prime count at most two, with sufficiently large prime factors in the remaining rows | Lean checks the exact $2n$ bound by covering the core and then restoring the remaining rows. [Proof](research/formalization_2026_12_04/IndependentRestoration.lean). |

The support-budget proof is short. For each prime $p$, let $s_p$ count the members of $A$ divisible by $p$. Choose the $s_p$ positions of greatest $p$-valuation in $I$ and take their union over primes. For every $j\ge1$, the chosen positions for $p$ contain $\min(s_p,\#\{b\in I:p^j\mid b\})$ multiples of $p^j$. This is at least the number of source multiples of $p^j$, because every interval of length $M$ contains at least $\lfloor M/p^j\rfloor$ of them. Summing in $j$ proves product divisibility, and the union costs at most $\sum_p s_p=\sum_{a\in A}\omega(a)$. Reflection handles a negative interval. If zero is available, the singleton $\{0\}$ suffices for every nonempty source. [Lean layer budget](research/formalization_2026_12_04/IntervalLevelCover.lean).

For an unrestricted instance, the [maximum-deficiency cut bound](research/audit_2026_11_26/MATCHING.md#a-strict-budget-from-a-maximum-deficiency-cut) isolates an exact sufficient inequality even when cofactor matching fails. The largest maximum-deficiency set is optimal for the budget and can be found from any maximum matching. The reduction is proved in writing. The required estimate on the sum of prime-power deficits remains open.

## Finite claims

| Size | Result and dependency |
| --- | --- |
| $1,2$ | $g(1)=1$ and $g(2)=2$ in [Lean](research/formalization_2026_12_04/SignedAndFinite.lean). |
| $3$ | $g(3)=4$, due to Erdős and Surányi. [Problem record](https://www.erdosproblems.com/708). |
| $6,7$ | $g(6)=8$ and $g(7)=9$ in the computer-assisted packages, with their stated upstream finite bounds. The formalization release did not rerun the complete seven-row verifier. [Six-row package](research/finite_bounds_g6_g9/) · [Seven-row package](research/g7_exact/). |
| $8$ | $g(8)=11$. The lower witness is unconditional and the replayed upper bound uses $g(5)\le6$, $g(6)\le8$, and $g(7)\le9$. [Eight-row package](research/g8_exact/). |
| $9$ | $12\le g(9)\le13$. The lower witness is unconditional. The upper certificate uses $g(8)\le11$ and its dependencies. [Nine-row package](research/g9_12_or_13/). |
| $2\le n\le43$ | $g(n)\le2n-2$ by finite two-site lifting starting with the elementary $g(2)=2$. [Proof, independent implementations and records](research/exact_2026_12_05/finite-lifting.md). |
| $9\le n\le53$ | $g(n)\le2n-5$ by the same test starting from the earlier computer-assisted $g(9)\le13$ and its dependencies. C++ reached 53; Python and C++ records agree through 47. [Finite lifting](research/exact_2026_12_05/finite-lifting.md). |
| $10,11,12,13,14$ (earlier certificate) | Upper bounds $16,19,22,25,28$, respectively, from $g(9)\le13$. Lean checks the finite screens and component lemmas. The full lifting argument is written. [Proof and replay scope](research/formalization_2026_12_04/exact-finite-screen.md). |

## Verification scope

The [short article](research/article_2026_12_04/) gives the analytic asymptotic and the precise raw-moment comparison. The [proof in plain language](research/plain_language_2026_12_04/) indexes the original local formalization and the two external developments. The companion note gives the [large-mean bounds and exact covering reductions](research/plain_language_2026_12_04/exact-outlook.md).

The [Lean module table](research/formalization_2026_12_04/#checked-statements) and the [remaining formal proof dependencies](research/formalization_2026_12_04/#remaining-formal-proof-dependencies) distinguish the checked statements from the written interval estimates and certificate assembly. The [research index](research/) records earlier arguments and the [previous proof-status page](https://github.com/DenisUkranian/erdos-708-research/blob/97b2ca8c1d9f16465b5558f434ad27e50d1a0b59/STATUS.md) preserves the detailed release record.
