# Proof status

Updated 4 December 2026. The asymptotic $g(n)=(2+o(1))n$ follows from the external Lean proof by @begcdn and the classical lower bound. The Lean check uses the corrected universal statement with at-most cardinality. The exact all-$n$ inequality remains open. [Asymptotic, proof dependencies and verification](research/external_asymptotic_2026_12_04/).

Earlier project results are recorded below. [December results, dependencies, and replay](research/asymptotic_2026_12_02/README.md). [Continuation and the finite certificate route](research/asymptotic_continuation_2026_12_02/).

The [alternative routes](research/alternative_routes_2026_12_04/) include a direct integral proof of exact $2n$ for sources with at most four distinct prime factors per element and a complete proof chain using Chen Zhisui's written occupancy estimate in the dense range. The quantitative argument in that directory also improves the uniform comparison error to $O(M\exp(-c\sqrt{\log\log M}))$ for an absolute $c>0$.

The [Lean formalization](research/formalization_2026_12_04/) checks the signed reduction, $g(1)=1$, $g(2)=2$, $2n$ covers for $M\le2n$ or at most two distinct prime factors per source element, and finite components of the alternative proofs.

## Established in the written arguments

| Claim | Scope and evidence |
| --- | --- |
| $g(n)\le(3+o(1))n$ | [Uniform proof](research/uniform_three_2026_11_26/README.md) for the stronger level-cover cost $H$, for all shifts and densities. |
| Eventual $\tau(A,I)\le2n$ for $n/M\ge3/8$ | [Density theorem and exact-arithmetic replay](research/density_2026_12_04/). Earlier certificates reached $0.3960$ and $0.3920$. |
| $\tau(A,I)\le2n+O(n^{1-c})$ for $M\ge n^{10000/8201}$, sufficiently large $n$ | [Written level-cover proof](research/sparse_threshold_2026_11_26/TRIPLE_TRANSFER.md), with absolute $c>0$. |
| Strict savings near and beyond the quadratic scale | [Written proof](research/asymptotic_2026_12_02/foundations/quadratic/proof.md). For $M\ge(n-0.0001n^{1/4})^2$ it gives $\tau\le2n-0.001n^{1/4}$, and for $M\ge4n^2$ it gives $\tau\le2n-0.010n^{1/3}$, for sufficiently large $n$. |
| $\tau(A,I)\le(3-\rho^2/400)n+o_\rho(n)$ at fixed $n/M\ge\rho>0$ | [Written proof with finite arithmetic checks](research/asymptotic_2026_12_02/dual/BelowThree_RU.md). Combined with the [audited vanishing-density chain](research/asymptotic_continuation_2026_12_02/VanishingDensityAudit.md), it gives an absolute improvement below three. |
| Exact $\tau(A,I)\le2n$ at $M^{0.33}<p<M^{0.34}\le q$ | [Direct sieve and Hall proof](research/asymptotic_continuation_2026_12_02/FullVerticalBand_RU.md). Here $p,q$ are the second-largest and largest prime factors of each source. Cofactors and density are arbitrary. The largest prime has no further upper cutoff. |
| Arbitrary cofactors in several exact-$2n$ families | [Large top factors](research/asymptotic_2026_12_02/dual/ColoredProfiles_RU.md), [near-cubic top pair](research/asymptotic_2026_12_02/dual/NearCubicPairs_RU.md), and [compatible mixtures of source families](research/asymptotic_2026_12_02/dual/SeparatedCore_RU.md). Each theorem applies to the whole source under the stated hypotheses. |

[The December ledger](research/asymptotic_2026_12_02/CLAIMS.md) lists the other support, shift, and price regimes and their verification scope.

<a id="what-remains-to-the-asymptotic"></a>

## How the asymptotic is completed

### Positive density

For $J=\{1,\ldots,M\}$ and $0\le w_p\le1$, write
$$
X_w(v)=\sum_{p\le M}w_p v_p(v),\qquad
\Phi_A(w)=\sum_{a\in A}X_w(a)-\sum_{b\in I}(X_w(b)-1)_+ .
$$
The maximum of $\Phi_A$ is the fractional product-cover cost by LP duality, using one covering constraint for the sum of valuations at each prime. Prices above one can be clipped to one. On every target multiple of that prime the hinge is linear as its price decreases to one, and the total target valuation is at least the source demand. At a vertex of the primal LP at most $\pi(M)$ positions are fractional, since each such position has neither of its box constraints active and there are $\pi(M)$ covering constraints. Rounding those positions up costs at most $\pi(M)=o(n)$ at $n/M\ge\rho>0$. Thus it suffices, for every fixed $\rho>0$, to prove
$$
\sup_{0\le w_p\le1}\Phi_A(w)\le 2n+o(M)
\quad(n\ge\rho M)
$$
uniformly in $A$ and the shift of $I$. Under the earlier results alone, a fixed-gap obstruction would have limiting density strictly below $3/8$. For a sequence approaching $3/8$ from below, enlarge each source to at least $3M/8$ by adding $o(M)$ elements and apply the density theorem. The [certificate margin](research/density_2026_12_04/strict-margin.md) also gives a small explicit extension by padding. A sufficient route is the uniform two-threshold comparison
$$
\sum_{v\in J}(X_w(v)-2)_+
\le\sum_{v\in I}(X_w(v)-1)_+ +o(M).
$$
Indeed, $\sum_{a\in A}X_w(a)\le 2n+\sum_{v\in J}(X_w(v)-2)_+$. The left and right terms have different thresholds. A pointwise or averaged estimate for the canonical interval alone does not supply this shift-uniform comparison.

The [4 December mixed-price estimates](research/mixed_incidences_2026_12_04/) require a positive source contribution from specific mixed triples or quadruples and an overlap on the same light primes at any optimum. The [three-price sharpening](research/mixed_incidences_2026_12_04/rank-three-cap.md) adds a joint pair/triple test and restricts the positive mixed excess to source rows with small-prime load below one half. The [price-level theorem](research/mixed_incidences_2026_12_04/price-levels.md) gives coefficient two throughout $\mu\le4\rho$ for $0<\rho\le11/100$ using the [two arithmetic savings](research/mixed_incidences_2026_12_04/eleven-percent.md). A [positive-density example](research/mixed_incidences_2026_12_04/optimal-overlap-example.md) has two positive overlap terms at an exact optimum of value $n$. The external Lean comparison now gives the universal fixed-positive-density estimate.

The earlier necessary conditions for a putative fixed-gap sequence with $n/M\ge\rho$ and $\tau(A,I)\ge(2+\delta)n$ were as follows.

- At large $M$, its optimal price vectors have weighted reciprocal mass $\sum_p w_p/p<1.263$, by the [large-mass theorem](research/asymptotic_2026_12_02/dual/MassThreshold_RU.md).
- For every sequence of optimal vectors the [one-third theorem](research/asymptotic_2026_12_02/dual/OptimalThird_RU.md) imposes
  $$
  \liminf_{M\to\infty}\sum_{0<w_p\le1/3}\frac{w_p^2}{p}
       \ \ge\ \frac{(\delta\rho)^4}{46656}.
  $$
  Its exact rounding charge is supported on target rows with one or two occurrences priced above $1/3$ and light load less than $2/3$, with occurrences counted with multiplicity. Concentrated background load admits a corresponding effective one-third threshold.
- The comparisons in the [December ledger](research/asymptotic_2026_12_02/CLAIMS.md) also exclude particular price mixtures, geometrically separated supports, and reciprocal-sparse supports, including several cases with arbitrary small-prime prices. They do not bound the rounding charge for all remaining price vectors.

The [rank-six certificate](research/asymptotic_continuation_2026_12_02/MixedRankSix.md) handles arbitrary prices on all feasible configurations of up to six external labels with one polynomial. Its arithmetic transfer treats primes above $M^{1/7}$ with a subpower core and zero intermediate prices. At density at least $\rho$, a fixed gap $\delta$ therefore requires weighted reciprocal mass at least $\delta\rho-o(1)$ between that core and $M^{1/7}$. The [higher-rank price results](research/asymptotic_continuation_2026_12_02/HalfFloorSeven.md) and the [penultimate-band switch](research/asymptotic_continuation_2026_12_02/PrefixSwitch.md) impose additional price or geometry hypotheses.

The [half-capped rank-seven theorem](research/asymptotic_continuation_2026_12_02/LowRankSeven.md) gives a shift-uniform dual error $O(M/\log M)$ when prices vanish at $p\le M^{1/8}$ and are at most one half on the remaining primes. The [one-third-floor rank-seven theorem](research/asymptotic_continuation_2026_12_02/ThirdFloorSeventh.md) treats arbitrary subpower core prices and external nonzero prices at least one third on primes above $M^{1/8}$. The [mixed sixth-grid theorem](research/asymptotic_continuation_2026_12_02/MixedGridSeven.md) also permits arbitrary mixtures of prices in $\{0,1/6,\ldots,1\}$ at the same prime cutoff with a subpower core. Its low-threshold corollary allows arbitrary real prices for $d\le1/2$. The [continuous mixed-band theorem](research/asymptotic_continuation_2026_12_02/MixedBandsSeven.md) covers two small neighborhoods of $1/6$ and $5/6$ for all thresholds.

The [mixed rank-eight theorem](research/asymptotic_continuation_2026_12_02/CubicHeavyThirdLight.md) separately gives a shift-uniform $2n+O(M/\log M)$ dual bound when prices vanish at $p\le M^{1/9}$, are at most one third on $M^{1/9}<p\le M^{1/3}$, and are arbitrary above $M^{1/3}$.

The [partially feasible ranks theorem](research/asymptotic_continuation_2026_12_02/PartialRankStrips.md) handles arbitrary prices when all ranks through $r$ are feasible and no feasible rank exceeds $R$. It allows arbitrary holes in the remaining ranks at the exact uniform degree threshold $r\ge\lceil R/2\rceil+1$. The corresponding prime strips allow a subpower core.

The [two-attachment theorem](research/asymptotic_continuation_2026_12_02/HalfStripAttachments.md) combines a partially feasible rank strip with a separate high-cost band. It jointly pays up to two large labels, with arbitrary prices and a subpower core. The conditions allow the ratio of upper to lower exponents in the smaller strip to approach two.

A [factorized moment obstruction](research/asymptotic_continuation_2026_12_02/OneDeletionMomentObstruction.md) excludes deriving a rowwise one-deletion matching from compatible moments alone. It has vanishing individual marginals and a deficit tending to $1/24$.

The new completion uses a polynomial supported on feasible divisibility products. It simultaneously majorizes the source hinge at two and minorizes the target hinge at one. The proof retains one budget for all target positions, overcoming the obstruction to combining independently constructed single-family covers. [Finite certificate and transfer](research/external_asymptotic_2026_12_04/dense-certificate.md) · [Earlier marginal-cost construction](research/sparse_threshold_2026_11_26/MARGINAL_COST.md).

### Vanishing density

The [vanishing-density audit](research/asymptotic_continuation_2026_12_02/VanishingDensityAudit.md) checks the slow-deficit and capped-atom inputs and uses FIVE_QUARTERS for the remaining polynomially sparse range. Together these written proofs give $\tau(A,I)\le(2+o(1))n$ on every sequence with $n/M\to0$. The audit links both companion inputs at a fixed revision. Lean checks the finite cap and assembly steps. The analytic inputs retain their written proofs.

Together with the external positive-density comparison, the vanishing-density theorem rules out a fixed-gap sequence at every possible limiting density. The external [final theorem](https://github.com/begcdn/erdos-708/blob/bb2a4ae9851a5fb7dca7388cc872395f7dbbe42f/PrizeStatement.lean) also uses its own Lean-verified sparse argument. The universal exact $2n$ bound remains open.

## Finite claims

- **$g(6)=8$, $g(7)=9$.** The archived results retain their cited lower-$n$ dependencies. The December release does not rerun the complete [$g(7)$ computation](research/g7_exact/).
- **$g(8)=11$.** The lower witness is unconditional. The [upper certificate](research/g8_exact/) was replayed on 24 November with 57,487 universal certificates and 28 exact CRT residual checks. It uses $g(5)\le6,\ g(6)\le8,\ g(7)\le9$.
- **$12\le g(9)\le13$.** The lower witness is unconditional. The [upper-13 certificate](research/g9_12_or_13/) depends on $g(8)\le11$ and its upstream bounds. Its original replay checked 658,192 demands, 89,666 maximal vectors, and 5,170 residual cases. The [December branch exclusion](research/asymptotic_2026_12_02/foundations/g9/README.md) checks 26,044,729 pairs of groups in the specified two-large-prime branch. Other branches remain. No exact value of $g(9)$ or $g(10)$ is established by this release.
- **Sizes ten through fourteen.** The [finite argument](research/formalization_2026_12_04/exact-finite-screen.md) gives upper bounds $16,19,22,25,28$ in order from $g(9)\le13$. Lean verifies the five finite screens and prime augmentation rules. The written lifting argument joins them.

## Verification scope

The external Lean proof is described in the [verification record](research/external_asymptotic_2026_12_04/#verification-and-attribution). The earlier [Lean model](research/asymptotic_2026_12_02/dual/Erdos708.lean) includes conditional reductions with explicit sparse, dense, and rounding hypotheses. Separate files check local algebra, rational constants, and exact finite grids. The analytic sieve, prime estimates, and asymptotic passages are supplied in written proofs. [Replay instructions](research/asymptotic_2026_12_02/VERIFY.md) list what this release checks.
