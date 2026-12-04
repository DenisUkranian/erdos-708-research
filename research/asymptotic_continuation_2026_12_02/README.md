# Continuing the coefficient-two proof

**Status update.** This directory records the earlier partial results. The [external Lean proof and its analysis](../external_asymptotic_2026_12_04/) now give the unrestricted asymptotic.

The [vanishing-density audit](VanishingDensityAudit.md) gives a shorter, independently checked assembly of the available written estimates for all sequences with $n/M\to0$. The general positive-density comparison and the asymptotic $g(n)=(2+o(1))n$ remain open. The new work concentrates on one sufficient problem whose solution would complete the comparison at every fixed positive density.

## The remaining one-budget certificate

Given costs $x_p\in(0,1]$, prices $w_p\in[0,1]$ and $0\le d\le1$, a mask $B$ is feasible if $x(B)=\sum_{p\in B}x_p\le1$. Write $W(B)=\sum_{p\in B}w_p$. Seek one polynomial $G$ supported on feasible inclusion indicators, with

$$
(W(B)-d-1)_+\le G(B)\quad\text{for feasible }B,
\qquad
G(B)\le(W(B)-d)_+\quad\text{for all }B.
$$

[Complete reduction from this certificate to the asymptotic](MomentRoute.md). The reduction bounds the analytic errors by first concentrating very cheap prices, then cutting polynomial degree, then discarding moduli close to $M$, and only then choosing the arithmetic small-prime profile. On the remaining configurations a feasible subset is governed by its total cost. Sets of the same cardinality can be on opposite sides of the budget.

## What the new arguments cover

| Result | Coverage |
| --- | --- |
| [Three-range audit](VanishingDensityAudit.md) | The slow-deficit and capped-atom results connect to the simpler FIVE_QUARTERS theorem. The integer rounding with unit-cost slacks and restoration are included. Together with the earlier fixed-density estimate this gives some absolute $c>0$ with $\limsup g(n)/n\le3-c$. |
| [Single-parity certificate](ParityHinge.md) | Arbitrary weights and unbounded ranks when all boundary masks sharing their last label have one parity. An exact example excludes a fixed mixture of the two global schedules. |
| [Arbitrary rank-six geometry](MixedRankSix.md) | One polynomial for all feasible masks of rank at most six and all prices. With an arbitrary subpower core and zero intermediate prices, the arithmetic cutoff drops to $M^{1/7}$. |
| [Arbitrary rank-five geometry](FiveRank.md) | One polynomial for all feasible masks of rank at most five, with arbitrary prices and both parities. After transfer this treats arbitrary prices on primes above $M^{1/6}$ together with an arbitrary subpower core, with intermediate prices zero. |
| [Mixed rank-eight geometry](CubicHeavyThirdLight.md) | Costs above $1/9$, with all prices above one third on labels costing more than one third, at threshold one. The zero-core dual estimate reaches $M^{1/9}$ under this price split. |
| [Continuous mixed bands at rank seven](MixedBandsSeven.md) | Arbitrary mixtures of prices in two neighborhoods of $1/6$ and $5/6$ at costs above $1/8$, for all thresholds. |
| [Mixed rank seven on the sixth grid](MixedGridSeven.md) | Arbitrary mixtures of prices in $\{0,1/6,\ldots,1\}$ at costs above $1/8$ and all thresholds. The arithmetic comparison admits a subpower core. All real prices are covered for residual thresholds at most one half. |
| [One-third floor at rank seven](ThirdFloorSeventh.md) | Costs above $1/8$ and all nonzero prices at least one third, for every threshold. The corresponding prime cutoff is $M^{1/8}$ with a subpower core. |
| [Half-capped rank seven](LowRankSeven.md) | Arbitrary additive costs through rank seven with prices at most one half at threshold one. With zero core, the corresponding prime cutoff is $M^{1/8}$. |
| [Higher-rank price regimes](HalfFloorSeven.md) | Arbitrary costs through rank seven with every nonzero price at least one half. Separate pure certificates handle [rank six for prices up to one half](BelowHalfSix.md) and [rank eight for prices up to one third](ThirdCapEight.md) at threshold one. |
| [Penultimate-band parity switch](PrefixSwitch.md) | One certificate for a mixed-parity two-band geometry, including all feasible masks in the earlier .09/.10 example. |
| [One-spare singleton comparison](OneSpareUnion.md) | Uniform arithmetic comparison for an unconditioned crossing by one qualifying light prime. |
| [Arbitrary rank-four geometry](FourRank.md) | One exact polynomial for all prices and all additive-cost budget geometries of feasible rank at most four. The [weighted graph proof](RANK_THREE_KNAPSACK_RU.md) independently handles rank three. |
| [Rank interpolation](RankPermutationHinge.md) | Exact finite certificate for arbitrary unequal prices when feasibility is precisely a cardinality bound. It also treats one or two exceptional labels under the written compatibility conditions. The [multiple partially feasible ranks theorem](PartialRankStrips.md) allows arbitrary feasibility above a fully feasible lower range, including the upper ranks down to the exact uniform degree bound $r=\lceil R/2\rceil+1$. A [separate extension](SplitRankAddendum.md) permits a partially admissible residual rank for one narrow lower band and primes above $M^{1/3}$. |
| [Earlier weighted one-spare result](TwentyThreeTail.md) | Arbitrary prices on primes above $M^{23/123}$, together with arbitrary prices on a subpower core. All intermediate prices are zero. The [6/31 proof](SixThirtyOneTail.md) and [quarter-cost proof](QuarterTail.md) give the earlier bounds and dependencies. |
| [Exact cover with a prescribed second-largest prime](FullVerticalBand_RU.md) | Exact $2n$ for arbitrary cofactors and shifts when the second-largest and largest factors satisfy $M^{0.33}<p<M^{0.34}\le q$. |
| [Two attachments to a rank strip](HalfStripAttachments.md) | Arbitrary prices on an almost factor-two exponent strip together with an arbitrary separated band above $1/3$, under the written conditions. One certificate covers up to two large labels in each source. |
| [Two-spare attachment](TwoSpareAttachment.md) | Adds arbitrary prices at pairwise incompatible heavy primes to a light base. For cubic-scale heavy primes the remaining contribution is an explicit compatible-triple sum. The note also gives exact perturbation losses at optimal LP prices. |
| [Closed one-third price floor](ClosedThird.md) | Optimal prices at or above one third reduce exactly to five possible prices. The further reduction has a quantified loss supported on target ties of the form $1/3+2/3=1$. |
| [Mixed ordered sieve](MixedBudgetSieve.md) | Exact finite certificate when feasible stopping sets contain at most three light labels and obey the stated additional three-light condition. |
| [Joint clique-bank cover](CLIQUE_BANKS_RU.md) | Positive-density level covers for unions of pair cells from edge-disjoint clique groups, under the stated reciprocal overlap condition. The construction pays cofactor demands jointly with the marked primes. |

## Obstructions and verification

- [Obstruction to one-deletion matching](OneDeletionMomentObstruction.md). The deficit can tend to $1/24$ even with factorized compatible moments and singleton marginals tending to zero.

- [Degree barrier](RankDegree.md). On nine equal-cost and equal-price labels with feasible rank five, every common certificate has degree at least four.

- [Guarded-prefix span obstruction](GuardedSpan.md). The 83 guarded atoms have equal means under two probability laws with balanced singleton moments. Their hinge sums are incompatible with the desired certificate. On the same geometry a three-pair polynomial of admissible support verifies both inequalities.
- [Independent root obstruction](RootInterpolationObstruction.md) and [remaining pair-slack obstruction](PairSlackObstruction.md). The first isolates a finite interpolation limit and the second concerns a particular two-heavy payment using only feasible moments.

- [Tail counterexample](TailObstruction.md). With positive source and target measures and all feasible inclusion moments matched, comparison at a single threshold can fail. The two integrated hinges satisfy the desired inequality on that example.
- [Separate marked-prime cover obstruction](PAIR_ONLY_OBSTRUCTION_RU.md). An explicit source and shift force more than $n$ sites to meet the marked-prime valuation demands alone. This limits a decomposition into two separately paid stages.
- [Scope of the preceding release](../../STATUS.md). The exact bound $2n$ and the unresolved finite cases retain their previous status.

For the local Lean checks, use Lean 4.30.0 from this directory:

    for source in *.lean; do lean "$source" || exit; done

The exact Python replays use the standard library:

    python3 rank_permutation_hinge.py
    python3 second_rank_replay.py
    python3 tail_exact.py
    python3 check_twenty_three_tail.py
    python3 check_parity_hinge.py
    python3 check_five_rank.py
    python3 check_mixed_rank_six.py
    python3 check_low_rank_seven.py
    python3 check_mixed_grid_seven.py
    python3 check_partial_rank_strips.py
    python3 check_half_strip_attachments.py
    python3 check_prefix_switch.py
    python3 guarded_span_replay.py
    python3 one_spare_replay.py
    python3 replay_pair_only.py
    sha256sum -c SHA256SUMS

The Lean files verify the indicated finite constants, examples, and local inequalities. The $23/123$, arbitrary rank-six, and the one-third-floor and mixed sixth-grid rank-seven checks use Lean’s `native_decide`. The analytic sieve estimates are proved in the written notes. The external signed divisor construction now supplies the unrestricted additive-cost certificate.
