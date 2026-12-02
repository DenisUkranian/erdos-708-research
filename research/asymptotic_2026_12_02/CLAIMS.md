# December claim ledger

[Release index](README.md) · [Current proof status](../../STATUS.md) · [Replay instructions](VERIFY.md)

**Written proof** refers to the argument under its stated hypotheses. **Exact replay** refers to the indicated finite checks. **Lean component** refers to the declarations in the linked Lean source. **Conditional** identifies an implication that takes additional results as input. Each report gives its hypotheses and the order of any limits.

## Uniform, dense, and sparse ranges

| Statement | Scope and evidence |
| --- | --- |
| $H\le(3+o(1))n$, uniformly in $A,I$ | [November written proof](../uniform_three_2026_11_26/README.md), with finite repair accounting checks. |
| Exact $\tau\le2n$ for $n/M\ge0.3920$ and sufficiently large $M$ | [Written proof and numerical certificate](../density_and_gluing_2026_11_26/DENSITY_THRESHOLD.md). |
| $H\le2n+O(n^{1-c})$ for $M\ge n^{10000/8201}$ | [November written proof](../sparse_threshold_2026_11_26/TRIPLE_TRANSFER.md). It applies at all shifts. |
| Strict savings near $M=n^2$ and for larger $M$ | [December near-quadratic proof](foundations/quadratic/proof.md). The thresholds and sufficient-$n$ qualifications are stated there. |
| $\tau\le(3-\rho^2/400)n+o_\rho(n)$ for each fixed positive lower density $\rho$ | [Written proof](dual/BelowThree_RU.md) · [Lean numerical component](dual/DensityBudget.lean). |
| $2+o(1)$ at all vanishing densities | **Conditional synthesis here.** [Companion report, Section 11](https://github.com/redlydi/Erdos708-Research/blob/4b319c69ebd69ca2d947dbf3b53961bcb9877975/reports/erdos708-slow-density-and-fixed-gap.md#11-integer-covering-and-complete-density-bookkeeping) combines slow-deficit, capped-atom, and sparse results. |
| An absolute improvement below the asymptotic coefficient three | **Conditional** on the preceding vanishing-density chain, combined with the fixed positive-density improvement. |

## Dual comparisons

Let $y=M^{o(1)}$, $J=[1,M]\cap\mathbb Z$, $m=\sum_{p\le M}w_p/p$, and $X(v)=\sum_{p\le M}w_p v_p(v)$. For the unshifted offset in price space, the comparison is
$$
\sum_{v\in J}(X(v)-2)_+
    \ \le\ \sum_{b\in I}(X(b)-1)_+ +o(M).
$$
Read each proof for any extra offset, small-prime, or support condition.

| Proven comparison or necessary condition | Proof and scope |
| --- | --- |
| Nonnegligible price mass at or below one third in a positive-density fixed-gap sequence | [OptimalThird](dual/OptimalThird_RU.md) gives $\liminf \sum_{0<w_p\le1/3}w_p^2/p\ge(\delta\rho)^4/46656$ for optimal vectors when $n/M\ge\rho$ and $\tau\ge(2+\delta)n$. It gives an exact rounding charge and an effective threshold with concentrated background. [Lean component](dual/OptimalThird.lean). |
| Exact loss for complementary paths | [ComplementaryPath](dual/ComplementaryPath_RU.md) and [OptimalPath](dual/OptimalPath_RU.md). Includes an exact finite example with pinned third-price ties and quantitative conditions on light rows. [Lean component](dual/OptimalPath.lean). |
| Arbitrary low prices up to $1/2$ together with unit prices, with arbitrary small-prime prices | [FullMixedCore](dual/FullMixedCore_RU.md) · [Lean budget](dual/FullMixedCore.lean) · [exact Python replay](dual/core_full_certificate.py). Supersedes the more restrictive small-core result for unit heavy prices. |
| Mixed near-unit and light bands | [WideNearUnitCore](dual/WideNearUnitCore_RU.md) permits external positive prices in $[\beta,1/2]\cup[20(1-\beta)/(20-17\beta),1]$ with a growing small-prime core. It also gives an additional convex gluing corollary under its stated assumptions. [Lean](dual/WideNearUnitCore.lean). |
| Uniform lower endpoint slightly below one half | [BelowHalfWide](dual/BelowHalfWide_RU.md) allows all nonzero external prices from $511/1026$ through $1$, with arbitrary small-prime prices. [Lean](dual/BelowHalfWide.lean) · [exact replay](dual/below_half_wide_certificate.py). The $2199/4400$ report is an earlier version. |
| Narrow band at one third plus heavy prices at least five sixths | [MixedThirdFiveSixths](dual/MixedThirdFiveSixths_RU.md) includes the light interval $[1/3,1/3+1/75000]$ with the stated external support assumption. [Lean](dual/MixedThirdBand.lean) · [exact replay](dual/mixed_third_five_sixths_certificate.py). |
| Large total weighted reciprocal mass | [MassThreshold](dual/MassThreshold_RU.md) gives $\Phi_A\le2n-M/4000+o(M)$ for $m\ge1.263$. It uses a Dickman lower bound and checks rational constants in [Lean](dual/MassThreshold.lean). |
| Concentrated low-price load | [ConcentratedPrices](dual/ConcentratedPrices_RU.md) compares a small-second-moment block to its mean and gives quantitative clipping bounds and a finite price reduction. [Lean](dual/ConcentratedPrices.lean). |
| Reciprocal-sparse external supports | [ReciprocalMass](dual/ReciprocalMass.md) treats unweighted external reciprocal mass $\le1+o(1)$, with arbitrary small-prime prices. [MacroMargin](dual/MacroMargin.md) gives a strict extension in its bounded-trigger regime. |
| Separated bands and compatible products | [SeparatedBands](dual/SeparatedBands_RU.md) and [HeavyLowering](dual/HeavyLowering_RU.md). The latter has a separate optimizer identity and an arbitrary-vector comparison under an explicit cheap-overlap budget. [Lean](dual/SeparatedBands.lean) · [Lean](dual/HeavyLowering.lean). |
| Compatible mixed moments and related certificates | [TripleInteraction](dual/TripleInteraction_RU.md) treats mixed compatible pairs, triples, and quartets. [MixedPairCredit](dual/MixedPairCredit_RU.md) and [TieredSpares](dual/TieredSpares_RU.md) give other payment criteria. These are sufficient conditions on the stated classes. |
| Earlier ordered and rooted bounds | [Ordered weights](dual/OrderedWeights_RU.md), [product hinge](dual/ProductHinge_RU.md), [adaptive pairs](dual/AdaptivePairs_RU.md), [split triangles](dual/SplitTriangle_RU.md), [rooted ninth](dual/RootedNinth_RU.md) and [rooted tenth](dual/RootedTenth_RU.md) show the earlier regimes, proofs and checks. The later [rooted full](dual/RootedMixedFull_RU.md) removes the power cutoff for $[1/2,1]$, with the [growing-core transfer](dual/SubpowerCore_RU.md). |

## Exact and asymptotic covering constructions

| Source class or shift | Result and evidence |
| --- | --- |
| Large top factors with arbitrary cofactors | [Colored profiles](dual/ColoredProfiles_RU.md) gives $\tau\le2n$ when the second and largest prime factors, counted with multiplicity, satisfy $p>M^{1/8}$, $q\ge M^{0.48}$, and $pq\ge M^{3/4}$. [Lean constants](dual/ColoredProfiles.lean). |
| Near-cubic top pair | [NearCubicPairs, Section 4](dual/NearCubicPairs_RU.md) gives $\tau\le2n$ for $M^{0.33}<p\le M^{0.331}$ and $M^{0.34}\le q\le M^{0.3536}$, with arbitrary cofactors. [Lean constants](dual/NearCubicPairs.lean). |
| Cofactor profile mixtures | [SeparatedCore](dual/SeparatedCore_RU.md) gives exact $2n$ bounds on its specified combinations of prime ranges, including joint treatment of several source types. |
| Saturated or compatible families | [WeightedGraph](dual/WeightedGraph_RU.md), [saturated pairs](dual/708-saturated-pairs.md), [largest-factor Hall](dual/708-largest-factor-hall.md), and [bipartite compression](dual/708-bipartite-compression.md) give separate hypotheses and explicit residual terms where required. |
| Coefficient one and shift restrictions | [Density and shifts](foundations/density/shifts.md), [few source prime bases](foundations/families/prime-support.md), [runs](foundations/density/runs.md), and [Bohr-set and dilation criteria](dual/708-katai.md). Keep the shift hypotheses. The [lower-bound example](foundations/density/sharp-shift.md) limits a coefficient-one claim, not the coefficient-two asymptotic. |
| Semiprimes, including squares | [Second-order bound](foundations/semiprimes/second-order.md) for the semiprime extremum, with $2n-\sqrt{6n}+O(1)$. It is a restricted source class. |

## Finite certificates and open items

- [Explicit all-$n$ bound](foundations/finite-bound/proof.md). The written proof and rational check give $g(n)\le\lfloor119n/20\rfloor+\pi(12n)$. Its leading term is weaker than the uniform asymptotic coefficient three. [Verifier](foundations/finite-bound/verify_708_h595.py).
- [December $g(9)$ certificate](foundations/g9/README.md). It excludes the normalized case with exactly two primes $\ge13$ both exceeding $\sqrt M$. It does not prove the upper bound 12 for all nine-element sources. The [finite-case dependencies and status](../../STATUS.md#finite-claims) remain in force.
- [Lean reduction of the asymptotic](dual/Erdos708.lean). The final conditional theorems take the sparse and dense comparison, rounding, and prime-count hypotheses as inputs. Their theorem signatures do not establish these inputs.
- [Canonical-to-independent comparison and global minimax](https://github.com/redlydi/Erdos708-Research/blob/4b319c69ebd69ca2d947dbf3b53961bcb9877975/reports/erdos708-stage4-joint-threshold-duality.md). This companion analysis identifies the loss incurred in replacing the independent target measure with a shift-uniform certificate. Its universal compensation step remains open.
- [Remaining price charge](dual/RemainingPrices_RU.md), [mixed-deficit bound](dual/708-deficit-sieve.md), and [deletion obstruction](dual/DeletionObstruction.lean). These record estimates or obstructions for intermediate routes. The full $2+o(1)$ asymptotic and the universal exact $2n$ bound remain open.
