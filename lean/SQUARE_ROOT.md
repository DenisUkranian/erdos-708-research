# The square-root deficit in Lean

Write $D(n)=2n-g(n)$ using the [at-most formulation](src/StrictBound.lean). The source consists of $n$ distinct integers at least 2. In the extremum, $M=\max A$ and the target is $\{s+1,\ldots,s+M\}$ for any natural $s$. The [budget equivalence](src/ExactBudget.lean) identifies $g(n)\le k$ with the earlier positive covering statement for $n>0$.

**Unrestricted result.** For every $n\ge 1$, Lean proves

$$
1\le D(n),\qquad D(n)(D(n)+1)<6n,\qquad
2n-\sqrt{6n}+\tfrac12<g(n)\le 2n-1.
$$

The [limit theorems](src/SquareRootLimit.lean) include $g(n)/n\to 2$ and $D(n)=O(\sqrt n)$. The converse follows from [RoughFinal](src/RoughFinal.lean). The theorem [Root.unrestricted](src/RootConclusion.lean) combines the two directions without hypotheses.

$$
D(n)=\Theta(\sqrt n),\qquad
\exists C\in\mathbb N_{>0}\ \forall n\ge1,\quad g(n)+\lfloor\sqrt n/C\rfloor\le 2n.
$$

The [audit](audit/square-root-replay.txt) ends with the full types and axiom lists for the unrestricted law and its integer consequences. The constant is existential. [Jump to the sieve proof](#sieve-reduction).

See the [comparison with earlier work](../PRIORITY.md), including the sharper semiprime results of Tripodo and Chen.

## Constructing the lower bound

The proof uses the two groups of primes from the [split-band construction](https://isitsolved.com/journal/71cd057a4258) and the project's earlier [centered construction](src/LowerIndependent.lean). The Lean proof includes the supply of primes and all finite rounding steps.

1. Fix $t$ with $t(t+1)\ge 6n$. Choose $\ell=\lceil t/3\rceil$ and $r=t-2\ell$. The unordered products within a set $L$ of $\ell$ primes, including squares, and the products between $L$ and a disjoint set $R$ of $r$ primes give $\ell(\ell+1)/2+\ell r\ge n$ distinct choices. See [pair injectivity](src/TriangularLower.lean) and [the count](src/BandCount.lean).
2. [PrimeBands](src/PrimeBands.lean) uses divergence of the sum of prime reciprocals and a partition by distances to the last prime in $L$. All primes lie within a ratio of $5/4$, and $pu+q<q^2$ for $p\in L$ and $q,u\in R$. The primes may be taken arbitrarily large.
3. Select any $n$ products and use their actual maximum as $M$. [BandCenter](src/BandCenter.lean) chooses the center by the Chinese remainder theorem. Its selected valuations are two per prime of $L$ and one per prime of $R$. The interval avoids multiples of $q^2$ for $q\in R$.
4. [BandLoad](src/BandLoad.lean) bounds the sum of the selected valuations by one at every other position. The center can supply at most $2\ell+r=t$ units. A cover must supply $2n$ units, so its size is at least $2n+1-t$.

The theorem `large_band_witness` permits any prescribed lower bound on $M$. Taking $t=D(n)$ rules out $D(n)(D(n)+1)\ge 6n$.

## Extremal values in restricted classes

[ScopedLaw](src/ScopedLaw.lean) defines `gOn P n` by imposing $P(A,M)$ in the supremum defining $g(n)$. Put $b(n)=\lceil\sqrt n/8\rceil$ for $n>0$, and let $\Omega(a)$ count prime factors with multiplicity. For the union [KnownRange](src/RootRange.lean) of the four classes below, every interval admits a cover of size at most $2n-b(n)$.

| Sufficient condition | Lean argument |
| --- | --- |
| $M\ge(2n)^5$ | [WideFinal](src/WideFinal.lean) saves at least $\lceil\lfloor\sqrt n\rfloor/4\rceil$ by packing factors and grouping repeated pairs. |
| $\sum_{a\in A}\Omega(a)\le 2n+b(n)$ | [OmegaSaving](src/OmegaSaving.lean) combines [pair savings](src/PairSaving.lean) with [payment for remaining factors](src/PayRemaining.lean). |
| At least $b(n)$ members of $A$ are prime | [OmegaSaving](src/OmegaSaving.lean) and [RootRange](src/RootRange.lean) count a cost of at most one per prime row. |
| $M+b(n)\le 2n$ | The full interval suffices. |

For $n\ge65$ this implies the proposed saving $\max(2,\lfloor\sqrt n/20\,000\,000\rfloor)$ throughout the union. For $n\ge4096$, [SPTransfer](src/SPTransfer.lean) also proves the saving $b(n)$ whenever $\sum_{a\in A}\Omega(a)\le 2n+2\lfloor\sqrt n\rfloor$.

The lower construction occurs in the wide class and the factor-count class simultaneously. The theorems `squareRootLaw_wide`, `squareRootLaw_omega`, `squareRootLaw_semiprimes` and `squareRootLaw_known` prove $2n-g_P(n)=\Theta(\sqrt n)$ for the corresponding extrema. The lower bound is existential over instances of each size.

## Counting distinct prime factors instead of multiplicities

Write $\omega(a)$ for the number of different prime divisors of $a$, $d=\sum_{a\in A}\omega(a)$ and $t=\lfloor\sqrt n/256\rfloor$. Let $P$ be the union of the prime divisors of the rows with at least two different prime factors.

[SupportSaving](src/SupportSaving.lean) proves the following inequalities for arbitrary shifts and any $M\ge\max A$.

* $2\tau+|P|\le 2d$ for every such source.
* If $n\ge2^{128}$ and $d\le2n+t$, then $\tau+t\le 2n$. This includes all sources with at most two distinct prime divisors per row, with unrestricted exponents. The threshold is a sufficient bound from a dyadic estimate.

To prove the first inequality, assign each row with at least two prime factors to a multiple in the interval. [AtomSites](src/AtomSites.lean) retains a representative for each pair consisting of a position and a prime base. Each occupied position retains at least two labels, and the number of retained pairs is at least $|P|$. [AtomLift](src/AtomLift.lean) uses the [level-cover argument](src/IntervalLevelCover.lean) to pay for each remaining row and prime pair with at most one additional position. Each credit covers the full prime power in its row.

For the second inequality, the wide case is already known. Otherwise assume a saving of $t$ fails. Then $|P|\le4t$ by the first inequality. [PowerSplit](src/PowerSplit.lean) isolates the prime powers with base outside $P$. Their product is coprime to all other rows, so [IsolatedPowers](src/IsolatedPowers.lean) saves at least their number. Hence fewer than $t$ rows are isolated.

For the remaining rows with at most two prime bases, use the labels $(p,j)$ with $p\in P$ and $p^j\le M$. At most $19|P|$ labels have $j<20$. For $j\ge20$, the bound $M<(2n)^5$ forces $p\le(2n)^{1/4}$. [PowerLog](src/PowerLog.lean) bounds the number of these extra labels by $\lfloor\sqrt n\rfloor/16$. [PowerLabels](src/PowerLabels.lean) encodes each such row by two labels, allowing the value one. [PowerBound](src/PowerBound.lean) bounds the resulting number of rows by $n/4$. Every other row contributes at least three to $d$, contradicting $d\le2n+t$.

[SupportRange](src/SupportRange.lean) takes the union of the previous cases, $d\le 2n+t$ and $2d+2t\le4n+|P|$. For $n\ge2^{128}$, [SupportLaw](src/SupportLaw.lean) proves

$$
2n-\sqrt{6n}+\tfrac12 < g_{\rm SupportRange}(n)\le 2n-\lfloor\sqrt n/256\rfloor .
$$

The two-sided theorem is named `squareRootLaw_support`.

## A precise second term for semiprimes

Let $g_{\rm sp}$ denote the extremum over distinct products of two primes, allowing squares. [SPResult](src/SPResult.lean) proves, for every $n\ge1$,

$$
2n-\sqrt{6n}+\tfrac12<g_{\rm sp}(n)\le 2n-\sqrt{6n+225}+15.
$$

Thus `pair_second_term` gives $g_{\rm sp}(n)=2n-\sqrt{6n}+O(1)$. The [earlier note](https://github.com/DenisUkranian/erdos-708-research/blob/3fd612108a19e49823f31b7241fd3f47232213af/research/asymptotic_2026_12_02/foundations/semiprimes/second-order.md) gives an additive upper constant of 18 and credits earlier work on this class.

* [SPGraph](src/SPGraph.lean) puts an edge $pq$ at a chosen multiple. Write $S=\sum_x(v_x-1)$ over occupied sites, with $v_x$ the number of different prime labels there. Mark the primes $T$ having a loop or having $p^2\le M$ and residual demand at least two.
* [SPPay](src/SPPay.lean) credits one valuation per incident label, uses squares for the additional savings, then pays remaining units separately. With $u=S+|T|$ this gives $\tau+u\le2n$.
* [SPUnion](src/SPUnion.lean) drops one label per site. The union $U$ of retained labels has size at most $S$ and at most $S$ nonloop edges have an endpoint outside $U$. [SPBad](src/SPBad.lean) bounds nonloop edges whose smaller prime is unmarked by $4S$. There are at most $|T|$ loops.
* [SPCount](src/SPCount.lean) counts both orientations of every remaining edge in $U^2\setminus(U\setminus T)^2$. Including the exceptions gives $6n\le u^2+30u$, which yields the stated bound.

## Marked sites in the general proof

Section 7 of the [preprint](../paper/SquareRoot.pdf) counts source rows using marked sites. The [short proof check](../paper/SquareRoot.md) connects this argument with the sieve and the unconditional theorem.

[HotDifferences](src/HotDifferences.lean) proves that if every row has a proper divisor whose multiples in the interval are all marked, then at most $\binom{h}{2}$ such rows exist for $h$ marked sites. [HotWeight](src/HotWeight.lean) proves that for the capped valuation sum $V$ and $S=\sum_{x\in I}\min(1,(V(x)-1)_+)$, the number of rows with $\Omega(a)\ge3$ and $V(a)\ge1.9$ is at most $50 S^2$. The audit checks both statements.

## Equivalent formulations of the upper bound

[SquareRootLimit](src/SquareRootLimit.lean) formulates `SquareRootLaw` with Mathlib's two-sided asymptotic relation and proves it equivalent to $\exists K\in\mathbb N,\ \forall n\ge1,\ n\le K D(n)^2$. The separate statement `RequestedBound` requires eventually

$$
g(n)+\max\left(2,\left\lfloor\frac{\sqrt n}{20\,000\,000}\right\rfloor\right)\le 2n .
$$

[RootCore](src/RootCore.lean) proves two equivalences. For fixed $K\ge8$, `CoreBound K` asks that $\tau+\lfloor\sqrt n/K\rfloor\le 2n$ hold for all sufficiently large $n$ and every instance satisfying all of the following conditions.

* Every source is composite and no prime divides all sources.
* $2n-b(n)<M=\max A<(2n)^5$.
* $\sum_{a\in A}\Omega(a)>2n+2\lfloor\sqrt n\rfloor$.
* $0\le s<\prod_{a\in A}a$.

| Checked theorem | Equivalence |
| --- | --- |
| `requested_iff_core` | `RequestedBound ↔ CoreBound 20000000` |
| `squareRootLaw_iff_core` | `SquareRootLaw ↔ ∃ K, 8 ≤ K ∧ CoreBound K` |

The reverse implications use [prime deletion](src/PrimeDrop.lean), [division by a common prime](src/CommonPrime.lean) and [periodicity](src/ShiftTau.lean). An induction uses the saving $\min(n-N,\lfloor\sqrt n/K\rfloor)$ above an eventual threshold $N$ so that deleting rows across the threshold is valid. The remaining family is finite at each $n$, with $n$ unbounded. The existential right-hand side follows by applying the forward implication to the theorem in [RoughFinal](src/RoughFinal.lean).

### Further reduction by distinct prime factors

[SupportCore](src/SupportCore.lean) defines `ResidualInstance` by adding both inequalities

$$
d>2n+t,\qquad 2d+2t>4n+|P|
$$

to the conditions above, where $d,t,P$ are as in the distinct-prime estimate. For $K\ge256$, `core_iff_residual` proves that restricting to these instances preserves the eventual statement. The final equivalences are

```lean
requested_iff_residual       : RequestedBound ↔ ResidualBound 20000000
squareRootLaw_iff_residual   : SquareRootLaw ↔ ∃ K : ℕ, 256 ≤ K ∧ ResidualBound K
```

The existential version now follows from the unrestricted theorem. The fixed constant 20,000,000 remains unproved.

[Build guide](README.md) · [Audit](audit/AuditSquareRoot.lean) · [Transcript](audit/square-root-replay.txt)

## Price estimates

The [new reduction](src/RootEstimates.lean) proves `Root.PriceEstimates → SquareRootLaw`. The argument below supplies this premise. The [audit](audit/square-root-replay.txt) prints the records, hypotheses, theorem types and axiom lists. Section 4 of the [preprint](../paper/SquareRoot.pdf) uses the same quadratic formulation to avoid ceiling operations.

For an integer $C$, take the least positive $n$ with $n>(C D(n))^2$ and an instance attaining $g(n)$. If the law fails, such a [record](src/RootRecords.lean) exists for every $C$. For $C\ge5$ it has $C^2<n$ and $M<(2n)^5$. The [deletion argument](src/RootPrivate.lean) bounds a private prime in a failing divisor by $2n$.

### Checked finite estimates

* [Row classification](src/WeightedRows.lean) and [counting](src/WeightedCount.lean) work for arbitrary prime prices in $[0,1]$. If $k$ bounds $\lfloor M/p^j\rfloor$ whenever $p^j\le M$ and $jz_p>33/20$, then

$$
 n\le N_{\rm low}+kN_{\rm pow}+100S^2+(N_{\rm light}+10G/9)^2.
$$

Here $N_{\rm low}$ counts source integers of uncapped weight below $39/20$, $N_{\rm pow}$ counts bases of the indicated powers, and $N_{\rm light}$ counts primes up to $\sqrt M$ of price at least $19/20$. The [pure power charge](src/RootCharge.lean) bounds both prime counts by $10/3$ times `remainder`.
* $S$ is the sum of capped hinges. $G$ here denotes the [gain](src/PrimeReturn.lean) in the sum of uncapped hinges of capped weights when large primes are restored. The proof handles coincident sites.
* For $M\ge2401$ and prices with a common denominator on primes up to $M$, the [scaled comparison](src/RootGap.lean) gives $S\le2F$ and $G\le F+E$, where $F$ is the comparison gap in Section 2.3 and $E$ is the increase of the source excess.
* [Cofactor counting](src/RootFibers.lean) bounds $E$ by a weighted sum over $d\le\sqrt M$. If each positive-weight cofactor has a list of interval multiples of size at least the number of products $dq\le M$ with supported primes $q>\sqrt M$ divided by $L$, and each site occurs on at most $L$ lists, then $E\le L^2 S$.

### Sufficient estimates

For all sufficiently large $C$ and every such narrow record, construct one system of supported rational prices, a width $k$ and lists with parameter $L$ satisfying the conditions above and, with $r=\lfloor\sqrt n\rfloor$,

$$
 2N_{\rm low}\le n,\quad 100k\le r,\quad 400\,\mathrm{remainder}\le r,
 \quad 200F\le r,\quad 400L^2F\le r.
$$

The simultaneous bounds contradict the finite row count. The next reduction constructs the prices and reduces the remaining estimates to conditions on this construction.

## Rounding and localization

[RootBalance](src/RootBalance.lean) derives `Root.PriceEstimates` from `Root.ResidualEstimates` and then applies the counting reduction. The theorem `Root.squareRootLaw_of_balance` takes only `Root.ResidualEstimates` as input. The theorem `Root.residual_of_sieves` supplies this input using the two estimates proved below.

For each first failure with $M\ge2401$, `Record.data` supplies all of the following.

1. A [minimal divisor](src/RootDemand.lean) $T\mid\prod A$ that requires at least $g(n)$ sites, with a smaller cover for every proper divisor.
2. An [allocation](src/RootBudget.lean) $T=\prod_{a\in A}b_a$ with $b_a\mid a$.
3. [Rational prices](src/RootPrices.lean) $z_p=u_p/D$ in $[0,1]$ on the prime support of $T$. Rounding the LP vertex gives $g(n)+\sum_I(W-1)_+\le W(T)+\sum_p(1-z_p)$.

Let $H$ denote the difference $G(W)-G(V)$ defined in Section 4.2 of the preprint. Put $U=\sum_{a\in A}(2-W(b_a))_+$ and let $X$ sum $H$ over integers up to $M$ with at least two distinct repeated primes. Write $J_0$ for the pure-power `remainder` and $R_c$ for the sum of the scaled integer residuals divided by $D$. Set $B=2n-g(n)+2+R_c$ locally in this section.

The [transfer](src/RootTransfer.lean), [prime layer count](src/RootThirds.lean) and [fee decomposition](src/RootLedger.lean) give the following **unconditional inequality on these data**.

$$
 F/3 + J_0 + X + U \le B.
$$

In particular, the witness fees total at most $S/3+2$. Each prime above 3 has a distinct slot $\lfloor p/3\rfloor$ because it is odd and indivisible by 3. The two exceptional primes use separate slots. The bound on $X$ uses disjointness from every pure and mixed stock index.

[RootLocalization](src/RootLocalization.lean) also proves a finite implication. For $jz_p>33/20$ let $N=\lfloor M/p^j\rfloor$. Count the positive $d\le N$ divisible by a square of a prime other than $p$ with weight outside $p$ at most $1/2$. Their count is at most $2X$. If the count is at least $N/K$ for positive integer $K$, then $N\le2K(B-U)$.

### Earlier intermediate targets

For all sufficiently large record parameters, it suffices to prove the following bounds for the data in the narrow range.

* Show $40B\le n$ and $1200(1+L^2)(B-U)\le\lfloor\sqrt n\rfloor$ by controlling the residual row costs.
* Bound $N$ by $\lfloor\sqrt n\rfloor/100$ for every indicated power. The density argument is now verified below.
* Construct the lists in `Root.Lists` with the same $L$ as in the first bound.

The [audit transcript](audit/square-root-replay.txt) includes the exact quantifiers and dependencies. The proof does not extract a numerical saving constant.

## Sieve reduction

[RootSieve](src/RootSieve.lean) proves `Root.squareRootLaw_of_sieves` from two explicit hypotheses. The theorem concerns the original unrestricted $g$. [SiftShort](src/SiftShort.lean) proves the first hypothesis and derives `Root.squareRootLaw_of_rough` from the second alone. [RoughFinal](src/RoughFinal.lean) proves the second hypothesis and deduces the unconditional theorem.

### Checked steps

* [Variable covering budget](src/RootMultiplicity.lean). For $m=g(n)-1$, a first failure gives $M^m<(pE_p)^m M^n$. For $C\ge600$, the exponent test of the strict proof applies unless $E_p=1$ and $p^2\le M$.
* [Row costs](src/RootRows.lean) and [residual bound](src/RootResidual.lean). If $f$ counts those exceptions, Lean proves $R_c\le U+3f$. Consequently $F\le 3e$, $S\le6e$, $X\le e$ and $J_0\le e$ with $e=2n-g(n)+2+3f$.
* [Density](src/RootDensity.lean). Discrete summation by parts and the Chebyshev bound give an eventual [reciprocal sum](src/RootHarmonic.lean) at most $0.99$ over $t<p\le t^2$. Thus at least one percent of $1,\ldots,t^2$ are [smooth](src/RootSmooth.lean) at $t$. The [collision estimate](src/RootMoments.lean) counts single and double divisibility in any translate.
* [Uniform localization](src/RootWidth.lean). For an absolute $H$, whenever $jz_p>1.001$, Lean proves $\lfloor M/p^j\rfloor\le H+30000S+7200000X$. This result has no sieve or density hypothesis.
* [Small arguments](src/RootSmall.lean), [middle multiplicities](src/RootMiddle.lean) and [extreme multiplicities](src/RootEnds.lean) imply [the allowance bound](src/RootAllowance.lean) once localization and the capped cost are small relative to $\sqrt M$. In particular, the proof no longer assumes a bound on the number of low-weight rows.
* [Bright primes](src/RootBright.lean). With $R=\lfloor\sqrt M\rfloor$, $R\ge4$ and $W(d)\le1.01$ for $d\le R$, the reciprocal sum over supported $p\le R$ with $z_p\ge0.85$, multiplied by $R$, is at most $8X+14J_0$.
* [Lists](src/RootLists.lean). For fixed sieve windows, the lists are explicit filters of the interval. A site belongs to at most $2(J+1)^J$ lists by encoding the variable prime exponents. The proof of this overlap bound does not need a lower bound on the number of retained sites.

* [Uniform sieve](src/SiftMain.lean). Write $V(z)=\prod_{p\le z}(1-1/p)$. For $z\ge2$, $k\ge1$ and $N\ge z^k$, the number of integers in $(s,s+N]$ free of prime factors up to $z$ differs from $NV(z)$ by at most $A NV(z)/k^{10}$ with absolute $A$. The proof uses [integer division](src/SiftCount.lean), [short blocks of primes](src/SiftBlocks.lean), [small exponents](src/SiftBase.lean) and [induction on the cutoff](src/SiftStep.lean).
* [Sieve volume](src/SiftVolume.lean). Lean proves $V(z)\log z\le1$ and fixes an absolute $L$ giving counts between $NV(z)/2$ and $2NV(z)$ whenever $z\ge1$ and $N\ge z^L$.
* [Short intervals](src/SiftShort.lean). For $z^{2L}\le\lfloor\sqrt n\rfloor<(z+1)^{2L}$ and $z\ge2$, the window in [RootWindow](src/RootWindow.lean) contains at most $5z^L+400Ld$ primes. This proves `ShortIntervals`.

### Constructing the lists

[Root.rough_quotients](src/RoughFinal.lean) proves the second sieve estimate. Let $R=\lfloor\sqrt M\rfloor$, choose $U^{10}\le R<(U+1)^{10}$ and put $H=\lfloor R/U\rfloor$.

1. [Choose the label](src/RoughLabels.lean). For a cofactor $d$ of positive excess, any prime divisor $p>H$ leaves $a=d/p$ with $a^{10}\le R$. The small-mass estimate applied to $a^{10}$ forces $p$ to be bright. Use the least bright divisor above $H$ as label $k$, defaulting to $1$.
2. For $k=1$ take $X=U$ and $T=H$. For $k>1$ take $X=T=\lfloor R/k\rfloor$. In both cases choose $Z^L\le X<(Z+1)^L$. Then $TZ^L\le R$ and $T<(Z+1)^{10L}$. The [reciprocal sum](src/RoughBand.lean) over $Z<p\le T$ has an absolute bound $B$.
3. [Retain quotients](src/RoughCount.lean). Among the sifted $y$ with $dy$ in the interval, discard those divisible by an earlier eligible label when $k>1$, and those with more than $32B$ distinct intermediate factors. The first set of primes has reciprocal sum at most $1/32$. Double counting shows that at least $NV(Z)/4$ quotients survive, where $N$ is the interval length after division by $d$.
4. [Lift to sites](src/RoughLift.lean). The [fiber count](src/RoughSites.lean) is at most $2NV(Z)$, so the fiber has size at most eight times the size of the corresponding list. The cofactor contributes at most $10L$ intermediate factors after removing its label. Thus $J=10L+32B$ works for all lists and the overlap bound applies.

The two unconditional estimates feed into [RootSieve](src/RootSieve.lean), [RootBalance](src/RootBalance.lean) and [RootEstimates](src/RootEstimates.lean). The [final theorem](src/RootConclusion.lean) uses the original $g$.
