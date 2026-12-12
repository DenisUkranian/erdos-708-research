# The square-root deficit in Lean

Write $D(n)=2n-g(n)$ using the [at-most formulation](src/StrictBound.lean). The source consists of $n$ distinct integers at least 2. In the extremum, $M=\max A$ and the target is $\{s+1,\ldots,s+M\}$ for any natural $s$. The [budget equivalence](src/ExactBudget.lean) identifies $g(n)\le k$ with the earlier positive covering statement for $n>0$.

**Unrestricted result.** For every $n\ge 1$, Lean proves

$$
1\le D(n),\qquad D(n)(D(n)+1)<6n,\qquad
2n-\sqrt{6n}+\tfrac12<g(n)\le 2n-1.
$$

The [limit theorems](src/SquareRootLimit.lean) include $g(n)/n\to 2$ and $D(n)=O(\sqrt n)$. The other direction $D(n)=\Omega(\sqrt n)$ remains open in this development. The final section specifies the remaining cases.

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

## Marked sites and the proposed general proof

The [new draft](../paper/SquareRoot.pdf) gives a proposed proof of the upper estimate. Sections 1–5, the treatment of saturated powers, and the large-prime and sieve arguments still need formal verification as a combined argument.

[HotDifferences](src/HotDifferences.lean) proves that if every row has a proper divisor whose multiples in the interval are all marked, then at most $\binom{h}{2}$ such rows exist for $h$ marked sites. [HotWeight](src/HotWeight.lean) proves that for the capped valuation sum $V$ and $S=\sum_{x\in I}\min(1,(V(x)-1)_+)$, the number of rows with $\Omega(a)\ge3$ and $V(a)\ge1.9$ is at most $50 S^2$. The audit checks both statements.

## The unrestricted upper bound still needed in Lean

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

The reverse implications use [prime deletion](src/PrimeDrop.lean), [division by a common prime](src/CommonPrime.lean) and [periodicity](src/ShiftTau.lean). An induction uses the saving $\min(n-N,\lfloor\sqrt n/K\rfloor)$ above an eventual threshold $N$ so that deleting rows across the threshold is valid. The remaining family is finite at each $n$, with $n$ unbounded. Neither equivalence supplies its right-hand side.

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

The estimate on this smaller family remains open.

[Build guide](README.md) · [Audit](audit/AuditSquareRoot.lean) · [Transcript](audit/square-root-replay.txt)
