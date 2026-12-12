# The square-root deficit in Lean

Write $D(n)=2n-g(n)$ using the [at-most formulation](StrictBound.lean). The source consists of $n$ distinct integers at least 2. In the extremum, $M=\max A$ and the target is $\{s+1,\ldots,s+M\}$ for any natural $s$. The [budget equivalence](ExactBudget.lean) identifies $g(n)\le k$ with the earlier positive covering statement for $n>0$.

**Unrestricted result.** For every $n\ge 1$, Lean proves

$$
1\le D(n),\qquad D(n)(D(n)+1)<6n,\qquad
2n-\sqrt{6n}+\tfrac12<g(n)\le 2n-1.
$$

The [limit theorems](SquareRootLimit.lean) include $g(n)/n\to 2$ and $D(n)=O(\sqrt n)$. The other direction $D(n)=\Omega(\sqrt n)$ remains open in this development. The final section specifies the remaining cases.

## Constructing the lower bound

The proof uses the two groups of primes from the [split-band construction](https://isitsolved.com/journal/71cd057a4258) and the project's earlier [centered construction](../article_2026_12_04/LowerIndependent.lean). The Lean proof includes the supply of primes and all finite rounding steps.

1. Fix $t$ with $t(t+1)\ge 6n$. Choose $\ell=\lceil t/3\rceil$ and $r=t-2\ell$. The unordered products within a set $L$ of $\ell$ primes, including squares, and the products between $L$ and a disjoint set $R$ of $r$ primes give $\ell(\ell+1)/2+\ell r\ge n$ distinct choices. See [pair injectivity](TriangularLower.lean) and [the count](BandCount.lean).
2. [PrimeBands](PrimeBands.lean) uses divergence of the sum of prime reciprocals and a partition by distances to the last prime in $L$. All primes lie within a ratio of $5/4$, and $pu+q<q^2$ for $p\in L$ and $q,u\in R$. The primes may be taken arbitrarily large.
3. Select any $n$ products and use their actual maximum as $M$. [BandCenter](BandCenter.lean) chooses the center by the Chinese remainder theorem. Its selected valuations are two per prime of $L$ and one per prime of $R$. The interval avoids multiples of $q^2$ for $q\in R$.
4. [BandLoad](BandLoad.lean) bounds the sum of the selected valuations by one at every other position. The center can supply at most $2\ell+r=t$ units. A cover must supply $2n$ units, so its size is at least $2n+1-t$.

The theorem `large_band_witness` permits any prescribed lower bound on $M$. Taking $t=D(n)$ rules out $D(n)(D(n)+1)\ge 6n$.

## Extremal values in restricted classes

[ScopedLaw](ScopedLaw.lean) defines `gOn P n` by imposing $P(A,M)$ in the supremum defining $g(n)$. Put $b(n)=\lceil\sqrt n/8\rceil$ for $n>0$, and let $\Omega(a)$ count prime factors with multiplicity. For the union [KnownRange](RootRange.lean) of the four classes below, every interval admits a cover of size at most $2n-b(n)$.

| Sufficient condition | Lean argument |
| --- | --- |
| $M\ge(2n)^5$ | [WideFinal](WideFinal.lean) saves at least $\lceil\lfloor\sqrt n\rfloor/4\rceil$ by packing factors and grouping repeated pairs. |
| $\sum_{a\in A}\Omega(a)\le 2n+b(n)$ | [OmegaSaving](OmegaSaving.lean) combines [pair savings](PairSaving.lean) with [payment for remaining factors](PayRemaining.lean). |
| At least $b(n)$ members of $A$ are prime | [OmegaSaving](OmegaSaving.lean) and [RootRange](RootRange.lean) count a cost of at most one per prime row. |
| $M+b(n)\le 2n$ | The full interval suffices. |

For $n\ge65$ this implies the proposed saving $\max(2,\lfloor\sqrt n/20\,000\,000\rfloor)$ throughout the union. For $n\ge4096$, [SPTransfer](SPTransfer.lean) also proves the saving $b(n)$ whenever $\sum_{a\in A}\Omega(a)\le 2n+2\lfloor\sqrt n\rfloor$.

The lower construction occurs in the wide class and the factor-count class simultaneously. The theorems `squareRootLaw_wide`, `squareRootLaw_omega`, `squareRootLaw_semiprimes` and `squareRootLaw_known` prove $2n-g_P(n)=\Theta(\sqrt n)$ for the corresponding extrema. The lower bound is existential over instances of each size.

## A precise second term for semiprimes

Let $g_{\rm sp}$ denote the extremum over distinct products of two primes, allowing squares. [SPResult](SPResult.lean) proves, for every $n\ge1$,

$$
2n-\sqrt{6n}+\tfrac12<g_{\rm sp}(n)\le 2n-\sqrt{6n+225}+15.
$$

Thus `pair_second_term` gives $g_{\rm sp}(n)=2n-\sqrt{6n}+O(1)$. The [earlier note](../asymptotic_2026_12_02/foundations/semiprimes/second-order.md) gives an additive upper constant of 18 and credits earlier work on this class.

* [SPGraph](SPGraph.lean) puts an edge $pq$ at a chosen multiple. Write $S=\sum_x(v_x-1)$ over occupied sites, with $v_x$ the number of different prime labels there. Mark the primes $T$ having a loop or having $p^2\le M$ and residual demand at least two.
* [SPPay](SPPay.lean) credits one valuation per incident label, uses squares for the additional savings, then pays remaining units separately. With $u=S+|T|$ this gives $\tau+u\le2n$.
* [SPUnion](SPUnion.lean) drops one label per site. The union $U$ of retained labels has size at most $S$ and at most $S$ nonloop edges have an endpoint outside $U$. [SPBad](SPBad.lean) bounds nonloop edges whose smaller prime is unmarked by $4S$. There are at most $|T|$ loops.
* [SPCount](SPCount.lean) counts both orientations of every remaining edge in $U^2\setminus(U\setminus T)^2$. Including the exceptions gives $6n\le u^2+30u$, which yields the stated bound.

## The unrestricted upper bound still needed

[SquareRootLimit](SquareRootLimit.lean) formulates `SquareRootLaw` with Mathlib's two-sided asymptotic relation and proves it equivalent to $\exists K\in\mathbb N,\ \forall n\ge1,\ n\le K D(n)^2$. The separate statement `RequestedBound` requires eventually

$$
g(n)+\max\left(2,\left\lfloor\frac{\sqrt n}{20\,000\,000}\right\rfloor\right)\le 2n .
$$

[RootCore](RootCore.lean) proves two equivalences. For fixed $K\ge8$, `CoreBound K` asks that $\tau+\lfloor\sqrt n/K\rfloor\le 2n$ hold for all sufficiently large $n$ and every instance satisfying all of the following conditions.

* Every source is composite and no prime divides all sources.
* $2n-b(n)<M=\max A<(2n)^5$.
* $\sum_{a\in A}\Omega(a)>2n+2\lfloor\sqrt n\rfloor$.
* $0\le s<\prod_{a\in A}a$.

| Checked theorem | Equivalence |
| --- | --- |
| `requested_iff_core` | `RequestedBound ↔ CoreBound 20000000` |
| `squareRootLaw_iff_core` | `SquareRootLaw ↔ ∃ K, 8 ≤ K ∧ CoreBound K` |

The reverse implications use [prime deletion](PrimeDrop.lean), [division by a common prime](CommonPrime.lean) and [periodicity](ShiftTau.lean). An induction uses the saving $\min(n-N,\lfloor\sqrt n/K\rfloor)$ above an eventual threshold $N$ so that deleting rows across the threshold is valid. The remaining family is finite at each $n$, with $n$ unbounded. Neither equivalence supplies its right-hand side.

## Replay

Run `sh check-strict.sh` here with Lean 4.30.0 and Mathlib v4.30.0 as described in the [build guide](LEAN.md#reproduce). The [square-root audit](AuditSquareRoot.lean) prints definitions, checks the theorem signatures and reports the transitive axiom dependencies. See the [recorded output](square-root-replay.txt). The strict theorem and the square-root results have separate audit files.
