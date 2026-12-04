# Elementary prime estimates for the sparse proof

[BinomialSparse.lean](BinomialSparse.lean) checks an elementary replacement for two counting inputs to @begcdn's formal proof. It tightens their constants. The sparse covering argument remains due to @begcdn.

## A binomial bound for both inputs

Every prime in $(U,2U]$ divides $\binom{2U}{U}$. It occurs in $(2U)!$ and does not occur in $U!$. Since distinct primes are coprime, their product divides the binomial coefficient, which is at most $2^{2U}$. Hence

$$\sum_{U<p\le2U}\log p\le 2U\log 2.$$

Set $U=2^j$ for $j\ge1$. Each summand $\log p$ is at least $j\log 2$, and $p>2^j$, so

$$\sum_{2^j<p\le 2^{j+1}}\frac1p\le\frac{2}{j}.$$

For $X\ge2$, sum the dyadic shells through $j=\lfloor\log_2 X\rfloor$, starting with $p=2$. The harmonic bound gives

$$\sum_{p\le X}\frac1p\le3+2\log(\log X/\log2).$$

The same shell logarithmic bound gives $\sum_{p\le X}\log p\le4X\log2$ by summing a geometric series through the next power of two. To bound $\pi(4n)$, fix $B$ and split the primes at $B$. The small part has at most $B$ entries. For the large part divide the logarithmic estimate by $\log B$, and then let $B$ grow. Thus $\pi(4n)=o(n)$. Splitting instead at $\sqrt X$ yields $\pi(X)\le\sqrt X+8X\log2/\log X$ for $X>1$. Lean checks the global reciprocal bound and the uniform statement $\pi(4n)\le\varepsilon n$ for all sufficiently large $n$.

These estimates suffice for the original theorem signatures in `PrimeReciprocalBound.lean` and `RoundingPrimeCount.lean`. The original dyadic increment is $4/j$ and the original global bound is $5+4\log(\log X/\log2)$.

## What the sparse proof still uses

| Ingredient | What the binomial argument changes |
| --- | --- |
| **@begcdn, slow vanishing density.** For $t=\log(M/n)$ with $c t\le\log\log M$, the price distribution is tested against actual shifted-interval saturated rows. Smooth profiles use a finite independent-prime model with floor-count error, then ordered rare partners meet the remaining dual charges. | Replaces the dyadic reciprocal bound in the conditional rank argument. Class comparison, the saturation budget, the rare-partner payment and their full assembly still come from @begcdn's formal proof. [Slow comparison](https://github.com/begcdn/erdos-708/blob/bb2a4ae9851a5fb7dca7388cc872395f7dbbe42f/SlowComparison.lean) · [Conditional rank](https://github.com/begcdn/erdos-708/blob/bb2a4ae9851a5fb7dca7388cc872395f7dbbe42f/ConditionalRank.lean) |
| **@begcdn, complementary sparse range.** Witness families, core-pool overlap and exact pair payments control the sparse dual objective when $t$ is at least a sufficiently large multiple of $\log\log M$. | Replaces the global prime reciprocal estimate in the cutoff selection. The witness arguments, finite comparison and final fractional bound remain upstream. [Sparse cutoffs](https://github.com/begcdn/erdos-708/blob/bb2a4ae9851a5fb7dca7388cc872395f7dbbe42f/SparseCutoffs.lean) · [Complementary range](https://github.com/begcdn/erdos-708/blob/bb2a4ae9851a5fb7dca7388cc872395f7dbbe42f/ComplementaryRange.lean) |
| **@begcdn, fractional to integral.** Peel rows containing a prime greater than $4n$, round only the constraints for primes through $4n$, and restore a peeled row in at most two fresh sites. | Supplies the $o(n)$ bound on the number of rounded coordinates. The extreme-point rounding and restoration theorems remain upstream. [Integral cover](https://github.com/begcdn/erdos-708/blob/bb2a4ae9851a5fb7dca7388cc872395f7dbbe42f/IntegralCover.lean) |
| **redlydi, our written sparse route.** The slow-deficit and capped-full-atom comparisons combine saturation, exact valuation compatibility and common-root intersection bounds. They use dimension-one fundamental-lemma and Selberg estimates for shifted quotients. | Dyadic shell summation can substitute for reciprocal upper bounds in multiplicative prime bands, and the elementary log-mass estimate supplies the usual $O(X/\log X)$ prime-count upper bound. The shift-uniform rough-number estimates and dual payment proofs are separate and still require their original citations. [Slow deficit](https://github.com/redlydi/Erdos708-Research/blob/4b319c69ebd69ca2d947dbf3b53961bcb9877975/reports/erdos708-slow-density-and-fixed-gap.md) · [Capped full atoms](https://github.com/redlydi/Erdos708-Research/blob/4b319c69ebd69ca2d947dbf3b53961bcb9877975/reports/erdos708-capped-prime-power-atoms.md) |
| **Our written $5/4+\varepsilon$ regime.** Heavy unitary divisor extraction comes from redlydi. Quotient coloring, separate placement/restoration lists and collision accounting give the later bound. | The upper Mertens estimate used solely to partition low bands can be removed. The rough quotient list capacities still use the lower and upper linear sieve. [Written proof](https://github.com/DenisUkranian/erdos-708-research/blob/3fd612108a19e49823f31b7241fd3f47232213af/research/sparse_threshold_2026_11_26/FIVE_QUARTERS.md) · [Earlier heavy divisor extraction](https://github.com/redlydi/Erdos708-Research/blob/32f397f8fdc00d0e9c73242d8510c541267a30db/reports/erdos708-power-level-cover%20(1).md) |

For the low-band replacement, let $0<a<b$ be fixed. Cover $(M^a,M^b]$ by the dyadic shells meeting it. Their indices range from $\lfloor a\log_2 M\rfloor$ to $\lfloor b\log_2 M\rfloor$, so the reciprocal sum is at most $2\log(b/a)+O(1/\log M)$ for fixed positive $a,b$. Partition the fixed exponent range into intervals with $2\log(b/a)<\nu/2$. The desired bound $\nu$ per low band follows for all sufficiently large $M$. No distribution theorem for primes inside those bands is needed for this particular step.

## Reproduce the replacement in the upper proof

In a separate checkout of the pinned upstream revision `bb2a4ae`, copy [BinomialSparse.lean](BinomialSparse.lean) to `Erdos708BinomialSparse.lean` and add that module to the `roots` list in `lakefile.toml`. Use the compatibility modules [PrimeReciprocalBound](prime-overlay/PrimeReciprocalBound.lean) and [RoundingPrimeCount](prime-overlay/RoundingPrimeCount.lean) in place of the files of the same names. Run `lake build` with Lean 4.33.1.

All 3,496 build jobs completed. Both `AsymptoticCover.integral` and the unchanged `PrizeStatement.main` report only the usual three axiom dependencies. The import audit confirmed that `Mathlib.NumberTheory.Chebyshev` disappears from `PrizeStatement`'s transitive imports. The standalone counting source also checks with the upstream build directory excluded. The sparse covering constructions retain their existing proofs and citations.
