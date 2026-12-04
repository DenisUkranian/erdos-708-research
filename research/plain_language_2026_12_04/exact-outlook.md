# Shorter comparison and exact covering

## A quadratic bound for the large-mean case

In @begcdn's dense comparison, let $U$ be the first-occurrence load from primes up to $\sqrt M$, let $\mu$ be its reciprocal mean, and write $E$ for the average on $[1,M]$. The existing estimate is $E(U-\mu)^2\le\mu+3$. The following pointwise bound applies for $x\ge0$ and $\mu>2$.
$$
\min(2,x)\ge 2-\frac{(x-\mu)^2}{4(\mu-2)}.
$$
For $x\ge2$ it follows from the nonnegative square. For $x\le2$ it is the identity
$$
(x-\mu)^2-4(\mu-2)(2-x)=(x+\mu-4)^2\ge0.
$$
If $\mu\ge11/3$, the variance bound gives $E\min(2,U)\ge1$. The source cap for the full load is at least this large. The target cap at one is at most one, and the total linear load on the target dominates the corresponding source sum by the floor count for each prime power. Subtracting the caps proves the hinge comparison with zero error in this case. This replaces the previous sufficient cutoff $\mu\ge8$ by $\mu\ge11/3$ using the same variance estimate. [Upstream variance](https://github.com/begcdn/erdos-708/blob/bb2a4ae9851a5fb7dca7388cc872395f7dbbe42f/DenseVariance.lean) · [Upstream cutoff](https://github.com/begcdn/erdos-708/blob/bb2a4ae9851a5fb7dca7388cc872395f7dbbe42f/DenseWeakPrices.lean).

For a sharper cutoff, let $t=\sum_p w_p/M$. The same floor counts give $EU\ge\mu-t$ and $EU^2\le\mu^2+\mu$. The second estimate uses $\lfloor M/(pq)\rfloor\le M/(pq)$ for distinct primes and $w_p^2\le w_p$ on the diagonal. Apply the square bound with center $\mu+2$. Then
$$
E(U-\mu-2)^2\le\mu+4+2(\mu+2)t,
$$
and $E\min(2,U)\ge1$ whenever $(3-2t)\mu\ge4+4t$. This condition holds at every sufficiently large $M$ for any fixed $\mu\ge4/3+\delta$, $\delta>0$, since $t\le M^{-1/2}$. It also holds at every length when $\mu\ge2$. In that case there are at least four active primes, and their number $r$ satisfies $r^2\le M$, so $t\le r/M\le1/4$.

Lean verifies the $11/3$ variance argument and the exact $2$ cutoff using canonical raw moments. The variable cutoff is a written refinement. [Lean module](../formalization_2026_12_04/LargeMean.lean).

## Exactly which interval shifts need checking

Fix $M$, a source set, and an active prime $p$. Put $h=\lfloor\log_p M\rfloor$. Fix the starting shift of the interval modulo $p^h$. At all positions except the multiples of $p^h$, the exact $p$-valuations are fixed. The positions divisible by $p^h$ occupy consecutive places in the progression of spacing $p^h$. There are at most $p$, since $M<p^{h+1}$.

Each of these positions specifies a different lift of the shift modulo $p^{h+1}$ at which its valuation increases. If there are fewer than $p$, one can choose an unoccupied lift and give all of them valuation exactly $h$. This pattern is componentwise minimal. If there are $p$, every lift raises exactly one of them. Each choice of the raised position is possible, with exponent exactly $h+1$ by selecting a further lift modulo $p^{h+2}$ that avoids divisibility by $p^{h+2}$. All other positions then retain their fixed values. When the total source demand at $p$ is at most $h$, capping the valuations at that demand already determines the covering constraints.

Perform this reduction for each active prime. The chosen local patterns combine by the Chinese remainder theorem, using the pairwise coprime powers of different primes. Every positive integer shift dominates one of these combinations, and every combination is realized by a positive shift. Thus checking the combinations gives a necessary and sufficient test for a bound on the covering size for a fixed source, uniformly over shifts. To produce an actual counterexample, take the corresponding CRT shift and certify infeasibility of its integer multicover. Using only the cap $h$ is a convenient sufficient test, as in the [earlier finite verifier](../g9_12_or_13/README.md), but can omit a valuation unit that is forced at some phase. Reflection handles a negative interval, and a target containing zero has a one-position cover.

## A greatest-common-divisor test for removing a source

Suppose the current selection covers a product demand $D$ and a source factor $a\le M$ remains. If a fresh multiple of $a$ exists, append it. Otherwise a selected position is already a multiple of $a$, so the selected product is divisible by $\operatorname{lcm}(D,a)$. It then suffices to pay $g=\gcd(D,a)$, since $\operatorname{lcm}(D,a)g=Da$. Pay it in one position if the interval has more multiples of $g$ than there are selected positions. A second option is to add one site per unfulfilled prime unit of $g$. Whenever a unit is missing from the chosen product, an unused multiple of its prime exists because the whole interval pays $Da$. [Lean repair lemma](../formalization_2026_12_04/ExactFiniteLifting.lean).

In a first-cardinality counterexample to $2n$, remove any row $a$ and set $D=\prod_{b\in A\setminus\{a\}}b$. The smaller source has a cover of size at most $2n-2$, within a subinterval if its maximum is smaller. The repair lemma shows that $(2n-1)\gcd(D,a)>M$ and that $\gcd(D,a)$ has at least three prime factors counted with multiplicity. These conditions are necessary for every row. A factorization $a=de$ can also be tested by applying the one-position repair first to $D,d$ and then to $Dd,e$.

## What would close the exact question

The asymptotic comparison and vertex rounding permit an additive error even when $n$ is large. A uniform bound of $2n+o(n)$ is consistent with a cover size of $2n+1$ on some sequence. The covering tools must retain a unit of accounting through the integral step, or the exact conjecture needs a different integral construction.

An honest integrality gap already occurs in the original interval geometry. Let $A=\{3,4\}$ and $I=\{5,6,7,8\}$. Any cover contains $6$ to supply the prime $3$, and $6$ alone gives only one factor of $2$. The optimum integral cover has size two. In the fractional program, $6$ and one third of $8$ suffice, and that solution is optimal because $8$ is the only other even position. With the target $2$-valuation capped at two, half of $8$ suffices and the optimum is $3/2$. These gaps concern the fractional relaxation itself. This instance satisfies the exact $2n$ bound.

Finite searches can combine the [existing exact regimes](../../STATUS.md#exact-covering-results), demand-vector pruning, and the minimal CRT phases above. Wang's [written result](https://github.com/science-prince/erdos-708-interval-divisor-covers/blob/fc929346e7dbe0e818070ef90e4dfbfa06169527/docs/RESULTS.md) covers $M\ge16n^2$, so the elementary $M\le2n$ case and his theorem leave a finite range of $M$ for each fixed $n$. The five previous finite screens cover sizes through fourteen with their stated input. The removal test still leaves cases at $n=15$.

For sufficiently large $n$, the [long-interval proof](../article_2026_12_04/subquadratic-exact.md) gives a cover of size at most $2n-1$ at $M\ge(199/200)n^2$. When fewer than $n/20$ rows have composite first factors in the decomposition, the bound holds from $\lfloor\sqrt M\rfloor\ge4n/5+3$. The multiple-union estimates and the weighted overlap matching are checked in Lean. The selective reservations and final argument are written.

An all-$n$ proof needs an integral covering argument on the unrestricted intermediate range. The [rank and Hall approach](../alternative_routes_2026_12_04/three-prime-factors.md) gives a concrete target. Starting from the budget $\sum_{a\in A}\omega(a)$, assign at least $\sum_{a\in A}\omega(a)-2n$ disjoint pairs of source incidences to target sites under the headwise Hall conditions. Each assigned pair saves one entire selection. This is a sufficient condition. The [rank-two obstruction](../formalization_2026_12_04/MomentObstruction.lean) rules out deriving a sharpened compatible polynomial from that abstract moment data alone. These are reasons to expect improvements to finite bounds and special classes before an unrestricted result.
