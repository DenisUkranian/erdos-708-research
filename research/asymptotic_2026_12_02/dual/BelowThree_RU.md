# A strict improvement on coefficient three at positive density

Let $A\subseteq[2,M]$ consist of $n$ distinct integers, with $n\ge\rho M$ for a fixed $0<\rho\le1$. Let $I$ be any interval of length $M$. For all sufficiently large $M$,
$$
 \tau(A,I)\le(3-\rho^2/400)n+o_\rho(n),
 \tag{1}
$$
uniformly in $A$ and $I$. Combined with the [earlier chain of results for vanishing density](https://github.com/redlydi/Erdos708-Research/blob/4b319c69ebd69ca2d947dbf3b53961bcb9877975/reports/erdos708-slow-density-and-fixed-gap.md#11-integer-covering-and-complete-density-bookkeeping), this gives an absolute constant $c>0$ such that $\limsup_{n\to\infty}g(n)/n\le3-c$. The deduction of the absolute constant uses that earlier result. The proof of (1) below is independent of it. The unrestricted coefficient-two bound is open.

## Transfer for three distinct prime divisors

Let $\mathcal H$ be a set of primes with $\sum_{p\in\mathcal H}1/p\le71/50$ and let $U\to\infty$. On any half-open interval of real length $U$, the number of integers divisible by at least one $p\in\mathcal H$, normalized by $U$, is at least the normalized number of $a\in[1,U]$ with at least three distinct prime divisors from $\mathcal H$, up to a uniform error $o(1)$.

Let $b$ be the reciprocal mass of $p\in\mathcal H$ satisfying $p\le\sqrt U$. Every source triple contains at least two such primes. If $b\le1$, counting multiples of pairs bounds the source proportion by $b^2/2$. On the target the first two Bonferroni terms for primes up to $\sqrt U$ give a proportion at least $b-b^2/2-o(1)\ge b^2/2-o(1)$. The error is uniform since the number of singleton and pair terms is $O(\pi(\sqrt U)^2+1)=o(U)$. If $b\ge1$, let $T$ count the prime divisors up to $\sqrt U$ from this set. The same counts give $\mathbb E_I T=b+o(1)$ and $\mathbb E_I T^2\le b+b^2+o(1)$. Cauchy–Schwarz bounds the proportion of nonzero counts below by $b/(1+b)-o(1)\ge1/2-o(1)$. On the source the triple sum is at most $(71/50)^3/6<1/2$. This proves the transfer.

## The dual objective

It suffices to treat positive intervals. If the interval contains zero one position suffices, and a negative interval can be reflected. Let $X(v)=\sum_{p\le M}w_pv_p(v)$ for $0\le w_p\le1$, and put $\Phi=\sum_A X-\sum_I(X-1)_+$.

It suffices to assume $m=\sum_p w_p/p<3-\sqrt3$. Otherwise decrease some prices to attain mass exactly $3-\sqrt3$ and apply $\min(N,2)\ge N-\binom N2/3$ after independent thinning with the prices as probabilities, as in the [ordered comparison proof](ProductHinge_RU.md). The canonical mean of $\min(X,2)$ is at least $1-o(1)$ and on the target $\min(X,1)\le1$. Hence $\Phi\le2n+o(M)$.

Set $\delta=\rho/10$, $\eta=\rho^2/400$ and $y=\log M$. Let $\mathcal H$ consist of primes $p>y$ with $w_p\ge1-\delta$, let $X_H$ be their contribution and $Y=X-X_H$ the remaining load. The reciprocal mass of $\mathcal H$ is at most $(3-\sqrt3)/(1-\delta)<71/50$. Let $G$ consist of rows of $A$ carrying at least three distinct labels in $\mathcal H$. The [row estimate](TieredSpares_RU.md) gives
$$
\Phi\le 3n-\delta |A\setminus G|+o(M).
$$
On each row outside $G$, at least one of the two reserved exterior labels is absent or has price below $1-\delta$. The largest-price label is removed before choosing the two reserves. If $\Phi\ge(3-\eta)n$, then $\delta|A\setminus G|\le\eta n+o(M)$.

Now transfer the entire load $Y$ from rows in $G$. For each $p\notin\mathcal H$ and each $p^j$ dividing a row in $G$, divide both intervals by $p^j$ and apply the preceding lemma on the quotient interval of length $U=M/p^j$. This preserves all primes of $\mathcal H$. A source row divisible by $p^j$ contains three other distinct labels greater than $y$, so $U>y^3$. The errors are uniformly $o(U)$. After multiplication by $w_p$ their sum is $o(M)$, since
$$
\sum_{p,j\ge1} w_p/p^j=\sum_p w_p/(p-1)\le m+1.
$$
Discarding levels of zero demand on $G$ only decreases the target load used in the comparison. We obtain
$$
 \sum_{a\in G}Y(a)
 \le\sum_{b\in I:\,X_H(b)>0}Y(b)+o(M).
$$

On target rows with $X_H>0$ we have $X_H\ge1-\delta$, so
$$
(X_H+Y-1)_+\ge(X_H-1)_++Y-\delta .
$$
On the remaining rows $X_H$ vanishes. By the [comparison for exterior prices of at least $16/25$](ProductHinge_RU.md) the dual objective for $X_H$ alone is at most $2n+o(M)$. Consequently,
$$
 \Phi\le 2n+\delta M +\sum_{a\in A\setminus G}Y(a)+o(M).
$$
The canonical second moment of $Y$ is at most $\mu^2+2\mu<10$, where $\mu=\sum_p w_p/(p-1)\le m+1$. Expand the moment over prime powers. Compare its nonnegative terms with independent geometric valuations having tails $\Pr(v_p\ge j)=1/p^j$. The canonical frequency of simultaneous multiples is at most the reciprocal of the corresponding least common multiple, which bounds the moment by its model value. The model variance is at most $2\mu$.

By Cauchy–Schwarz, $\sum_{A\setminus G}Y\le\sqrt{10M|A\setminus G|}\le n/2+o_\rho(n)$. The last inequality uses $\delta=\rho/10$, $\eta=\rho^2/400$ and $M\le n/\rho$. Thus $\Phi\ge(3-\eta)n$ would imply $\Phi\le(2+0.1+0.5)n+o_\rho(n)$, a contradiction. Rounding an optimal vertex upwards adds at most $\pi(M)=o_\rho(n)$ positions and proves (1). The duality and rounding details appear in the [full proof](ReciprocalMass.md).

If the absolute constant $c$ in the opening paragraph did not exist, there would be a sequence of growing instances with $\liminf\tau/n\ge3$. Pass to a subsequence on which $n/M$ converges. A positive limit contradicts (1). A zero limit contradicts the earlier vanishing-density estimate $2+o(1)$. The exact numerical and finite algebraic comparisons are given in `DensityBudget.lean`. The counts of multiples, moment comparison and limit argument are proved above.
