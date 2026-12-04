# Coupled rounding of light and heavy prices in problem 708

Let $J=[1,M]\cap\mathbb Z$ and let $I$ be any interval of $M$ consecutive positive integers. Suppose $w_p=0$ for $p\le y$, where $y\to\infty$, and let $X(v)=\sum_p w_pv_p(v)$. Split the positive support into $H$ and $L$. For $h\in H$ assume $a\le w_h\le b$, where $1/2<a\le b\le1$ and $b=\max_{h\in H}w_h$. For $\ell\in L$ assume $0<w_\ell\le1-a$. Put
\[
 s=\sum_{h\in H,\ h\le M^{1/3}}1/h,qquad
 k=\sum_{h\in H,\ w_h<b}1/h+\sum_{\ell\in L,\ w_\ell>1-b}1/\ell.
\]
Suppose $k\le11/15+o(1)$. In particular, if all heavy prices equal $a$, then $k=0$ regardless of the masses of the two supports.

**Theorem.** If
\[
 \frac1M\sum_{v\in I}\sum_{\ell<j,\ \ell,j\in L}
      \min(w_\ell,w_j)1_{\ell j\mid v}
 \le \frac{(2a-1)\min(s,1)^2}{60}+o(1),
 \tag{1}
\]
then
\[
 \sum_{v\in J}(X(v)-2)_+
 \le\sum_{v\in I}(X(v)-1)_++o(M).
 \tag{2}
\]
If all light primes are at most $M^{1/2}$, the left side of (1) can be replaced by
\[
 \frac12\Big(\sum_{\ell\in L}w_\ell/\ell\Big)
              \Big(\sum_{j\in L}1/j\Big).
\]
The proof below also permits the smaller quantity given by the light prices actually discarded on each target row.

## Coupled rounding

Replace exterior valuations by indicators of first occurrences, losing $o(M)$ on the canonical interval and only decreasing the target hinge. With a shared $U$ uniform on $[0,1]$ set
\[
 w'_h=\frac12+\frac121_{U\le2w_h-1},\qquad
 w'_\ell=\frac121_{U>1-2w_\ell}.
\]
Each price preserves its expectation. Convexity bounds the original canonical hinge by the expected rounded hinge.

A target row containing at least two heavy labels has both its original load and every rounded load at least one, so the hinge is affine. On a row with one heavy label and at most one light label the hinge also preserves its mean. Without a light label it vanishes. With one light label the rounded hinge equals $1/2$ precisely when $U\le2w_h-1$ and $U>1-2w_\ell$ both hold. Its expectation is $(w_h+w_\ell-1)_+$. Without heavy labels and with at most two light labels both positive parts vanish.

On any row retain the highest-priced light label when there is one heavy label, the two highest-priced light labels when there are no heavy labels, and all light labels when there are at least two heavy labels. On the retained row the expected rounded hinge equals the original. By Lipschitz continuity, restoring the discarded labels increases the expected rounded hinge by at most the sum of their original prices. Restoring them also increases the original hinge weakly. The increase of the target mean due to rounding is thus at most the mean discarded price. This is at most the left side of (1), since each discarded light label forms a pair with a retained label of at least its price. If the light primes are at most $M^{1/2}$, all pair products are admissible and the pair-count error is at most $O(\pi(M^{1/2})^2)=o(M)$. Then $\min(w_\ell,w_j)\le(w_\ell+w_j)/2$ gives the stated bound.

## Paying the rounding cost

For $U\le2a-1$ every heavy price equals one and there are no light prices. For $U>2b-1$ every positive rounded price equals one half and the [two-spare-prime method](TieredSpares_RU.md) applies. In the intermediate range the price $1/2$ is assigned only to heavy labels satisfying $w_h<b$ and light labels satisfying $w_\ell>1-b$. Their weighted mass is at most $k/2\le11/30+o(1)$, so [the unit-price budget](UnitAnchorBudget_RU.md) applies by Theorem 1 with $t_0=0$.

The pure unit-price branch gives an additional uniform margin $\min(s,1)^2/60$ in normalized averages. If the total reciprocal mass is at least $13/10$, the usual quadratic canonical cap on a subset of mass $13/10+o(1)$ has mean at least $13/10-(13/10)^2/6+o(1)>1+1/60$, while the target cap is at most one. At smaller mass use (3) of the unit-price budget with $d=1$ and $\lambda=0$. If no remainder is positive, the initial reserve up to $t=\min(s,1)$ is at least $t^2/2-t^3/3+o(1)\ge t^2/6+o(1)$. If there is a positive remainder, then $s>1-811/2000-o(1)$ and we use the initial reserve up to $t=59/100$. It exceeds the total positive cost $\int_1^{13/10}v(v-1)\,dv$ by more than $1/60$. Lean verifies all the stated rational comparisons.

Averaging the branches leaves a margin of at least $(2a-1)\min(s,1)^2/60-o(1)$. Assumption (1) makes this sufficient to cover the target rounding loss, proving (2).

**Conditional extension.** If the comparison is proved for every price in $\{0,1/2,1\}$ without a reciprocal-mass restriction, the same calculation gives the comparison for all $0\le w_p\le1$ with an additional error equal to the total discarded light price on target rows. Take $H=\{p:w_p>1/2\}$ and $L=\{p:0<w_p\le1/2\}$ and use the same rounding and deletion. Condition $o(M)$ on this quantity suffices for (2). The calculation alone does not establish this condition in general.

## A common heavy price and a quadratic bound for the cost

**Theorem.** Suppose all heavy prices equal $a\in(1/2,1)$ and all light prices are at most $1-a$. As above $s$ denotes the exterior reciprocal mass of heavy primes up to $M^{1/3}$. Put $A=2a-1$, $B=2(1-a)$ and $m_L=\sum_{\ell\in L}w_\ell/\ell$. If the light primes are at most $\sqrt M$ then the following suffices for (2):
\[
 m_L\le \sqrt{AB/20}\min(s,1).
 \tag{3}
\]
The unweighted reciprocal mass of the light class may grow. For arbitrary support a more general sufficient condition is that the target mean in (4) below be at most $A\min(s,1)^2/60+o(1)$.

Split the price vector into two branches of probabilities $A$ and $B$. In the first the heavy prices are one and the light prices zero. In the second the heavy prices are $1/2$ and the light prices $w_\ell/B\le1/2$. The weighted average gives the original price in each coordinate, so convexity applies on the canonical side. Both branch comparisons are known. The first branch contributes additional slack $\min(s,1)^2/60$ before multiplication by $A$.

Let a target row have $k$ heavy labels and light load $L(v)=\sum_{\ell\in L}w_\ell1_{\ell\mid v}$. For $k\ge2$ the target hinge is affine. For $k=1$ the first branch vanishes, and the second multiplied by $B$ equals $(L(v)-B/2)_+=(L(v)+a-1)_+$ exactly. This holds for any number of light labels. For $k=0$ the difference between the expected rounded and original hinges is
\[
 (L(v)-B)_+-(L(v)-1)_+ .
 \tag{4}
\]
Thus the mixture has a cost only on rows with no heavy prime, and this cost is at most $(L(v)-B)_+$.

For $w_\ell/B\le1/2$ independently round the normalized prices of present labels to $1/2$, preserving their means. By convexity and the integer inequality $(k/2-1)_+\le k(k-1)/12$ we obtain
\[
 (L(v)-B)_+\le\frac{2}{3B}\sum_{\ell<j,\ \ell,j\in L}
       w_\ell w_j1_{\ell j\mid v}.
\]
For $k\ge2$ the integer inequality reduces to $(k-3)(k-4)\ge0$, checked by `CoupledPrices.lean`. Under $\ell,j\le\sqrt M$ every modulus is admissible. Since $w_\ell w_j/B\le 1/4$, the total error from integer parts is $o(M)$ even if $B\to0$. The mean cost is bounded by $m_L^2/(3B)+o(1)$, which by (3) is at most $A\min(s,1)^2/60+o(1)$. This proves the theorem.
