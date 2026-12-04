# Counting the second and third highest prices by level

For a set $A\subseteq[2,M]$ of size $n$ put $\rho=n/M$. On a positive interval $I$ of $M$ consecutive integers let
$$
 \Phi_A(w)=\sum_{a\in A}X_w(a)-\sum_{b\in I}(X_w(b)-1)_+,
 \qquad X_w(b)=\sum_{p\le M}w_pv_p(b),\qquad 0\le w_p\le1.
$$
Use $y=\exp\sqrt{\log M}$, $z=M^{1-(\log M)^{-1/4}}$, $P=\{p:y<p\le z\}$ and $\mu=\sum_{p\in P}w_p/p$. Prices in the small-prime core are unrestricted.

**Theorem.** Uniformly in $A,I,w$,
$$
 \Phi_A(w)/M\le \rho + \mu f(\rho)+o(1).
$$
The full formula for $f$ appears below. In particular, for every fixed $0<\rho\le\sqrt3/16=0.1082531754\ldots$ and $\mu\le4\rho+o(1)$ we have $\Phi_A(w)\le2n+o(M)$. At $\rho=0.001$, the choice $\mu=4\rho$ gives $\Phi_A(w)/n\le1.089454+o(1)$. For $\rho\ge1/6$ the condition $\mu\le\sqrt{3\rho/2}+o(1)$ suffices. These statements bound the indicated price vectors.

## Price levels and divisor counts

By the [row-dependent two-spare estimate, (2)](../asymptotic_2026_12_02/dual/TieredSpares_RU.md), the dual objective is at most $n+\sum_A S(a)+o(M)$, where $S(a)$ is the sum of the second and third highest prices among the distinct prime divisors above $y$. Missing ranks are zero. Primes above $z$ can be discarded in this sum with loss $o(M)$. The sum of these order statistics increases by at most the sum of the newly inserted prices. On $[1,M]$ the cost of primes above $z$ is therefore at most $M\sum_{z<p\le M}1/p=o(M)$ by Mertens' theorem. Below, $S$ denotes the version using $P$.

For $0<t\le1$ set $P_t=\{p\in P:w_p\ge t\}$, $m(t)=\sum_{p\in P_t}1/p$, and $N_t(a)=\#\{p\in P_t:p\mid a\}$. Then
$$
 S(a)=\int_0^1\bigl(1_{N_t(a)\ge2}+1_{N_t(a)\ge3}\bigr)\,dt,
 \qquad \int_0^1 m(t)\,dt=\mu.
$$
At fixed $t$ write $m=m(t)$ and let $x,y'$ be the numbers of rows in $A$ with $N_t\ge2$ and $N_t\ge3$, respectively, each divided by $M$. They obey
$$
 0\le y'\le x\le\rho,\qquad x+2y'\le m^2/2,\qquad y'\le m^3/6.
$$
Indeed, on every row $1_{N\ge2}+2\,1_{N\ge3}\le\binom N2$ and $1_{N\ge3}\le\binom N3$. Summing over the canonical interval and counting multiples of the distinct products $pq$ and $pqr$ gives the moment bounds. Neither inequality requires transfer of joint divisibility to the shifted interval.

It follows by addition and scaling that $x+y'\le F_\rho(m)$ with
$$
 F_\rho(m)=\min\{m^2/2,\ \rho/2+m^2/4,\ \rho+m^3/6,\ 2\rho\}.
$$
The pointwise constraints actually give this exact maximum. When $m^2/2\le\rho$ take $x=m^2/2$, $y'=0$. Otherwise take $x=\rho$ and $y'=\min(\rho,m^2/4-\rho/2,m^3/6)$. Thus with $f(\rho)=\sup_{m>0}F_\rho(m)/m$,
$$
 \frac{1}{M}\sum_A S(a)\le\int_0^1 F_\rho(m(t))\,dt\le\mu f(\rho).
$$
The integral form can be sharper for a specified price vector. Exactness of the pointwise numerical maximum refers only to the displayed frequency constraints.

## Evaluating the one-variable maximum

For $0<\rho<1/6$, let $m_0=(6\rho)^{1/3}$ and let $m_1\in(0,1)$ be the unique root of $m_1^2/2-m_1^3/3=\rho$. Then
$$
 f(\rho)=
 \max\left\{\frac{2\rho}{m_0},\ \frac{m_1}{2}-\frac{m_1^2}{6}\right\}.
$$
To see this, note that $m^2/2-m^3/3$ increases strictly between zero and one. At $m=\sqrt{2\rho}$ it is less than $\rho$, while at $m=\sqrt{6\rho}$ it exceeds $\rho$. Hence $\sqrt{2\rho}<m_1<\sqrt{6\rho}<m_0<1$. Up to $\sqrt{2\rho}$ the active ratio is $m/2$. From there to $m_1$ it is $\rho/(2m)+m/4$, which is increasing. From $m_1$ to $m_0$ it is $\rho/m+m^2/6$, a convex function with maximum at an endpoint. From $m_0$ onward it is $2\rho/m$. This yields the formula. In particular $f(\rho)=\sqrt{\rho/2}\,(1+O(\rho))$ as $\rho\downarrow0$. The density limit in this expansion is separate from the $M\to\infty$ limit in the dual estimate.

For $\rho\ge1/6$ one has $f(\rho)=\sqrt{2\rho/3}$. To see the upper bound, drop the cubic term from the minimum. The resulting ratio increases to $m=\sqrt{6\rho}$, then decreases as $2\rho/m$. At that point $m^3/6\ge\rho$, so the discarded constraint also permits equality.

| $\rho$ | Sufficient mass limit $\rho/f(\rho)$, rounded down |
| ---: | ---: |
| 0.001 | 0.0447160 |
| 0.01 | 0.1412280 |
| 0.0625 | 0.3489449 |
| 0.1 | 0.4217163 |
| 0.3 | 0.6708203 |
| 0.33 | 0.7035623 |

## Exact endpoint for the family $\mu=4\rho$ in this bound

Set $r=\sqrt3/16$. We show $F_r(m)\le m/4$ for all $m$. For $m\le1/2$ use $m^2/2$. For $1/2\le m\le2/3$ use $r/2+m^2/4$ and $m(1-m)\ge2/9\ge2r$. For $2/3\le m\le\sqrt3/2$ use $r+m^3/6$. The function $m/4-m^3/6$ is concave and its values at both endpoints are at least $r$ (with equality at $\sqrt3/2$). Above $\sqrt3/2$, use $2r\le m/4$. Monotonicity of $F_\rho(m)$ in $\rho$ proves the asserted range. For $r<\rho<1/6$ we have $f(\rho)\ge2\rho/(6\rho)^{1/3}>1/4$, and for $\rho\ge1/6$ the square-root formula exceeds $1/4$. This identifies the exact cutoff for the sufficient condition $4f(\rho)\le1$ supplied by this estimate.

[TieredLayer.lean](TieredLayer.lean) checks the two finite count inequalities, the four linear combinations of their bounds and the scalar endpoint argument for rational inputs satisfying $256\rho^2\le3$. It also checks the two endpoint polynomial inequalities for the [capped rank-three estimate](rank-three-cap.md). Continuity gives the real scalar assertions. The integral identities, the sieve input, the maximization and the asymptotic deductions are justified in writing.
