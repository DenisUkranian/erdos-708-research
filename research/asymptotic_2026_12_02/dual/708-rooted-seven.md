# Mixed prices on primes at least $M^{1/7}$

**Theorem.** Let $P\subseteq[M^{1/7},M]$ be an arbitrary set of primes with $w_p\in[1/2,1]$, let $X(v)=\sum_{p\in P}w_pv_p(v)$, and let $I$ be any interval of $M$ consecutive positive integers. Uniformly in these choices,
\[
 \sum_{a=1}^M(X(a)-2)_+\le\sum_{b\in I}(X(b)-1)_++o(M).
\]
The [preceding estimate](708-half-mixed.md) assumed $p\ge M^{1/6}$. The present theorem also assumes that the active support lies entirely in the specified range.

## An overlap lemma

Let $H\to\infty$. Let $I_H$ be a half-open interval of real length $H$. Let $R$ be any set of primes at most $H$, with $\min R\to\infty$ and $s=\sum_{p\in R,p\le\sqrt H}1/p\le11/10$. Write $N(v)$ for the number of distinct divisors of $v$ in $R$, and $Z(v)$ for the number at most $\sqrt H$. Then, uniformly,
\[
 \frac1H\#\{v\in I_H:N(v)\ge1\}
 \ge \frac1H\sum_{a\le H}\left(1_{N(a)\ge3}+\tfrac23 1_{N(a)=2}\right)-o(1).
\tag{1}
\]
On the source $N(a)\le Z(a)+1$. Thus the source summand is at most $f(Z)$, with $f(0)=0$, $f(1)=2/3$, and $f(k)=1$ for $k\ge2$. For every integer $k\ge0$,
\[
 3f(k)+\binom k2\le 2k+\binom k4 .
\]
Check $k\le4$ directly. Beyond this range the difference between the right and left sides increases by $2-k+\binom k3\ge0$. The first and unordered pair moments of $Z$ on the source are $s+o(1)$ and $s^2/2+o(1)$: all pair products are at most $H$, all floor errors together are $O(\pi(\sqrt H)^2)=o(H)$, and $\sum_{p\in R}p^{-2}=o(1)$. The mean of $\binom Z4$ is at most $s^4/24$ by counting multiples. Hence the right side of (1), before the error, is at most
\[
1-F(s)+o(1),\qquad F(s)=1-\tfrac23s+\tfrac16s^2-\tfrac1{72}s^4.
\tag{2}
\]
For $s\le24/25$, the two-term Bonferroni lower bound $s-s^2/2-o(1)$ for the target union already dominates (2), because $s+s^3/24\le1$.

## A Selberg bound for the complement on the target

Suppose $24/25\le s\le11/10$. Put $P=\{p\in R:p\le\sqrt H\}$ and $z=\sqrt H/(\log H)^3$, and define
\[
 G=\sum_{\substack{d\le z\\d\text{ squarefree}\\p\mid d\Rightarrow p\in P}}\frac1{\varphi(d)} .
\]
The target density of $Z=0$ is at most $1/G+o(1)$. Take weights $\lambda_d$ indexed by the summands of $G$, with $\lambda_1=1$. On rows with $Z=0$, the square $(\sum_{d\mid v}\lambda_d)^2$ equals one. Elsewhere it is nonnegative. Its normalized mean is
\[
 Q+O\left(H^{-1}(\sum_d|\lambda_d|)^2\right),\qquad
 Q=\sum_{d,e}\lambda_d\lambda_e/[d,e]
  =\sum_r\varphi(r)\left(\sum_{d:r\mid d}\lambda_d/d\right)^2.
\]
Take $y_r=\mu(r)/(G\varphi(r))$ and invert the triangular system $y_r=\sum_{d:r\mid d}\lambda_d/d$. Then $Q=1/G$, $\lambda_1=\sum_r\mu(r)y_r=1$, and
\[
 |\lambda_d|=\frac{d}{G\varphi(d)}\sum_{\substack{k\le z/d\\(k,d)=1\\k\text{ in the support of }G}}\frac1{\varphi(k)}
 \le\frac{d}{\varphi(d)}\ll\log H .
\]
The total error is therefore $O(z^2\log^2H/H)=o(1)$ uniformly.

## A lower bound on $G$ from feasible prime pairs

Order the primes $p\in P$ increasingly and partition $[0,s]$ into intervals of lengths $1/p$ in that order. Uniformly for $t$ in the interval belonging to $p$,
\[
 \frac{\log p}{\log H}\le\frac12\exp(t-s+o(1)).
\tag{3}
\]
For $p\ge H^{1/10}$ use $s-t\le\sum_{p\le q\le\sqrt H,\ q\text{ prime}}1/q$ and the uniform Mertens estimate between these endpoints. For $p<H^{1/10}$ the right side of (3) is at least $\frac12 e^{-11/10+o(1)}>1/10$.

Choose $j\in\{960,964,\ldots,1096\}$ with $j/1000\le s\le(j+4)/1000$. Partition the first $35/50=0.70$ units of $t$-mass into intervals of width $1/50$. Let $C_j$ count the ordered pairs $1\le i,k\le35$ whose ninth-degree Taylor polynomials $E_9(x)=\sum_{\ell=0}^9 x^\ell/\ell!$ satisfy
\[
 E_9(i/50)+E_9(k/50)+10^{-5}\le E_9(j/1000).
\tag{4}
\]
On $[0,11/10]$ the exponential remainder is below $10^{-6}$: the first omitted term is at most $3/10!$, and each subsequent term is at most one tenth of its predecessor. Thus (3) and (4) leave a fixed strict margin in the sum of the two logarithmic costs. Every counted prime product is below $z$ for sufficiently large $H$.

Each rectangle contributes $1/2500$ to the ordered pair mass measured by reciprocal prime weights. Coincident primes cost at most $\sum p^{-2}=o(1)$, and unordered pairs contribute half the off-diagonal mass. In $G$, singleton terms $1/(p-1)\ge1/p$ contribute at least $s-o(1)$, since the mass between $z$ and $\sqrt H$ is $o(1)$. For distinct primes $1/\varphi(pq)\ge1/(pq)$. Thus
\[
 G\ge 1+j/1000+C_j/5000-o(1).
\]
The function $F$ decreases on $[0,11/10]$ because $F'(s)\le-2/3+(11/10)/3<0$. An exact Lean check for the 35 rows of (4) gives
\[
 F((j+4)/1000)(1+j/1000+C_j/5000)\ge1+1/2000.
\]
This proves $1/G\le F(s)+o(1)$ and hence (1), by (2).

## Application to mixed prices

First assume prices $1/2$ and $1$. Work with distinct occurrences, dropping repeated external prime factors from the source for now. Let $N$ count all active prime divisors of a row and let $k$ count the unit-price divisors. Twice the distinct-prime load is $N+k$. On the target and source respectively we use
\[
 (N+k-2)_+=(N-2)_+ +k1_{N\ge2},\qquad
 (N+k-4)_+\le (N-4)_+ +k1_{N\ge4}+\tfrac23 k1_{N=3}.
\]
For the identity, consider $N=0,1,\ge2$. In the inequality the only loss occurs for $N=3$, when $(k-1)_+\le2k/3$ for $k\le3$.

Compare the base hinges at homogeneous price $1/2$ using the [two-spare-prime argument](../../uniform_three_2026_11_26/TWO_SPARES.md) on distinct-prime indicators. For each unit-price prime $q$, take the quotient window of length $H=M/q$ and use $R=(P\setminus\{q\})\cap[1,H]$; larger primes cannot occur on the source and can only increase the target. The extra source term for $q$ is the right side of (1), and the extra target term is at least the left side. A positive source term requires $H\ge M^{2/7}$. For $q\ge M^{1/7}$, primes at most $\sqrt{M/q}$ have upper endpoint at most $M^{3/7}$, so $s\le\log3+o(1)<11/10$ by Mertens' theorem. The strict numerical inequality is also checked using $E_9$ in Lean. The $o(M/q)$ errors sum to $o(M)$ because $\sum_{M^{1/7}\le q\le M}1/q=O(1)$. The same proof works for $p\ge M^\alpha$ for any fixed $\alpha>1/(1+2e^{11/10})$, by replacing $\log3$ with $\max(0,\log((1-\alpha)/(2\alpha)))$.

For general $w\in[1/2,1]$, independently round each price to $1$ with probability $2w-1$ and to $1/2$ otherwise. On any target position with at least two distinct labels, every rounded load is at least one. The target hinge is affine there, so the mean rounded hinge equals its original value. With at most one label it is zero. The original source hinge is bounded above by its rounded mean by convexity. Restoring multiplicities increases the target hinge and costs at most $M\sum_{p\ge M^{1/7}}1/[p(p-1)]=o(M)$ on the source. For the general exponent use $p\ge M^\alpha$ in the same sum.

## Verification

[RootedSeven.lean](RootedSeven.lean) checks all 35 rows and the finite numerical constants. For each $j$ it counts the rectangles using an integer numerator of $E_9(j/1000)$, common denominator $1000^9\cdot9!$, and a rational margin. In an independent Python computation the smallest product was $300302429/300000000$ at $j=1096$. [MixedHalfOverlap.lean](MixedHalfOverlap.lean) checks the quartic majorant and the pointwise hinge comparisons. The Selberg estimate, Mertens' theorem, and the arithmetic application are part of the written proof.
