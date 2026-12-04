# Coefficient two through density 11/100 for middle-prime mass at most four times the density

Let $n=|A|$, $\rho=n/M$, $P=\{p:\exp(\sqrt{\log M})<p\le M^{1-(\log M)^{-1/4}}\}$, and $\mu=\sum_{p\in P}w_p/p$. Prices at smaller primes are arbitrary in $[0,1]$. For any positive interval $I$ of $M$ consecutive integers let
$$
 X_w(j)=\sum_{p\le M}w_p v_p(j),\qquad
 \Phi_A(w)=\sum_{a\in A}X_w(a)-\sum_{j\in I}(X_w(j)-1)_+ .
$$

**Theorem.** If $\rho\le11/100$ and $\mu\le4\rho+o(1)$, then uniformly in the source, shift and prices,
$$
 \Phi_A(w)\le2n+o(M).
$$
For fixed positive limiting density the error is $o(n)$. This strengthens the mass-restricted endpoint $68/625$ in the [price-level calculation](price-levels.md). The density condition alone does not bound the supremum over all prices.

## Two disjoint savings in the triple count

Use the price-level representation from that calculation. At a fixed level $0<t\le1$, let $P_t=\{p\in P:w_p\ge t\}$ have reciprocal mass $m$. For each canonical integer let $N$ count its distinct prime divisors in $P_t$. Let $x$ and $z$ be the number of source integers with $N\ge2$ and $N\ge3$, respectively, divided by $M$. We have $z\le x\le\rho$ and $x+2z\le m^2/2$. Also $\int_0^1m\,dt=\mu$, and the [two-reserved-primes comparison](../asymptotic_2026_12_02/dual/TieredSpares_RU.md) gives
$$
 \Phi_A(w)/M\le \rho+\int_0^1(x+z)\,dt+o(1).
$$

Suppose $2/3\le m\le22/25$. Let $h$ be the mass of $P_t$ above $M^{1/3}$, and let $s$ be its mass at or below $M^{1/4}$. Mertens' theorem bounds the intervening reciprocal mass by $\log(4/3)+o(1)<36/125$ for all sufficiently large $M$, uniformly over subfamilies. For the strict logarithmic bound it suffices to keep the first four terms of $\exp(36/125)$. Hence $h+s\ge m-36/125$. We claim
$$
 z\le\frac{m^3}{6}-\frac{h^3}{6}-g(s)+o(1),
 \qquad g(s)=\frac{s^4}{8}-\frac{s^5}{20}.
 \tag{1}
$$

First, three primes above $M^{1/3}$ cannot occur together on the canonical interval. The canonical mean of $\binom N3$ is at most $m^3/6-h^3/6+o(1)$ by counting multiples of the remaining products. Removing repeated indices from reciprocal powers costs $o(1)$, uniformly since $m$ is bounded and every prime in $P$ tends to infinity.

Next, let $k$ count the active divisors at most $M^{1/4}$. On every row,
$$
 \binom N3-1_{\{N\ge3\}}\ \ge\
 3\binom k4-6\binom k5 .
$$
For $k<4$ the right side vanishes. For $k=4,5,6$ it is respectively $3,9,9$, whereas the left side is at least $3,9,19$. For $k\ge7$ the right side is nonpositive since $\binom k5/\binom k4=(k-4)/5$. All quadruple products of the small primes are at most $M$ and the number of floor errors is at most $\pi(M^{1/4})^4=o(M)$. Thus the canonical mean of $\binom k4$ equals $s^4/24+o(1)$. The canonical mean of $\binom k5$ is at most $s^5/120$ by counting multiples. These bounds give a further saving of $g(s)$ when passing from the triple moment to the triple event. The two savings are additive because one bounds the triple moment itself and the other bounds its excess over the event indicator. Restricting the resulting event count to $A$ proves (1).

## A rational lower bound for the combined saving

Let $a=21/100$, $v=19/50$ and $\lambda=a^2/2=0.02205$. The convex function $h^3/6$ is at least $\lambda h-a^3/3$ for $h\ge0$. On $0\le s\le1$, $g''(s)=s^2(3/2-s)\ge0$. Its tangent at $v$ has slope $g'(v)=0.02222316>\lambda$. Since $s\ge0$, we obtain
$$
 \frac{h^3}{6}+g(s)\ \ge\
 L(m):=\lambda(m-36/125)-\frac{a^3}{3}-[v g'(v)-g(v)] .
$$
The function $L(m)-(11/100-m/4+m^3/6)$ is concave on $[2/3,22/25]$. Its values at the two endpoints are respectively
$$
 \frac{3195446951}{506250000000}>0,\qquad
 \frac{2875813}{18750000000}>0 .
$$
Therefore $\rho + m^3/6-L(m)\le m/4$ throughout that interval. By (1) and $x\le\rho$, it follows that $x+z\le m/4+o(1)$ uniformly there.

For $0\le m\le1/2$, use $x+z\le m^2/2\le m/4$. For $1/2\le m\le2/3$, combine $x\le\rho$ and $x+2z\le m^2/2$ to obtain $x+z\le\rho/2+m^2/4\le m/4$, because $m(1-m)\ge2/9>2\rho$. For $m\ge22/25$, the trivial bound $x+z\le2\rho\le m/4$ suffices. Integrating over $t$ now gives $\Phi_A(w)/M\le\rho+\mu/4+o(1)$ and completes the proof.

[DoubleSavings.lean](DoubleSavings.lean) checks the rational tangent bound, the logarithm's rational comparison, and the full scalar implication for all nonnegative rational $m$ after the arithmetic reserve is supplied. The counting argument, uniformity of the errors, and integration over the levels are given above. The polynomial inequalities for real parameters follow by the same algebra or by continuity.
