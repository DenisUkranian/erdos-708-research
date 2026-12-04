# An optimal price vector with two simultaneous positive overlap terms

The mixed-incidence bound and the one-third rounding bound in the [main note](README.md) both allow a positive linear error on the same exact optimum. This happens at a fixed positive limiting density below $1.3\cdot 10^{-5}$, even outside the sufficient reciprocal-mass range of the cubic estimate. The example has dual value $n$. Its source pair bound already gives coefficient two. It identifies a limitation of using unsigned overlap conditions alone to characterize optimality.

## Construction

Take $M=r^5$ along primes $r$, with $I=J=[1,M]\cap\mathbb Z$. Give the primes in the two bands
$$
 H=(M^{0.199},M^{0.200}],\qquad L=(M^{0.219},M^{0.229}]
$$
respective prices $a=1/2+\eta$, $b=1/6+\eta$, where $\eta=1/1000$. All other prices are zero. These bands lie in the middle-prime window for all sufficiently large $M$. Let $X$ use full prime valuations and set $A=\{m\le M:X(m)>1\}$, $n=|A|$. We have $M\in A$. The primal indicator $1_A$ exactly meets every valuation demand, and
$$
 \Phi_A(w)=\sum_A X-\sum_J(X-1)_+=n .
$$
Thus $w$ and $z=1_A$ are optimal.

Write $h=\log(0.200/0.199)$ and $\ell=\log(0.229/0.219)$ for the limiting reciprocal masses of the two bands, by Mertens' theorem. The respective elementary bounds $0.005<h<0.0051$ and $0.044<\ell<0.045$ suffice for the estimates below. The fraction of numbers divisible by any priced prime square is $o(1)$, since it is at most $\sum_{p>M^{0.199}}p^{-2}$. Outside those rows, let $k,j$ denote the numbers of heavy and light divisors. There are at most five priced occurrences per row, at most four of them light. The source consists of rows with $k\ge2$ or with $k=1$, $j\ge3$.

The density has a limit $\rho$. To see this, consider every joint factorial moment $\binom{k}{i}\binom{j}{s}$ of the distinct-divisor counts on $J$. Degrees up to four have all their moduli $\le M^{0.916}$, so termwise floor errors sum to $o(M)$. Of the degree-five moments, only five heavy labels can occur: $4(0.199)+0.219>1$. For five heavy labels all products are $\le M$, and there are $O(\pi(M^{0.2})^5)=o(M)$ floor errors. Higher moments vanish. The reciprocal product sums in the feasible cases converge to $h^i\ell^s/(i!\,s!)$, since repeated prime indices have negligible reciprocal weight. The finite collection of moments determines the distribution of the bounded counts.

The rows with exactly two distinct heavy factors and no additional priced factor, including repeats, have lower density at least $h^2(1-h-\ell)/2$. Count the pairs and subtract all triples obtained by appending one more occurrence. Conversely, the source classification gives
$$
 \frac{h^2}{2}(1-h-\ell)\le \rho\le \frac{h^2}{2}+\frac{h\ell^3}{6}.
 \tag{1}
$$
Here $\mu\to ah+b\ell>0.009$ and $\sqrt{2\rho}<0.0052$. In the optimized cubic mass estimate, $f(\rho)=\inf_{u>0}[\rho/(2u)+u/4+cu^2/6]\ge\sqrt{\rho/2}$. Thus $\mu$ exceeds its sufficient threshold $\rho/f(\rho)$.

## The unsigned source burden exceeds the target credit

The small-prime core is zero, so $d=1$. The clipped exterior loads are $ak$ and $bj$ on every row, including rows with prime squares, when $k,j$ count distinct factors. Define
$$
 B(m)=\mathbf 1_A(m)\left[\binom{k}{2}bj+4\mathbf 1_{\{k=1\}}\binom{j}{3}b^3\right],\qquad
 D(m)=(ak+bj-1)_+-(ak-1)_+-(bj-1)_+ .
$$
For $k=0$ or for $k=1,j\le2$, $D=0$. For $k\ge2$ the row belongs to $A$ and $B\ge bj\ge D$. For $k=1,j=3$ the row belongs to $A$, and
$$
 B-D=4b^3-(a+3b-1)=4b^3-4\eta>0.014 .
$$
The case $k=1,j\ge4$ is impossible. The $1H+3L$ rows have limiting density $h\ell^3/6>0$: four such factors have product $\le M^{0.887}$ and leave insufficient room even for one more priced factor, since $2(0.199)+3(0.219)>1$. Thus
$$
 \liminf_{M\to\infty}\frac{B_A-D_I}{M}\ \ge\ (4b^3-4\eta)\frac{h\ell^3}{6}>0 .
 \tag{2}
$$

## The same light primes occur on both sides of the rounding decision

In the one-third test let $Y$ denote the rounded heavy load, $C$ the light load,
$$
 U_p=\sum_{m:Y(m)<1}z_m v_p(m),\qquad
 V_p=\sum_{m:Y(m)+3C(m)/2>1}(1-z_m)v_p(m).
$$
For each fixed light prime $p$, rows containing exactly one heavy and three distinct lights including $p$ have $Y=1/2$, $C=3b$, $z=1$. Their count is $(M/p)(h\ell^2/2+o(1))$, uniformly in $p$. The product of the three unfixed divisors is at most $M^{0.658}$, while $M/p\ge M^{0.771}$, so the total floor error is $o(M/p)$. These rows contribute to $U_p$.

Rows with exactly one heavy and two distinct lights including $p$, without any further priced occurrence, have $Y=1/2$, $C=2b$, $z=0$, and $Y+3C/2=1+3\eta>1$. Their count is at least $(M/p)(h\ell(1-h-\ell)+o(1))$, uniformly in $p$. Indeed, first count triples $h_1 p q$ with $q\ne p$. For each triple subtract the multiples of $h_1pqt$ for every additional priced factor $t$, allowing $t$ to repeat an existing factor. The upper bound $\lfloor M/(h_1pqt)\rfloor\le M/(h_1pqt)$ pays for these subtractions. Each surviving row is counted once. This gives the asserted lower bound on $V_p$.

Consequently $\liminf M^{-1}\sum_{p\in L} b\min(U_p,V_p)>0$. Even the exact deficit-weighted test in the main note has positive linear cost: on the selected rows just counted its factor $e_m/C_m$ is $1/(6b)$, and on the unselected rows its factor $f_m/C_m$ is $3\eta/(2b)$. Both constants are positive.

## Why the source pair test still succeeds

Outside a set of $o(M)$ repeated-factor rows, all source rows with exactly two heavy factors and no light contribute $2a^2$ to the summand $2e_2$ defining $MQ_A$. Other source rows have limiting upper density at most
$$
 d_{\rm other}=\frac{h^3}{6}+\frac{h^2\ell}{2}+\frac{h\ell^3}{6}.
$$
Every row contributes at most $20a^2$, since it has at most five distinct priced factors. By (1),
$$
 \frac{Q_A}{n/M}\le 2a^2+18a^2\,\frac{d_{\rm other}}{h^2(1-h-\ell)/2}+o(1)<0.77+o(1).
$$
For the final bound the elementary brackets for $h,\ell$ above give $d_{\rm other}/[h^2(1-h-\ell)/2]<0.056$. In particular the example is already controlled by $Q_A\le\rho+o(1)$. The positive terms in (2) and in the one-third test leave the question of an optimum near or above $2n$ open.
