# Mixed prices between one half and one on macroscopic primes

**Theorem.** Let $P\subseteq[M^{1/6},M]$ be a set of primes, with arbitrary individual prices $1/2\le w_p\le1$. Put $X(m)=\sum_{p\in P}w_pv_p(m)$. Uniformly for every interval $I$ of $M$ consecutive positive integers,
$$
 \sum_{a\le M}(X(a)-2)_+\le\sum_{b\in I}(X(b)-1)_+ +o(M).
$$
The exponent $1/6$ may be replaced by any fixed $\alpha>1/(1+2\exp(24/25))$. At positive source density the bound excludes a dual violation by a witness with these prices and this support. The restriction on the witness is essential to this argument.

**Interval lemma.** Let $H\to\infty$, let $J$ be a half-open interval of real length $H$, and let $R$ be any set of primes. For each integer $m$, let $N(m)$ count its distinct prime divisors in $R$, and let $Z(m)$ count those at most $\sqrt H$. Assume $\min R\to\infty$ and
$$
 s=\sum_{\substack{p\in R\\p\le\sqrt H}}\frac1p\le 24/25+o(1).
$$
Then
$$
 \frac1H\#\{b\in J:N(b)\ge1\}
 \ \ge\ \frac1H\sum_{a\le H}
 \left({\bf1}_{N(a)\ge3}+\tfrac23{\bf1}_{N(a)=2}\right)-o(1).
$$

On the source interval $N(a)\le Z(a)+1$. The summand on the right is therefore at most $f(Z(a))$, where $f(0)=0$, $f(1)=2/3$, and $f(k)=1$ for $k\ge2$. Bonferroni gives target density at least $s-s^2/2-o(1)$ for $Z>0$. Each pair of distinct primes at most $\sqrt H$ has product at most $H$, and the floor errors total $O(\pi(\sqrt H)^2)=o(H)$.

For every integer $k\ge0$,
$$
 3 f(k)+\binom{k}{2}\ \le\ 2k+\binom{k}{4}.
$$
There is equality for $k=0,1,2,3,4$. For $k\ge4$ the right side minus the left increases by $2-k+\binom{k}{3}\ge0$ when $k$ increases by one. The mean of $\binom Z2$ on the source is $s^2/2+o(1)$ because $\sum_{p\in R}p^{-2}=o(1)$. The mean of $\binom Z4$ is at most $s^4/24$, since the number of source multiples of each four-prime product is at most $H$ divided by that product. Thus
$$
 H^{-1}\sum_{a\le H} f(Z(a))\ \le\ \tfrac23s-\tfrac16s^2+\tfrac1{72}s^4+o(1).
$$
Ignoring the vanishing errors, the lower target bound exceeds the upper source bound by $s(1-s-s^3/24)/3$. We have $(24/25)+(24/25)^3/24<1$. The error bounds are uniform in the shift and the choice of $R$, given $H$ and the lower bound on $\min R$.

**The two endpoint prices.** First suppose that each price is $1/2$ or $1$. Write $N$ for the number of distinct active divisors and $h$ for the number with unit price. Their contribution to twice the load is $N+h$. On the target,
$$
 (N+h-2)_+=(N-2)_+ +h{\bf1}_{N\ge2}.
$$
On the source,
$$
 (N+h-4)_+\le(N-4)_+ +h{\bf1}_{N\ge4}
                              +\tfrac23h{\bf1}_{N=3}.
$$
For $N=3$ the second inequality follows from $(h-1)_+\le2h/3$, since $h\le3$.

For each unit-price prime $q$, divide its target multiples by $q$ to obtain a quotient interval of length $H=M/q$. Count the other distinct primes in the quotient with $R=P\setminus\{q\}$, ignoring further copies of $q$. Source quotients range from $1$ to $\lfloor H\rfloor$. The lemma shows that the $q$ contribution to $h\mathbf1_{N\ge2}$ on the target pays for the two additional source terms up to $o(H)$, since
$$
 s\le\sum_{M^{1/6}\le p\le\sqrt{M/q}}\frac1p
       \le \log(5/2)+o(1)<24/25.
$$
For general $\alpha$ as in the theorem, replace the logarithmic bound by $\max(0,\log((1-\alpha)/(2\alpha)))$. A positive additional source contribution requires at least two other active prime divisors of the quotient, so $H\ge M^{2\alpha}$. All other $q$ may be omitted from this comparison. Since $\sum_{q\in P}1/q=O_\alpha(1)$, the total error is $o(M)$.

It remains to compare $\sum_{a\le M}(N(a)-4)_+$ with $\sum_{b\in I}(N(b)-2)_++o(M)$. The [two-spare-prime proof](../../uniform_three_2026_11_26/TWO_SPARES.md) gives this homogeneous comparison at price $1/2$ for the indicators of distinct large primes. The linear sums of these indicators on the two intervals differ by $O(\pi(M))=o(M)$. This proves the endpoint result for distinct occurrences.

**Arbitrary prices in the interval.** Independently round $w_p$ to $1$ with probability $2w_p-1$ and to $1/2$ otherwise. On a row with at least two distinct active divisors every rounded load is at least one, so the target hinge is affine in the prices. On a row with at most one such divisor the hinge is zero. The expected rounded target hinge therefore equals the original one. Convexity bounds the source hinge above by its rounded expectation. Average the uniform endpoint result. The total source cost of restoring occurrences after the first is at most $M\sum_{p\ge M^\alpha}1/[p(p-1)]=o(M)$, and restoring target multiplicities can only increase the target hinge.

[MixedHalfOverlap.lean](MixedHalfOverlap.lean) checks the integer inequalities, the coefficient $2/3$, the quartic majorant, and the rational constants. Mertens' theorem and the homogeneous comparison are the analytic inputs.
