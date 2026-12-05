# Strict integral covers above density 0.1473

Let $A\subseteq[2,M]$, let $n=|A|$, and let $I$ be an interval of $M$ consecutive integers. Define $\tau(A,I)$ to be the minimum cardinality of a set of positions whose product is divisible by $\prod A$. For every fixed

$$
 \rho>\kappa,\qquad \kappa=\frac12\int_{1/3}^{2/3}\frac{\log(3(1-x))}{x}\,dx<\frac{1473}{10000},
$$

there are $c>0$ and $M_0$ such that $n\ge\rho M$ and $M\ge M_0$ imply $\tau(A,I)\le2n-cM$. In particular $n\ge1473M/10000$ gives $\tau(A,I)\le2n-2$ for all sufficiently large $M$. The argument uses the half-sampling certificate in begcdn's formal asymptotic proof and classical prime estimates. The new strict comparison below is a written argument.

## Fractional optimum and price rigidity

An interval containing zero admits its singleton, and reflection reduces a wholly negative interval to a positive one. For a positive interval the fractional covering optimum is the maximum, over prices $z_p\in[0,1]$ for primes $p\le M$, of

$$\Phi(z)=\sum_{x\in A}\sum_p z_pv_p(x)-\sum_{y\in I}\left(\sum_p z_pv_p(y)-1\right)_+.$$

An optimal fractional cover rounds up with cost at most $\pi(M)=o(M)$ additional positions. To prove the theorem it suffices to contradict a sequence $M\to\infty$, $n\ge\rho M$ and $\Phi(z)\ge2n-o(M)$. Use the published valuation dual, the published large-mean estimate retaining a fixed margin, and the [fixed-prime-price rigidity argument](dual-rigidity.md). Along such a sequence $z_p\to0$ for every fixed prime, and the weighted small-prime mean $\sum_{p\le\sqrt M}z_p/p$ is at most eight for all sufficiently large $M$. The total weighted reciprocal mean is then bounded, say by ten. The fixed-prime convergence and $\sum_{p>Y}1/[p(p-1)]\to0$ show that valuations beyond first occurrences contribute $o(M)$ on the canonical side. Dropping those valuations on the target only increases the dual objective, so the same lower bound $2n-o(M)$ applies to the distinct-prime load.

## Removing weak prices and preserving the certificate slacks

Fix a small cutoff $b>0$. Put $\mu_b=\sum_{p\le\sqrt M,\ z_p\le b}z_p/p$. Keep only primes in $P_b=\{p:z_p>b\}$ and use $w(x)=\mu_b+W(x)$, where $W(x)=\sum_{p\in P_b,\,p\mid x} z_p$. The error in the dual upper comparison is $O(M(\sqrt{b\mu_b}+b))$ on both intervals, by the published distinct-price variance bound for the weak primes up to $\sqrt M$. The weak primes above $\sqrt M$ have reciprocal sum $O(1)$ and contribute only $O(bM)$ on the canonical side. On the target their nonnegative contribution can be dropped. The reciprocal mass of $P_b$ is bounded for fixed $b$.

Write $C(x)=(\mu_b-1)_++\operatorname{cert}_{(1-\mu_b)_+}(x)$ for the published half-sampling certificate with its constant background. Its sum on the canonical interval is at most its sum on $I$ plus $o_b(M)$, by its uniformly bounded coefficients on a set of $o_b(M)$ divisor moduli. Its source and target bounds give the nonnegative slacks

$$
 D_S=\sum_{x\in A}(2-w(x)+C(x))+\sum_{x\in[1,M]\setminus A}C(x),\qquad
 D_T=\sum_{y\in I}((w(y)-1)_+-C(y)).
$$

The stronger source threshold $W-2(1-\mu_b)_+$ in the published `top_pivot_bound` gives $D_S\ge n\min(\mu_b,1)$. The preceding upper comparison therefore gives

$$\rho\min(\mu_b,1)\le O(\sqrt{b\mu_b}+b)+o_b(1).$$

Since $\mu_b\le8$, for all sufficiently small fixed $b$ it follows that $\limsup\mu_b=O_\rho(b)$, by completing a square in $\sqrt{\mu_b}$. In particular, for each fixed auxiliary threshold $t>0$ sufficiently small, the total reciprocal *price* from all $z_p\le t$ is $O_\rho(t)+o_t(1)$, including primes above $\sqrt M$. We also get $D_S+D_T\le O_\rho(bM)+o_b(M)$ for fixed $b$ sufficiently small. The small parameter $b$ will be chosen after the auxiliary threshold $t$ and bounds on numbers of hits.

## Almost every source row has two near-unit prices

Call a hit near-unit if its price is at least $9/10$. Let $c,d$ be the top two hit prices in decreasing order of prime base in the retained pool. When there are at least two hits, the certificate on a canonical row satisfies, with $v=(1-\mu_b)_+$,

$$\operatorname{cert}_v\ge \mathbb E[(T+c-v)_++(T+d-v)_+]
 =W-2v+\mathbb E[(v-c-T)_++(v-d-T)_+],$$

where $T$ is the load of a fair subset of all the other hits. For all mixed increments below the top pair, the product of all hits ensures the reserve condition of `row_exact`, since an omitted top prime is at least the extra reserve prime. The top mixed increment is nonnegative, and its loss from exact half-sampling is at most half its expected mixed increment. Expanding the four outcomes for the top two prices gives the inequality. This is the corresponding quantitative form of `top_pivot_bound`. A row with at most one hit has slack $2-w+C\ge1$.

Fix any desired exceptional fraction $\eta>0$. First choose $t$ so small that, by the total reciprocal price estimate and Markov's inequality on the canonical interval, rows of total hit price above $1/40$ from prices at most $t$ number at most $\eta M/3$. Then choose $K$ so large that rows with more than $K$ hits at prices above $t$ number at most $\eta M/3$. Their average count is at most $10/t$. For $b<t$ sufficiently small and large $M$ we have $\mu_b\le1/40$. On every remaining row, with probability at least $2^{-K}$ the fair sample misses every price above $t$ and has $T\le1/40$. If $c$ or $d$ is below $9/10$, the preceding inequality gives a pointwise source slack at least $2^{-K}/20$. Choose $b$ small enough after $K$ to ensure that the resulting sum bound $D_S$ permits fewer than $\eta M/3$ such rows. Since $\eta$ is arbitrary, all but $o(M)$ rows of $A$ have at least two near-unit hits.

## Near-unit pairs in the target interval

For any target site let $S$ denote the sum of the prices in a fair random subset of its active hits of total price $W$. Each pivot of the certificate is at most the average marginal of its own hit over the fair sample of earlier hits. Summing in increasing order of prime base gives $\operatorname{cert}_v\le2\mathbb E[(S-v)_+]$. This is the telescoping identity `payments_eq` together with `pivot_le`, and holds whether or not the target hit product is at most $M$. The complementary subset has price $W-S$ and the same distribution. Therefore the pointwise gap is at least
$$
   (W-v)_+-\mathbb E[(S-v)_++(W-S-v)_+].
$$
The integrand of this difference is nonnegative for any split. If two near-unit hits go to opposite subsets, both $S$ and $W-S$ are at least $9/10$. Since $39/40\le v\le1$, the integrand is at least $4/5$. This follows directly by checking whether each of the two subset sums is above $v$. The split places these two hits in opposite subsets with probability $1/2$, so the gap is at least $2/5$ on any target site with two near-unit hits. [Pointwise hinge inequality in Lean](HalfSamplingGap.lean) · [Half-sampling certificate](https://github.com/begcdn/erdos-708/blob/bb2a4ae9851a5fb7dca7388cc872395f7dbbe42f/HalfSampleCertificate.lean).

The event of having at least two near-unit hits is independent of $b$ for every $b<9/10$. Its count divided by $M$ is at most $O_\rho(b)+o_b(1)$ by the estimate for $D_T$. Let $M$ grow before letting $b$ tend to zero. The fraction of target sites with two or more near-unit hits tends to zero.

## Canonical counts give the density threshold

Let $Q$ be the set of near-unit primes at most $M^{1/3}$ and let $X(y)$ count its hits on a uniform target site. Above we proved $\Pr(X\ge2)=o(1)$. The first three factorial moments of $X$ are bounded uniformly. For $j\le3$ every product of $j$ distinct primes from $Q$ is at most $M$, and the frequency of its multiples on the target differs from its reciprocal by at most $1/M$. The sum of the reciprocal products of ordered $j$-tuples is at most $(\sum_{q\in Q}1/q)^j=O(1)$. The sum of the endpoint errors is at most $\pi(M^{1/3})^j/M=o(1)$. Hence $\mathbb E X^3=O(1)$, and Hölder gives
$$
 \mathbb E[X(X-1)]\le \mathbb E[X^2 1_{X\ge2}]
       \le (\mathbb E X^3)^{2/3}\Pr(X\ge2)^{1/3}=o(1).
$$
Using the second moment counts once again, $\sum_{p\ne q\in Q}1/(pq)=o(1)$. The diagonal sum $\sum_{p\in Q}1/p^2=o(1)$ follows from convergence of $z_p$ to zero for every fixed prime and summability of $\sum_p1/p^2$. Therefore $\sum_{p\in Q}1/p=o(1)$, so only $o(M)$ canonical rows have any near-unit hit up to $M^{1/3}$.

Combining this with the source slack conclusion gives at least $n-o(M)$ rows having two prime divisors above $M^{1/3}$. Such a pair has both primes below $M^{2/3}$ and its product is at most $M$. The resulting upper bound on the covered source proportion is

$$\frac nM\le\frac12\sum_{M^{1/3}<p,q\le M^{2/3},\ pq\le M}\frac1{pq}+o(1)\longrightarrow\kappa.$$

For the limit, Mertens' reciprocal prime estimate gives weak convergence of the measure with mass $1/p$ at $\log p/\log M$ on $[1/3,2/3]$ to the measure with density $dx/x$. The triangular boundary has measure zero. This contradicts $n\ge\rho M$ for $\rho>\kappa$ and establishes a fixed positive fractional saving. Rounding costs $o(M)$, leaving a fixed positive integral saving.

## Exact rational bound on the threshold

The substitution $x=(1+t)/3$ writes $\kappa=\tfrac12\int_0^1 \log(2-t)/(1+t)\,dt$. The integrand is decreasing, so a left Riemann sum gives an upper bound. Put $r=(1-t)/(3-t)$, so $0\le r\le1/3$. In the expansion
$$
 \log(2-t)=2\sum_{j\ge0}\frac{r^{2j+1}}{2j+1}
$$
the four initial terms through $r^7/7$ leave a tail at most $2r^9/[9(1-r^2)]$. The [rational checker](verify_density_threshold.py) uses 4,096 terms in the Riemann sum and rounds each summand upward to a multiple of $10^{-8}$. Its certified upper bound is below $1473/10000$. This checks the numerical threshold independently of floating-point integration.
