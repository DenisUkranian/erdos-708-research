# Two deletion arguments near the dense endpoint

**Theorem.** There is an absolute $\kappa>0$ such that, for every sufficiently large $M$, every $A\subseteq[2,M]$ of size $n\ge2$, and every interval $I$ of $M$ consecutive integers,
$$
                M\le (2+\kappa)n \quad\Longrightarrow\quad
                \tau(A,I)\le 2n-2.
$$
Both arguments extend the [normalized-valuation deletion test](dense-endpoint.md). The deterministic cutoffs below first give the implication for $M\le2n+M^\delta$, with an absolute $\delta>0$. The final section uses random deletion to get the displayed linear range. These are analytic proofs with unspecified constants. The earlier [density $3/8$ theorem](../density_2026_12_04/README.md) gives an explicit density threshold for $2n$ and uses a finite numerical certificate. The result for exactly $M=2n$ in the deletion-test note also applies at finite lengths.

## A strict margin for unions of prime-power multiples

Let $D$ be a set of prime powers in $[2,M]$, with distinct prime bases. For a uniform integer $z$ in $[1,M]$ put
$$
 X(z)=\sum_{d\in D}1_{d\mid z},\qquad
 f=\mathbb E X=\frac1M\sum_{d\in D}\lfloor M/d\rfloor,\qquad
 s=\sum_{d\in D}\frac1d.
$$
There exist absolute $\eta>0$ and $M_0$ such that for all $M\ge M_0$,
$$
     \Pr(X>0)\le\tfrac12+\eta
     \quad\Longrightarrow\quad f\le1-\eta.
$$

Suppose this fails. Take a sequence $M\to\infty$ with $\Pr(X>0)\le1/2+o(1)$ and $f\ge1-o(1)$. Since $|D|\le\pi(M)=o(M)$, one has $s=f+o(1)$. For distinct elements of $D$ the probability of simultaneous divisibility is at most the reciprocal of their product. Consequently
$$
 \Pr(X>0)\ \ge\ \frac{f^2}{\mathbb E X^2}
 \ \ge\ \frac{f^2}{f+s^2}.
$$
The right side tends to one if $f$ is unbounded along a subsequence. Hence $f$ is bounded, and every limit point $h\ge1$ obeys $h/(1+h)\le1/2$. Therefore $f,s\to1$.

Write $w_d=1/d$. Since $\Pr(X>0)\ge f-\mathbb E\binom X2$ and $\mathbb E\binom X2\le(s^2-\sum_d w_d^2)/2$, we must have $\sum_d w_d^2=o(1)$. Let $H=\{d>\sqrt M\}$. No two members of $D\cap H$ divide the same $z$. Their pair products can be removed from the upper bound on $\mathbb E\binom X2$, so the same argument gives $\sum_{d\in D\cap H} w_d=o(1)$.

The reciprocal mass in $M^{1/4}<d\le M^{1/2}$ is at most $\log 2+o(1)$. For the primes this follows from the difference of Mertens' reciprocal-prime sums. The contribution of higher powers tends to zero because $\sum_p\sum_{j\ge2}p^{-j}<\infty$. It follows that the low set $D_0=\{d\in D:d\le M^{1/4}\}$ has reciprocal mass $s_0\ge 1-\log 2-o(1)$. [Mertens' second theorem](https://mathworld.wolfram.com/MertensSecondTheorem.html)

Let $X_0$ count the members of $D_0$ dividing $z$. In the third factorial moment the total floor error is at most $|D_0|^3/M\le M^{-1/4}$. The weighted sum over distinct unordered triples is $s_0^3/6-o(1)$ because $\sum_d w_d^2=o(1)$ and $s$ is bounded. Thus
$$
 \mathbb E\binom{X_0}{3}\ \ge\
        \frac{(1-\log 2)^3}{6}-o(1).
$$
Furthermore $\mathbb E X_0^6=O(1)$. In its expansion, terms with $j$ distinct moduli contribute in total at most a constant times $s^j$, by coprimality and the reciprocal-product upper bound. Cauchy-Schwarz applied to $\binom{X_0}3$ and $1_{X_0\ge3}$ now implies $\Pr(X_0\ge3)\ge c_0$ for some absolute $c_0>0$ and all large indices. Finally the pointwise bound
$$
          1_{X>0}\ge X-\binom X2+1_{X\ge3}
$$
gives $\Pr(X>0)\ge f-s^2/2+c_0=1/2+c_0-o(1)$. This contradiction proves the uniform margin.

## Deleting the extra positions

A zero site alone covers the product, and reflection handles entirely negative intervals. Assume $I$ is positive. The entire interval covers $A$ by prime-power counts, so assume $M>2n-2$. Put $t=M-2n+2$, hence $1\le t\le M^\delta+2$ and $n\le(M+1)/2$. For $U=[1,M]\setminus A$, define
$$
 C_p=\sum_{u\in U} v_p(u),\qquad d_p=p^{\lfloor C_p/t\rfloor+1},
 \qquad D=\{d_p:d_p\le M\}.
$$
At most $t-1$ omitted canonical entries can be multiples of $d_p$, since $t$ such entries would use more than $C_p$ valuations. There are also at most $\lfloor M/p\rfloor$ such entries. The union in $[1,M]$ of the multiples of $D$ therefore has size at most
$$
       n+\sum_{p\le M}\min(t-1,\lfloor M/p\rfloor).
$$
Split this sum at $p=M^{1-\delta}$. The small primes cost $O(M^\delta)\pi(M^{1-\delta})=o(M)$ for fixed $0<\delta<1$. The other primes cost at most $M(\log(1/(1-\delta))+o(1))$ by Mertens' theorem. Choose an absolute $\delta$ with $\log(1/(1-\delta))<\eta/2$. The union is then at most $(1/2+\eta)M$, and the margin gives
$$
       \sum_{d\in D}\lfloor M/d\rfloor\le(1-\eta)M\le M-t
$$
for sufficiently large $M$.

For completeness, at each prime assign the descending list of canonical valuations to the target positions in descending order of their actual valuations. The normalized value at each site is at most its actual value, because $I$ contains at least $\lfloor M/p^j\rfloor$ multiples at every layer. The normalized total exceeds the source demand by $C_p$. Exactly $\lfloor M/d_p\rfloor$ positions have normalized valuation above $\lfloor C_p/t\rfloor$. The displayed bound supplies at least $t$ positions below or equal to these cutoffs simultaneously at all primes. Delete any $t$ of them. Each prime loses at most $t\lfloor C_p/t\rfloor\le C_p$, proving the claimed product divisibility.

The argument gives existence of $\delta$ and of a sufficiently large threshold. It uses classical prime estimates and requires no finite Hall computation.

## Deleting a positive fraction of the interval

Use the margin $\eta$ proved above, decreasing it so that $0<\eta\le1/8$. Set $\theta=\eta/8$ and $\lambda=\theta/16$. We show that if $n\le(1/2+\eta/4)M$, some cover has size at most $(1-c)M$ for all sufficiently large $M$, where $c=\lambda\eta/4$. We use the same canonical complement $U$, budgets $C_p$ and normalized target valuations $v_p^*(b)$.

Put $m_p=\lfloor M/p\rfloor$ for each prime $p\le M$. Protect all normalized multiples of a prime $p$ if $C_p<\theta m_p$, so that no site with positive normalized valuation there will be deleted. Their total number is at most $(1-\eta)M$. Indeed, if the sum of $m_p$ over these primes exceeded $(1-\eta)M$, choose a subfamily $Q$ just crossing that threshold. Each $m_p\le M/2$, so the sum over $Q$ is at most $3M/2$. In the canonical interval at most $C_p$ elements of $U$ are multiples of $p$. Hence the union of canonical multiples of $Q$ has size at most
$$
 n+\sum_{p\in Q}C_p
 \le (1/2+\eta/4+3\theta/2)M
 \le(1/2+\eta)M .
$$
The margin lemma applied to $D=Q$ contradicts the choice of $Q$. The normalized target has exactly $m_p$ positive positions for each $p$, proving the protection bound.

Also protect all normalized multiples of primes $p>M/(\log M)^4$. Their union has size at most $M\sum_{M/(\log M)^4<p\le M}1/p=o(M)$ by Mertens' theorem. Thus at least $\eta M/2$ sites remain available for large $M$. Mark each available site independently with probability $\lambda$. With probability tending to one there are at least $\lambda\eta M/4$ marks, by the binomial lower-tail bound.

For a prime whose multiples have not been protected, $m_p\ge (\log M)^4-1$ and $C_p\ge\theta m_p$. Write $Z_p$ for the sum of $v_p^*(b)$ over the marked sites and $H=\lfloor\log_2 M\rfloor$. Every normalized weight is at most $H$. Their full sum is $v_p(M!)\le M/(p-1)\le 3m_p$ for large $M$. Independence of the marks and $e^u-1\le(e-1)u$ on $[0,1]$ give
$$
 \mathbb E e^{Z_p/H}
 \le\exp\!\left(\lambda(e-1)\sum_b v_p^*(b)/H\right)
 \le\exp(3\lambda(e-1)m_p/H).
$$
Since $3\lambda(e-1)<\theta/2$, Markov's inequality gives
$$
 \Pr(Z_p>C_p)\le\exp(-\theta m_p/(2H)).
$$
The sum of these probabilities over all primes up to $M$ tends to zero. Protected primes lose no normalized valuation. Choose a successful marking and delete its sites. At every prime the remaining normalized total is at least $v_p(M!)-C_p$, the source demand. Actual valuations dominate the normalized valuations, proving the cover bound.

Finally take $\kappa=c$. When $M\le(2+\kappa)n$, we have $2n-(1-c)M\ge(c-\kappa/(2+\kappa))M\ge cM/2$, which exceeds two for sufficiently large $M$. When $n>(1/2+\eta/4)M$, taking all of $I$ already gives $|I|\le2n-2$ for sufficiently large $M$. This proves the stated implication.
