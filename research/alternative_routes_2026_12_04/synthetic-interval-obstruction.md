# An obstruction to a strict saving from divisibility counts

The usual valuation cover uses distinct positions to supply the prime exponents of the source product. Consider a relaxation in which each target position instead carries an arbitrary vector of nonnegative integer prime exponents. Its valuation at a prime $p$ is the corresponding coordinate. A position is called a multiple of a product $D$ if its vector dominates the prime exponents of $D$.

**Proposition.** For every fixed $0<\rho<\tfrac12(\log(3/2))^2$ and every sufficiently large integer $M$, there is an actual source $A\subseteq[2,M]$, a set $P$ of actual primes, and a synthetic target of $M$ positions such that:

- The source size $n$ satisfies $n/M\to\rho$.
- Every product $D\le M$ of primes in $P$, with repetitions permitted, has exactly $\lfloor M/D\rfloor$ target multiples.
- Every product $D>M$ of primes in $P$ has at most one target multiple. Thus two distinct target positions cannot share a prime-power product greater than $M$.
- The least number of distinct target positions that can cover the demands of $A$ on $P$ is $2n-o(M)$.

The prescribed divisor counts attain the corresponding lower counts for an integer interval. The construction shows that those conditions and the collision constraint for products above $M$ cannot give a strictly positive linear saving below $2n$ at these densities. A synthetic target need not have consecutive integer positions that realize its prescribed prime multiples.

## Source and compatible counts

Take fixed $1/3<a<b<1/2$ with $\log(b/a)=\sqrt{2\rho}$. Let $P$ be the primes in $(M^a,M^b]$, and put $K=\sum_{p\in P}p^{-1}$. Mertens' theorem gives $K\to\log(b/a)<\log(3/2)<1/2$. All distinct pairs from $P$ have product at most $M$, and all products of three factors from $P$ exceed $M$. Let $A_0$ be the set of integers at most $M$ divisible by two distinct members of $P$, and set $A=A_0\cup\{M\}$ so that $\max A=M$. The subfamilies for different pairs are disjoint, and no such integer has a repeated prime from $P$. Thus, on putting $\lambda_{pq}=\lfloor M/(pq)\rfloor$, we get
$$
|A_0|=\sum_{p<q\in P}\lambda_{pq}
 =\frac M2\left(K^2-\sum_{p\in P}p^{-2}\right)+O(M^{2b}),
 \qquad d_p=\sum_{q\in P\setminus\{p\}}\lambda_{pq}.
$$
Here $d_p$ is the valuation demand of $A_0$ at $p$, and $\sum_p d_p=2|A_0|$. The additional row when $M\notin A_0$ contributes at most two prime occurrences from $P$. Hence $n=|A_0|+O(1)$ and the total valuation demand of $A$ on $P$ is between $2n-2$ and $2n$.

## Construction of target rows

Choose a fixed $\epsilon>0$ so small that $2\epsilon<1/2-b$ and $4\epsilon<3a-1$. Put $t=M^\epsilon$ and $R=\lfloor M/t^2\rfloor$. Generate $R$ independent random rows, including prime $p$ in each row independently with probability $t/p$. Each inclusion is a single occurrence. The expected row size is $tK<t/2$ for sufficiently large $M$. A Chernoff bound and a union bound over $R\le M$ give probability $1-o(1)$ that every row has at most $2t$ labels.

Let $X_{pq}$ be the number of generated rows containing both $p$ and $q$, and let $E=\sum_{p<q}|X_{pq}-\lambda_{pq}|$. The binomial mean is $Rt^2/(pq)$ and the standard deviation is at most $\sqrt{M/(pq)}$. Consequently
$$
\begin{aligned}
\mathbb E E
 &\le \sum_{p<q\in P}\left(\sqrt{M/(pq)}+1+\frac{t^2}{pq}\right)\\
 &= O\left(M^{1/2+b}+M^{2b}+t^2\right)
 = o(M/t^2).
\end{aligned}
$$
The first bound in the second line uses $\sum_{m\le M^b}m^{-1/2}=O(M^{b/2})$. Let $T$ count pairs consisting of a triple of distinct prime labels and two different generated rows that both contain that triple. Then
$$
\mathbb E T\le \binom{R}{2}t^6
 \sum_{p<q<r\in P}(pqr)^{-2}
 =O(M^2t^2 M^{-3a})=o(M/t^2).
$$
Indeed $\sum_{p>M^a}p^{-2}=O(M^{-a})$ by comparison with all integers. Markov's inequality gives $E+T=o(M/t^2)$ with probability $1-o(1)$, for example with the threshold $\sqrt{(M/t^2)\mathbb E(E+T)}$ when the expectation is positive. Fix an outcome that also satisfies the row-size bound.

Delete all rows that occur in a repeated triple. At most $2T$ rows are deleted, and only $O(t^2T)=o(M)$ pair incidences disappear. Then, while any pair count exceeds its prescribed $\lambda_{pq}$, delete a row containing that pair. Each deletion reduces the sum of positive pair excesses by at least one, and no deletion increases it. This takes at most $E$ further deletions and removes $O(t^2E)=o(M)$ pair incidences. After these deletions all pairs are at or below their prescribed counts. The sum of deficits is at most $E$ plus the number of removed pair incidences, which is $o(M)$. Add exactly one two-label row for each unit of deficit. The pair counts now equal the canonical counts, and every triple still occurs in at most one row.

Discard any generated rows with fewer than two labels before filling the remaining marginals. For each prime $p$, its count in the nonsingleton rows is at most $d_p$, because each such occurrence contributes at least one of the pair incidences through $p$. Since $d_p\le (M/p)K$, the number of singleton rows available to bring the count of $p$ to $\lfloor M/p\rfloor$ is at least
$$
 (M/p)(1-K)-1 \ge \lfloor M/p^2\rfloor
$$
for all sufficiently large $M$, uniformly in $p\in P$. Give $p$ exponent exactly two in that many of its singleton rows and exponent one in the rest. The total number of occupied positions is at most $\sum_p\lfloor M/p\rfloor\le KM<M$. Add empty positions to reach $M$.

The only nontrivial products $D\le M$ supported on $P$ are $p$, $p^2$, and $pq$ with $p\ne q$. Each has its prescribed count. Products $D>M$ have at least three factors with multiplicity. Those involving a repeated prime occur nowhere by the rule for assigning squares. Those containing three distinct primes occur at most once by the deletion step. This proves both counting assertions.

## Cover cost

The nonsingleton rows left over from the random generation contain $O(Rt)=O(M/t)=o(M)$ prime occurrences in total. The repair rows have $o(M)$ occurrences as well. The number of squared singleton rows is at most $M\sum_{p\in P}p^{-2}=o(M)$. Therefore the sum over all target positions of their total valuation in excess of one is $o(M)$. Any cover pays at least $2n-2$ units of total valuation, so it must contain at least $2n-o(M)$ positions.

For the opposite bound, begin with no positions and repeatedly select an unused position that supplies a still unmet prime valuation. The full target supplies the entire demand at every prime because its full prime-power counts agree with $[1,M]$, so such a position exists whenever some demand remains unmet. Each addition decreases the sum of unmet integer demands by at least one. This produces a cover of size at most $2n$.
