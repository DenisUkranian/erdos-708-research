# A matching by largest prime factor for Erdős–Surányi problem 708

Write $P^+(m)$ for the largest prime divisor of $m>1$. All errors below are uniform over shifts and the sets considered.

**Lemma.** Let $J$ be a half-open interval of real length $H$ and $\mathcal P$ any set of primes $p\le\sqrt H$. Then
$$
 \#\{j\in J\cap\mathbb Z:(\exists p\in\mathcal P)\ p\mid j\}
 \ge \#\{2\le m\le H:P^+(m)\in\mathcal P\}-o(H).
 \tag{1}
$$

**Proof.** Write $\lambda=\sum_{p\in\mathcal P}1/p$ and $N(j)=\sum_{p\in\mathcal P}1_{p\mid j}$. The number of multiples of each $d$ in $J$ is $H/d+O(1)$. Since $\pi(\sqrt H)^2=o(H)$, Bonferroni gives
$$
 H^{-1}\#\{j:N(j)>0\}\ge \lambda-\lambda^2/2-o(1).
$$
Also $\sum N\ge H\lambda-O(\sqrt H)$ and $\sum N^2\le H(\lambda+\lambda^2)+o(H)$. For $\lambda\ge0.45$ Cauchy–Schwarz therefore bounds the proportion of target numbers with $N>0$ below by $0.45/1.45-o(1)>1-\log 2$. Among integers up to $H$ the proportion with a prime divisor greater than $\sqrt H$ is $\log 2+o(1)$, by summing $\lfloor H/\ell\rfloor$ over $\sqrt H<\ell\le H$ and using Mertens' theorem. This proves (1) for $\lambda\ge0.45$.

Assume $\lambda<0.45$. For fixed $p$ the integers $m$ with $P^+(m)=p$ take the form $pt$, where $t\le U=H/p$ and $P^+(t)\le p$ with the usual convention for $t=1$. If $p\le H^{1/3}$ at least $(\log2-o(1))U$ of the integers $t$ have a prime divisor greater than $\sqrt U\ge p$. For $H^{1/3}<p\le\sqrt H$ at least
$$
 U\left(\log\frac{\log U}{\log p}-o(1)\right)
$$
of the integers $t$ have a prime divisor greater than $p$. Indeed $p\ge\sqrt U$, so the sets of multiples for distinct primes $\ell>p$ are disjoint. The total floor error is at most $\pi(U)=o(U)$. Both estimates are uniform since $U\ge\sqrt H$. Put $z_p=\log(\log\sqrt H/\log p)$, so $\log(\log U/\log p)=\log(2e^{z_p}-1)\ge z_p$. For all $p\in\mathcal P$ this gives
$$
 \#\{m\le H:P^+(m)=p\}\le (H/p)\bigl(1-\min(z_p,\log2)+o(1)\bigr).
$$
For $0\le t\le0.45$ the reciprocal mass of primes satisfying $z_p\le t$ is at most $t+o(1)$ by Mertens' theorem, uniformly in $t$ since both endpoints of the prime interval are bounded below by fixed positive powers of $H$. Integrating the level indicators gives
$$
 \sum_{p\in\mathcal P}\frac{\min(z_p,\log2)}p
 \ge\int_0^{\lambda}(\lambda-t-o(1))\,dt
 =\lambda^2/2-o(1).
$$
The source thus occupies at most $(\lambda-\lambda^2/2+o(1))H$. This proves (1).

**Theorem.** Fix $\delta>0$. Suppose every $a\in A$ has at least two distinct prime factors. Let $p(a)<q(a)$ be the two largest prime bases in its factorization and suppose
$$
 q(a)\ge M^{1/3+\delta},\qquad p(a)^2q(a)\le M.
 \tag{2}
$$
Then for every interval $I$ of $M$ consecutive integers,
$$
 \tau(A,I)\le 2|A|+o_\delta(M).
 \tag{3}
$$
In particular $|A|\ge\rho M$ for fixed $\rho>0$ gives $\tau(A,I)\le(2+o_{\delta,\rho}(1))|A|$. There is no restriction on the number or exponents of the smaller primes. The proof uses the rough-number lemma in the earlier coefficient-three report.

**Proof.** Denote $d_a=a/(p^{v_p(a)}q^{v_q(a)})$. There exist distinct $b_a\in I$ with $d_a\mid b_a$, by the following argument. For a subfamily $S\subseteq A$ let $T$ be the union of the banks of multiples of its $d_a$. For $T\ne I$ we have $d_a>1$ for every $a\in S$. Call a product captured if all its multiples in $I$ lie in $T$. Multiply the prime bases of $a$ in nondecreasing order with multiplicity, stopping at the first captured prefix $d$, no later than $d_a$. Let $r$ be its last prime. Then $a/d$ is composite with no prime divisor smaller than $r$. Since $r<p\le M^{1/3-\delta/2}$ and $q\ge M^{1/3+\delta}$, for some $c=c(\delta)>0$ we have $M/d\ge pq\ge r^{2+c}$ and also $M/d\ge q\to\infty$. The standard lower linear sieve and Buchstab comparison says that every window of length $X\to\infty$ with $X\ge r^{2+c}$ contains at least as many numbers having no prime divisor $<r$ as there are *composites* of this kind up to $X$. For this prefix take $X=M/d$. The resulting target numbers $b=dm$ lie in $T$ and have first captured prefix $d$, so different prefixes give disjoint sets. For fixed $d$ all source $a/d$ are distinct; hence $|T|\ge|S|$. Hall's theorem gives the required $b_a$. Use only the factor $d_a$ of each for coverage.

The number of rows with $q^2\mid a$ or $p^2\mid a$ is $o(M)$. For primes $\ell>Y$ the number of rows with $\ell^2\mid a$ is at most $M\sum_{\ell>Y}1/\ell^2$. Under $p\le Y$ and $q^2\nmid a$ we have $a=dq$ with $d$ in the set of $Y$-smooth numbers. For fixed $Y$ the number of such $a$ is $o_Y(M)$ because $\sum_{P^+(d)\le Y}1/d<\infty$ and $\pi(M/d)/(M/d)\to0$ for each fixed $d$. First send $M$ and then $Y$ to infinity. Reserve two full prime powers per excluded row for the final individual repair.

Among the remaining rows fix $q$ and put $H=M/q$. All but $o(H)$ of these rows can be assigned distinct target positions divisible by $pq$. Divide the target interval by $q$ to obtain a window of length $H$. For any subfamily of this group its second primes $\mathcal P$ lie in $[2,\sqrt H]$ by (2), and $a/q$ are distinct integers up to $H$ satisfying $P^+(a/q)\in\mathcal P$. By (1) the Hall deficiency is at most $o(H)$ uniformly over all subfamilies. The deficiency form of Hall's theorem gives an assignment. The total number of exceptions is $o(M)$: the sum of $1/q$ over $M^{1/3+\delta}\le q\le M$ is bounded. For $H\ge H_0$ use uniformity of the error, and for $H<H_0$ use $\sum_{q>M/H_0}M/q=o_{H_0}(M)$. Leave the first and second primes of all unassigned rows for individual repair.

At a target position $b$ assigned $k$ pairs all $k$ large primes $q$ are distinct by the matching construction. None occurs among the smaller primes $p$ or in the already covered factor $d_a$ at this position, since the primes there are all at most $M^{1/3-\delta/2}$. Thus at $b$ all $k$ primes $q$ can be covered. If $b$ was already selected as $b_a$ the position has no extra cost; all $k$ small primes can be covered individually if necessary at cost at most $k$. If $b$ has not been selected, add it and cover at least one small prime in addition to the large primes. At most $k-1$ individual repairs remain. In either case the additional cost is at most $k$.

Individual repairs by full prime powers remain valid when rows overlap. At each prime $\ell$ and level $\ell^j$, the number already credited does not exceed the number of distinct selected multiples of $\ell^j$. The deficit on any level is bounded by the number of unpaid full powers of base $\ell$. For this prime take as many previously unselected positions of largest $\ell$-adic valuation as the maximum positive level deficit. The full interval has at least as many multiples at each level as the source set. The nested levels therefore receive enough positions. Take the union over primes. Anchors cost $|A|$, assigned rows cost at most one each and the remaining $o(M)$ rows cost two each. This proves (3). Choose zero for an interval containing zero and reflect negative intervals.

The rough-number comparison used here is proved in [PREFIX_SIEVE.md](https://github.com/DenisUkranian/erdos-708-research/blob/main/research/uniform_three_2026_11_26/PREFIX_SIEVE.md), in the sections “Strict rough-number comparison” and “A three-per-row bound.” A commit permalink identifies the cited public version.

## Improvement for mixtures of rows

For any $A$ let $G_\delta(A)$ consist of the rows having at least two prime bases satisfying (2). Then
$$
 \tau(A,I)\le 3|A|-|G_\delta(A)|+o_\delta(M).
 \tag{4}
$$
We use the full earlier proof of $3n+o(n)$ as well as the rough-number lemma. Here are the compatibility details. Remove from $G_\delta$ the $o(M)$ rows where either of the two largest bases occurs to exponent above one. Take a common set of anchors from the earlier construction for all high-rank rows, including the qualifying rows of rank three. Rank-two rows can also be included as rows with $d_a=1$, since any proper subfamily containing one has the whole interval as its union of banks. For qualifying rank-three rows one base remains when selecting prefixes, so the earlier criterion $M/d\ge r^{2+c}$ holds. For the other rows retain the rule removing two or three bases and the rowwise repairs through rank three. The limiting estimate permits a total of $o(M)$ individual repairs on rows of bounded bases. If every rank-one or rank-two row requires an anchor they leave positions free in $I$ since $n\le M-1$.

Let $\varepsilon$ be the exceptional-class parameter of the earlier construction with $0<\varepsilon<\min(1/4,\delta)$. Rows $G_\delta$ satisfy the ordinary comparison provided $\varepsilon<c(\delta)$ also holds, so are outside the exceptional class. The earlier proof assigns pairs with disjoint bases at each position for the exceptional rows and leaves at most $O(\varepsilon n)+o_\varepsilon(n)$ additional atoms for repair. Each exceptional row satisfies $r<p'<q'<r^{1+\varepsilon}$ with $r$ its third largest base, hence $q'\le M^{(1+\varepsilon)/3}$. Each anchor credits only bases at most $M^{1/3}$ because at least its two largest bases have been removed. Thus we can first assign the exceptional pairs without crediting any large base $q\ge M^{1/3+\delta}$ from the present pairs. Postpone individual repairs.

Apply (1) to all remaining rows of $G_\delta$ together as in (3). At an already selected position, including a position of an old exceptional pair, all new $q$ are distinct and free. Credit these primes, leaving their corresponding small $p$ for individual repair if necessary. At a new position at least one small $p$ can also be covered. Each successfully assigned row of $G_\delta$ therefore saves one position as before. Repair all remaining level deficits in a single final step. The earlier estimate with this modification gives $3n-|G_\delta(A)|+O(\varepsilon n)+o_{\varepsilon,\delta}(M)$. Taking $M$ to infinity and then $\varepsilon$ to zero proves (4). This estimate holds at all densities and is significant when $n\gg M$ in the sense $n\ge\rho M$.

## A limitation of the forest condition in the complementary regime

Fix $1/3<\alpha<\beta<1/2$ satisfying $3\beta<4\alpha$ and $3\beta<D<4\alpha$. For large $X$ take the set $P$ of all primes in $(X^\alpha,X^\beta]$. Choose two distinct primes $u,v\in P$ and put $M=uv\lceil X/(uv)\rceil$, so $M\sim X$. Let $A$ contain all positive $a\le M$ divisible by a product of two distinct primes of $P$. Then $\max A=M$, and each row gives exactly one pair from $P$ because $3\alpha>1$.

Write $\lambda=\log(\beta/\alpha)>0$. The sum of $1/p$ over $P$ equals $\lambda+o(1)$. The number of rows is $(\lambda^2/2+o(1))M$ and the demand of pair $pq$ is exactly $\lfloor M/(pq)\rfloor$. On any target interval the sum of occurrences of all pairs is $n+o(M)$ since there are at most $X^{2\beta}=o(M)$ pairs. For some integer $x\in[M^D,2M^D]$ there are at least $(\lambda^3/6-o(1))M$ positions among $b\in(x,x+M]$ divisible by three distinct primes of $P$. Indeed with $x$ chosen uniformly the probability for each triple is $1/(pqr)+O(M^{-D})$ and $3\beta<D$. Four such divisors are impossible since $D<4\alpha$. Thus the total triple count equals the number of those positions.

Any assignment requiring the realized pairs at a position to form a forest must omit at least one edge of the triangle at each of these positions. It therefore leaves at least $(\lambda^3/6-o(1))M$ rows uncovered. This lower bound applies only to assignments subject to the forest condition; it gives no general lower bound for $\tau$.

## A linear saving for arbitrary subsets of the second range

Fix $0<\delta<1/12$. Given an arbitrary $A$, let $k$ count its rows whose two largest prime bases lie in the bands
$$
 M^\delta\le p\le M^{1/3-\delta},\qquad
 M^{1/3+\delta}\le q\le M^{1/2-\delta}.
$$
Here $p^2q\le M$ is unnecessary. For some $c_\delta>0$ we have
$$
 \tau(A,I)\le 3n-c_\delta k^3/M^2+o_\delta(M).
 \tag{5}
$$
This improves the earlier bound by a linear amount when this subclass has positive density, even if $p^2q>M$ holds on every row of the subclass.

**Proof.** As in (4) use the common anchors from the proof of $3n+o(n)$. The two largest bases of these rows have a fixed gap in their exponents, so they lie in the ordinary class. Only $M\sum_{\ell\ge M^\delta}\ell^{-2}=o(M)$ rows can carry a square of either base. Decrease $k$ by that many rows for the proof.

Let $m_{pq}$ count the relevant rows of a given pair, and $N_{pq}$ the multiples of $pq$ in $I$. Distinctness of the rows gives $m_{pq}\le\lfloor M/(pq)\rfloor\le N_{pq}$. Let $N(b)$ and $L(b)$ count the prime divisors of $b$ in the first and second bands, respectively. The following bounds are uniform:
$$
 \sum_{b\in I}N(b)^3\le C_\delta M,\qquad
 \sum_{b\in I}L(b)^2\le C_\delta M.
$$
In the expansions each triple product from the first band and pair product from the second is less than $M$. The reciprocal mass of either band is bounded by Mertens' theorem, and the total floor error is $O(M^{1-3\delta}+M^{1-2\delta})$. Including repetitions gives the required estimates. Hence for every integer $K\ge1$,
$$
 \sum_{b:N(b)>K} N(b)L(b)
 \le\sqrt{K^{-1}\sum_b N(b)^3\sum_b L(b)^2}
 \le C_\delta M/\sqrt K.
$$
For each $q$ construct a fractional matching between its rows and the target positions. From each row $(p,q)$ send $1/(K N_{pq})$ to every position $b$ divisible by $pq$ and satisfying $N(b)\le K$. The total sent by a row is at most $1/K$. The mass reaching any position for fixed $q$ is at most $N(b)/K\le1$ because $m_{pq}\le N_{pq}$. Before discarding positions $N>K$ the total mass was $k/K$; at most $K^{-1}\sum_{b:N>K}N(b)L(b)$ is discarded. Integrality of bipartite matching assigns at least $(k-C_\delta M/\sqrt K)/K$ rows, using distinct positions for each fixed $q$. For $k>0$ choose $K=\lceil(2\max(1,C_\delta)M/k)^2\rceil$. With $k\le M$ this gives at least $c_\delta k^3/M^2$ successful assignments. The case $k=0$ is empty.

No large $q$ was previously credited at an anchor or on treating exceptional rows in the earlier proof when its inner parameter is less than $\delta$ and the gap between the bands. The count in (4) therefore saves one unit of the additional budget at each assigned row. Use the original estimate for unassigned rows. This proves (5).
