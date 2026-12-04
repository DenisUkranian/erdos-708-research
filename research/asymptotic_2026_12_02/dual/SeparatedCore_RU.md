# Exact covering with separated prime ranges in the cofactor

Let $M$ be sufficiently large and let $S$ consist of all primes up to $M^{0.04}$ together with all primes in $[M^{0.29},M^{0.33}]$. Write $k(a)$ for the full $S$-part of $a$, namely the product of its prime powers with base in $S$.

**Theorem.** Suppose $A\subseteq[2,M]\cap\mathbb Z$. For each $a\in A$ assume $a/k(a)$ is either a prime $q\ge M^{0.34}$ or a product of two primes $p q$ with $M^{0.33}<p\le q$ and $q\ge M^{0.34}$. Then $\tau(A,I)\le2|A|$ in every interval $I$ of $M$ consecutive integers. Single-prime and two-prime quotients may be mixed arbitrarily. Valuations in the $S$-part are unrestricted, and $p=q$ is allowed.

In particular, arbitrary collections of source elements with largest primes $p>M^{0.33}$ and $q\ge M^{0.34}$ are covered when the cofactor $a/(pq)$ has a further prime $r\ge M^{0.29}$. Then $r<M^{0.33}$ and $a/(pqr)<M^{0.04}$. Elements whose entire cofactor $a/(pq)$ is smooth at $M^{0.04}$ are allowed as well. Both types may occur in one set $A$, including at positive density. For example, take all multiples of prime products from three disjoint subranges whose upper exponents sum to less than one. In the indicated ranges the prime in each subrange is uniquely specified by each multiple, and counting multiples gives limiting density equal to the product of the three positive reciprocal masses by Mertens' formula. Each floor error is at most one and their sum is $o(M)$.

## 1. Available positions in each profile

We may take $I$ positive since one position suffices in an interval containing zero and negative intervals can be reflected. To each fixed cofactor $k$ associate the target pool with exact $S$-part $k$. These pools are disjoint. For a label $p$ restrict its pool to multiples of $kp$. If there is no label, use the full pool. Since $p\notin S$, dividing by $kp$ or $k$ leaves an interval $(u,u+X]\cap\mathbb Z$ on which all primes in $S$ are excluded. A required pool with label $p$ has $X=M/(kp)\ge q\ge M^{0.34}$. A nonempty full pool also has $X=M/k\ge M^{0.34}$, and if its source has an element with two primes outside $S$ then $X\ge M^{0.67}$.

Put $Y=M^{0.04}$ and $x=\log_M X$. The lower linear sieve on an interval of length $X$ gives at least
$$
(109/200-o(1))\, X/\log Y=(109/8-o(1))\, X/\log M
$$
integers free of prime divisors up to $Y$. Indeed $\log X/\log Y\ge8.5>4$ and the lower sieve function in Mertens' normalization is nondecreasing and equals $(\log3)/2>109/200$ at $4$.

Now exclude multiples of the middle primes $r\in[M^{0.29},M^{0.33}]$. Fix $v=\log_M r$ and for the upper bound use threshold
$$
Z_r=M^{\min(0.04,,0.99(0.34-v))}\le Y,
\qquad s_0=(0.34-v)/\log_M Z_r.
$$
Dividing the multiples of $r$ by $r$ gives an interval of length $X/r$ with sieve parameter at least $s_0\in[1/0.99,1.25]$. The upper sieve function in Mertens' normalization is nonincreasing and equals $2/s_0$ in this parameter range. The number of $Y$-rough multiples of a given $r$ is therefore at most
$$
\left(\frac2{0.34-v}+o(1)\right)\frac{X}{r\log M}.
$$
Both linear sieve estimates are uniform in the shift and parameters. For instance for an interval of length $T$ take level $T/(\log T)^C$, since the counting error for multiples of any divisor is at most one and the logarithms of all lengths and thresholds are comparable to $\log M$. Continuity gives a uniformly vanishing error in the sieve functions for the indicated parameters, and the reciprocal mass of the $r$ used here is bounded.

By Mertens' estimate and partial summation the sum of the subtracted upper bounds is at most
$$
\left(\int_{0.29}^{0.33}\frac2{v(0.34-v)}\,dv+o(1)\right)\frac{X}{\log M}
=\left(\frac{100}{17}\log\frac{165}{29}+o(1)\right)\frac{X}{\log M}
<\left(\frac{175}{17}+o(1)\right)\frac{X}{\log M},
$$
since $\log(165/29)<7/4$. Partial summation applies to the smooth weight $(0.34-v)^{-1}$ on the fixed interval $[0.29,0.33]$. Thus every pool uniformly contains at least
$$
(Kx-o(1))\frac X{\log X},\qquad K=\frac{109}{8}-\frac{175}{17}.
$$
We have $0.34K=453/400>1$ and $0.67K=30351/13600>2$. Both strict inequalities are used below.

## 2. Selection and final repair

For fixed $k$ and $p$, the remaining prime $q\le X=M/(kp)$ determines each source element. Thus the demand for label $p$ is at most $\pi(X)=(1+o(1))X/\log X$ and fits in its pool. To fill the whole profile let $X=M/k$. If every quotient in the profile is prime, its source size is at most $\pi(X)$, which also fits. Otherwise $x\ge0.67$. The number of elements with two primes outside $S$ is at most
$$
\sum_{M^{0.33}<p\le\sqrt X}\pi(X/p)
\le\left(2\log(50/33)+o(1)\right)\frac X{\log X}< (1+o(1))\frac X{\log X}.
$$
Here $\log(X/p)\ge\tfrac12\log X$, the prime number theorem applies uniformly, and Mertens' formula over the full range up to $M^{1/2}$ bounds the reciprocal mass of $p$. Use $\log(50/33)<1/2$. The total number of elements of a mixed profile is then at most $(2+o(1))X/\log X$, below its target capacity.

For each $p$ in a profile choose the required number of distinct positions from its pool. These numbers sum to the number of source elements with two primes outside $S$ in the profile. Fill the union with arbitrary remaining profile positions up to the number of all source elements of the profile. Each selected position supplies a copy of $k$, and the positions chosen for labels supply the occurrences of $p$. Since these bases lie outside $S$, none of the copies of $k$ uses the same occurrence. Different profiles have disjoint pools. This selects exactly $n$ positions whose product is divisible by $\prod_{a\in A}a/q(a)$.

One occurrence of prime $q(a)$ per element remains. For each prime its total valuation on the full $I$ is at least the source demand, since each prime power has at least as many multiples as on $[1,M]$. While a prime has positive deficit, select a previously unused multiple of that prime. Each addition reduces the total deficit by at least one. At most $n$ positions are added, including when $p=q$. □

## 3. A general condition on the cofactor support

Fix $0<z<\xi<\lambda\le1$, $0<\alpha<1/2$ and $\lambda\ge4z$. Let $S$ consist of the primes up to $M^z$ and an arbitrary set $\mathcal R_M\subset(M^z,M^\xi]$. Dividing each source element by its full $S$-part leaves either a prime $q\ge M^\lambda$ or a product $p q$ of primes outside $S$, with $p\le q$, $p\ge M^\alpha$, $q\ge M^\lambda$. The same argument gives an exact cover of at most $2|A|$ positions if
$$
\begin{split}
K&=\frac{109}{200z}-\limsup_{M\to\infty}\sum_{r\in\mathcal R_M}\frac1r\max\left(\frac2{\lambda-\log_M r},\frac2{3z}\right),\\
K\lambda&>1,\qquad K(\alpha+\lambda)>1+2\log\frac1{2\alpha}.
\end{split}
$$
For the upper bound on multiples of $r$ use $Z_r=M^{\min(z,0.99(\lambda-\log_M r))}$. When the corresponding lower bound on the sieve parameter $s_0$ is at most $3$, substituting $2/s_0$ gives the first term in the maximum. Otherwise $Z_r=M^z$ and monotonicity of the upper sieve function gives the second. The first strict bound ensures enough capacity for the labeled pool and for a profile with only prime quotients. The second covers the combined demand from both types of elements. This criterion depends on the positions and reciprocal mass of the allowed middle primes.

File `SeparatedCore.lean` checks the rational logarithm bounds from the exponential series, the pool margins and the finite calculation for filling the selection. The analytic inputs are the linear sieve, Mertens' theorem and the prime number theorem.

## 4. Three colors and a third prime starting at $M^{0.264}$

**Strengthening.** For each source element choose one of three prime profiles $S_j$. Each $S_j$ consists of the primes up to $M^{z_j}$ and the primes in range $[M^{a_j},M^{b_j}]$ in the table. If division by the full $S_j$-part gives a prime $q\ge M^{0.34}$ or a product $pq$ of primes $M^{0.33}<p\le q$, $q\ge M^{0.34}$, then $\tau(A,I)\le2|A|$ for any mixture of such elements.

| $j$ | $a_j$ | $b_j$ | $z_j=0.33-a_j$ | Upper bound $u_j$ for the logarithm | Retained fraction $\theta_j$ of color positions |
|---|---:|---:|---:|---:|---:|
| 1 | 0.264 | 0.291 | 0.066 | 0.538 | 0.582 |
| 2 | 0.291 | 0.315 | 0.039 | 0.754 | 0.311 |
| 3 | 0.315 | 0.330 | 0.015 | 0.965 | 0.097 |

In particular, the cover exists if every element has two largest primes $p>M^{0.33}$, $q\ge M^{0.34}$, and its cofactor $a/(pq)$ contains a prime $r\ge M^{0.264}$ or is $M^{0.066}$-smooth. In the first case $r<M^{0.33}$ and $a/(pqr)\le M^{0.33}/r\le M^{z_j}$ for the range containing $r$. In the second case the first prime profile suffices. The remaining factorization is arbitrary subject to either condition.

**Proof.** For each $j$ repeat the calculation of Section 1 with small-prime threshold $z_j$, excluding only the specified middle primes from $[M^{a_j},M^{b_j}]$. Every $v$ in this range satisfies $0.34-v\le 3z_j$, so the upper bound for each exclusion again equals $(2/(0.34-v)+o(1))X/(r\log M)$. An interval of length $X\ge M^{0.34}$ suffices for the lower sieve since $0.34/z_j\ge4$. Define
$$
L_j=0.34\frac{109}{200z_j}-2u_j,
\qquad u_j>\log\frac{b_j(0.34-a_j)}{a_j(0.34-b_j)}.
$$
Before restricting by color, each required pool then contains at least $((x/0.34)L_j-o(1))X/\log X$ positions. Bounds $u_j$ follow from the first six terms of the exponential series. Lean verifies the three rational inequalities $\theta_j L_j>1$.

Color each target position independently with probabilities $0.586,0.315,0.099$. In each prime profile $S_j$ use only color $j$. Every pool has size $\gg M^{0.34}/\log M$, and the number of pools is polynomial in $M$ since a pool is specified by $j,k$ and optionally $p$. By the Chernoff bound there is a coloring for which every pool retains at least fraction $\theta_j$ of its required color. The exact $S_j$-part separates profiles of the same color, and the coloring separates different colors. When a source element qualifies for several colors, assign it one in advance.

A pool marked $p$ retains after the color restriction at least $(1+\delta)X/\log X$, which exceeds $\delta>0$ by $x\ge0.34$ and $\theta_jL_j>1$, and covers its demand. The same estimate covers the whole profile when it has only prime quotients. Otherwise $x\ge0.67$, so the target capacity exceeds $(0.67/0.34)X/\log X$. The number of source elements of a mixed profile is at most $(1+2\log(50/33)+o(1))X/\log X$ by Section 2, where $1+2\log(50/33)<1.9<0.67/0.34$. Then choose the marked positions, fill the profiles and cover the residual factors $q$ as in Section 2. □

## 5. Joint covering with larger leading primes

The strengthening of Section 4 can be combined with a further class in the same $A$. In this joint result require the Section 4 elements to have a cofactor with a prime from $R=[M^{0.264},M^{0.33}]$. The additional class may mix elements with two largest primes $p>M^{0.33}$, $q\ge M^{0.48}$, $pq\ge M^{0.885}$, and elements with one prime $q\ge M^{0.885}$ to be supplied in the final step. In both cases the cofactor is arbitrary. Any mixture of the two classes still satisfies $\tau(A,I)\le 2|A|$.

First restrict the three colors of Section 4 to target positions with a prime divisor in $R$. Each pool used there consists entirely of such positions since its exact $S_j$-part includes the corresponding prime. Thus all the estimates on those pools still apply.

For the new elements the residual $k=a/(pq)$ or $k=a/q$ is at most $M^{0.115}$. Take pools with exact $M^{0.115}$-smooth part $k$ and exclude all primes from $R$. These pools are disjoint both from one another and from the positions used by the three colors. Dividing by $kp$ imposes the same exclusions since the label $p$ exceeds every excluded prime. The quotient interval has length $X$ at least $M^{0.48}$. The lower estimate at the small threshold has factor $0.545/0.115$ at $X/\log M$. Handle the excluded primes by the upper sieve and summation as in Sections 1 and 3 with $\lambda=0.48$. Every $v\in[0.264,0.33]$ satisfies $0.48-v\le3\cdot0.115$, so the amount subtracted is at most $((2/0.48)\log(9/5)+o(1))X/\log M$. By $\log(9/5)<0.6$ the resulting bound is at least $(Kx-o(1))X/\log X$ with $K=0.545/0.115-(2/0.48)\cdot0.6$, and $0.48K>1$. For the full pool $x\ge0.885$, so $Kx>1.9$. The combined demand from both types of elements is at most $(1+2\log(50/33)+o(1))X/\log X<(1.9+o(1))X/\log X$. We obtain positions for every $kp$ and $k$ in disjoint pools, then perform the repair for $q$ once on the whole $A$. □
