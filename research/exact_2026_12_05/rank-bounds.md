# Strict interval covers for sources with few distinct prime divisors

Let $M$ be sufficiently large, let $A\subseteq[2,M]$ be nonempty, and write $n=|A|$ and $\omega(a)$ for the number of distinct prime divisors of $a$. If
$$
\max_{a\in A}\omega(a)\le \tfrac13\log\log M,
$$
then every interval $I$ of $M$ consecutive positive integers admits a set of at most $2n-2$ positions for $n\ge2$ (one position for $n=1$) that dominates $A$ at every prime-power level. Thus the selected product is a multiple of the source product. In particular the same conclusion holds for every fixed bound on $\omega(a)$ once $M$ is sufficiently large for that bound. A negative interval can be reflected. An interval containing zero admits a singleton product cover.

This written argument uses Chen Zhisui’s device of a primary site and a backup for the other factors, and his deferred registration of individual prime powers. The estimates below handle a body consisting of a product of several full prime powers. The balanced-bin product inequality and the numerical entropy margin have Lean proofs. [Balanced products](BalancedBins.lean) · [Entropy margin](HallMargin.lean). [Chen, Section 1](https://github.com/zsc907/Erdos_708_solution/blob/ee6aa1381f356ab527f8626c54e4698ab930e268/paper/erdos-708-paper-arxiv-en.tex) · [Earlier four-prime proof](../alternative_routes_2026_12_04/three-prime-factors.md)

### Counting source types

All logarithms are natural. Put $L=\log M$, $w=\log L$, $c=1/3$, $K=\lfloor cw\rfloor$, $\alpha=49/50$, and $Y=\exp(L^\alpha)$. Let
$$
P=\sum_{p^j\le M,\ j\ge1}p^{-j}=w+O(1),\qquad
R_s=\sum_{j=0}^s P^j/j!.
$$
Here $p$ runs over primes. The estimate for $P$ follows from Mertens’ reciprocal prime estimate and convergence of the higher-power contribution. The reciprocal sum of the integers up to $M$ with precisely $j$ distinct prime divisors is at most $P^j/j!$, by summing over ordered tuples of full powers.

For $X\le M$ and $0\le s\le K$, the number of positive integers up to $X$ having at most $s$ distinct prime divisors is at most
$$
\sqrt X + O\!\left((K+1)X R_s/\log(2X)\right).
$$
When $s\ge1$, an integer larger than $\sqrt X$ in this family has a full prime power at least $X^{1/(2s)}$. Remove its largest full power, fix the cofactor $m$, and use the absolute Chebyshev bound $O(T/\log(2T))$ on the number of prime powers up to $T=X/m$. Sum the resulting bound over cofactors using their reciprocal sum. For $s=0$ only the integer 1 occurs. Since $K<P$ for large $M$, we have $R_s\le(K+1)P^s/s!$ throughout this range.

### Two bins and three parts of the interval

For $n=1$ choose any multiple of that row. Otherwise reserve two rows $a,b$ and at most two sites that dominate them at every prime-power layer. Choose one multiple of each row. If the two sites coincide, the common multiple supplies the larger exponent at every base. Add a different multiple of $\gcd(a,b)$ for the smaller exponents, which exists since $2\gcd(a,b)\le\max(a,b)\le M$ and $a\ne b$. Remove both rows from further matching. [Lean proof](TwoAnchor.lean) For every other row, distribute its full prime powers in decreasing order into two bins, always choosing a bin of smaller current product. Break ties arbitrarily. Write a nonempty bin as $qu$, where $q$ is its largest full power. At the last insertion into this bin, its previous product was no greater than the opposite bin's product. Removing the largest factor from the final bin leaves at most that previous product. Thus $u$ is at most the final opposite product and $qu^2\le a\le M$.

If some bin head $q$ has $M/q<Y$, handle the entire row separately, with $h=a/q\le Y$. There is at most one such head since $Y=o(\sqrt M)$. For the other rows defer singleton bins. A bin with $u>1$ requests a primary site for $qu$ and a backup for $u$.

Partition $I$ into three consecutive parts of lengths $M/3+O(1)$, and exclude the reserved sites from each. Split each of the first two parts into $K+1$ consecutive intervals of lengths $M/(3(K+1))+O(1)$ indexed by the rank $r=\omega(u)$. In the first part match the requests for a common $q$ and $r$ injectively. Different heads at the same rank may share a site. In the second part match *all* backup requests of each rank injectively, across all heads. In the third match the requests for $h$ from the rows set aside. A site is eligible for a specified modulus when each of its prime bases has exactly the exponent specified in the modulus.

### Hall's inequalities for the first two parts

Set $N=M/q$ for a primary matching and $N=M$ for a backup matching. In each case $N\ge Y$ and every body satisfies $u\le\sqrt N$. Fixing $u$ in a primary group leaves an integer $a/(qu)\le N/u$ of rank at most $K-r$ that uniquely determines its row. The same holds for $a/u$ in a backup group, with at most two contributions per row. The preceding count, with $X=N/u\ge\sqrt N$, bounds the demand for each body by
$$
O\!\left((K+1)(N/u)R_{K-r}/\log N\right).
$$

For a nonempty set $U$ of body types write $S=\sum_{u\in U}1/u$ and $Z=\sum_{u\in U}1_{C_u}$ for the sum of their candidate indicators. For a primary site write the target as $quv$ and require $v$ coprime to $qu$. For backup use $uv$ with $v$ coprime to $u$. A modulus on at most $K+1$ bases has relative coprime density at least $1/(K+2)$, since the $i$th distinct prime is at least $i+1$. Inclusion-exclusion has endpoint error $O(2^{K+1})$ per type. This and the loss of at most two reserved sites per type are negligible relative to $\sqrt Y/(K+2)^2$. Thus
$$
\sum_b Z(b)\gg NS/(K+2)^2.
$$

Two types that assign different exponents to a common prime have disjoint lists. Compatible bodies $u,v$ have at most $N/\operatorname{lcm}(u,v)+O(1)$ common sites. For fixed $u$ the sum of $\gcd(u,v)/v$ over compatible $v$ is bounded by
$$
D_r=\sum_{i=0}^r {r\choose i}\frac{P^{r-i}}{(r-i)!}
\le \frac{P^r}{r!}(1+r/P)^r .
$$
Indeed, choose the $i$ common full powers and sum the reciprocals of the others. Since $S\le P^r/r!\le D_r$ and $|U|\le\sqrt N S$, all endpoint errors together are $O(|U|^2)=O(NS D_r)$. The same estimate holds for the sum of the main terms. By Cauchy–Schwarz the candidate union therefore has size $\gg NS/((K+2)^4D_r)$.

To compare with demand, set $x=r/w$ and $H(t)=t\log(e/t)$, with $H(0)=0$. The factorial bounds give, uniformly in $r$,
$$
\log(D_rR_{K-r})/w
\le H(x)+H(c-x)+x\log(1+x)+o(1).
$$
The second derivative of $H(x)+H(c-x)$ is at most $-4/c$, and its derivative at $c/2$ vanishes. Using $x\log(1+x)\le x^2$ bounds the right-hand side before its error by
$$
c\log(2e/c)-2(x-c/2)^2/c+x^2
\le c\log(2e/c)+\frac{c^2}{2(2-c)}.
$$
At $c=1/3$ this is $(1+\log 6)/3+1/30<29/30<\alpha$. For example, the exponential series through degree seven gives $\exp(9/5)>6$. The polynomial factor $(K+2)^5$ costs $o(w)$ in the logarithm, while $\log N\ge L^\alpha$. Consequently every nonempty set of types has enough candidate sites to pay its total demand. This proves Hall’s condition for arbitrary subsets of individual requests, whose demand cannot exceed the total for their represented types.

### Matching the small cofactors of the large heads

In the third part a fixed $h\le Y$ has demand $O(M/(hL))$, since its remaining factor is a single prime power at most $M/h$ and $Y=M^{o(1)}$. Require exact powers for the prime bases dividing $h$. For a family of types with reciprocal sum $S$, the same inclusion-exclusion gives $\sum Z\gg MS/(K+2)$. For a fixed $h$, the compatible overlap sum is at most $2^K R_K$, by choosing the shared powers and summing over the other powers of rank at most $K$. Since $S\le R_K$, the endpoint errors satisfy $|U|^2\le Y^2 S^2\le MSR_K$. The union thus has size $\gg MS/((K+2)^2 2^K R_K)$. Its logarithmic loss satisfies
$$
\frac{\log((K+2)^2 2^K R_K)}w\le c\log(2e/c)+o(1)<14/15+o(1).
$$
This proves Hall for the third part, including $h=1$ if needed.

### Assigning credits and counting the selected positions

At a shared primary site, retain all heads and the body of the smallest head. Distinct heads use distinct prime bases there by exactness and injectivity for each head. Every full power in the retained body is strictly below that smallest head, so its prime bases are also disjoint from those of the retained heads. Send the other bodies to their assigned backup sites in the second part. A site with $t$ primary requests uses at most $1+(t-1)=t$ positions in all. A row in the third part registers $h$ there and defers $q$.

For a prime $p$, let $m_p$ count the requests still deferred for that prime. At every level $p^j$ the current deficit is at most $m_p$ because all registered requests were credited at distinct sites for that base. The whole interval supplies at least $\lfloor M/p^j\rfloor$ multiples. Add up to $m_p$ unused sites in decreasing order of their $p$-adic valuation. This repairs every deficit at $p$ simultaneously. Repeat for each base. The two reserved sites supply all layers of their two rows. Every remaining row costs at most two sites, giving $2+2(n-2)=2n-2$.
