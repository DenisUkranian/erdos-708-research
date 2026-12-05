# Exact covers when every source prime factor is large

Let $A\subseteq[2,M]$, $n=|A|\ge2$, and $I$ be any interval of $M$ consecutive positive integers. There is an absolute $\delta>0$ such that, for all sufficiently large $M$, if every prime divisor of every $a\in A$ exceeds
$$
Y=\exp\big((\log M)^{1-\delta}\big),
$$
then there is a layerwise cover using at most $2n-2$ positions. At each prime-power level this cover contains at least as many multiples as $A$. The ambient $M$ need only be an upper bound for the source elements.

We use Chen Zhisui's primary and backup registration with an integral matching in each pool. All implied constants below are absolute unless dependence on the one fixed constant $K$ is indicated. Write $L=\log M$, $w=\log L$, and
$$
 T=\sum_{p>Y,\ j\ge 1,\ p^j\le M}p^{-j}=\delta w+o(1).
$$
This follows from Mertens' reciprocal prime estimate and the vanishing sum of reciprocals of powers with exponent at least two and base above $Y$. The inequalities $k\le L^\delta$ for the number $k$ of distinct full powers in a row, $Y\gg L^C$ for every fixed $C$, and $\log Y=L^{1-\delta}$ will be used below. [Chen's Section 1](https://github.com/zsc907/Erdos_708_solution/blob/ee6aa1381f356ab527f8626c54e4698ab930e268/paper/erdos-708-paper-arxiv-en.tex#L41-L61)

## Registration and reservation

Reserve a two-site layerwise cover of any two distinct rows and remove those rows from the matching problem. Separate multiples suffice when available. Otherwise a common multiple supplies the larger power at each prime, and a second multiple of the gcd supplies the smaller powers. There are at least two such gcd multiples since the larger of the two rows is at least twice their gcd.

Partition $I$ into four consecutive parts of lengths $M/4+O(1)$. Use one primary part and one backup part for each of the two rank ranges below. Delete the two reserved sites from all parts where they occur. In a bin of full powers, defer a singleton and leave an empty bin unused. If a bin has at least two full powers, write its product as $qu$ where the head $q$ is its largest power and the body $u$ is the product of the rest. Its primary candidates have exactly the specified exponents of $qu$. Its backup candidates have exactly the specified exponents of $u$. Primary requests match injectively within each head, and backup requests match injectively across all heads. At a shared primary site keep all the heads and the body of the smallest head. All kept powers have different bases. Equality of two base exponents would force equality of their power values by exactness, and every kept body power is strictly smaller than the smallest head. Put the remaining bodies at their distinct backup sites. This costs at most one position per bin. At the end, each deferred full power costs at most one additional position. For any prime $p$, adding up to the number of remaining $p$-requests many unused positions with highest $p$-valuation suffices simultaneously for all levels. This follows from the full interval having at least $\lfloor M/p^j\rfloor$ multiples at every level $p^j$.

## Rows with more than $K(T+1)$ full powers

Choose $K$ as a sufficiently large absolute constant. For every row in this range choose a uniform balanced partition of its $k$ full powers into bins of sizes $\lfloor k/2\rfloor$ and $\lceil k/2\rceil$, conditioned on the two largest powers belonging to different bins. Choose these partitions independently by row. Their conditioning event has probability bounded below by a fixed constant. The probability of any specified bin is at most $O((1+k)2^{-k})$ since the central binomial coefficient is at least $2^k/(k+1)$.

For a fixed ticket type with specified modulus $d$ and quotient length $N=M/d$, use $d=qu$ for the primary and $d=u$ for the backup. Every contributing row has at least $s=\lfloor k/2\rfloor-1$ distinct prime bases in its quotient by $d$. Its missing head, if any, has at most $k$ choices. A fixed body size determines at most three possible $k$. For each compatible $k$, the number of possible quotients is at most
$$
  N\sum_{Y<p_1<\cdots<p_s\le M}\frac1{p_1\cdots p_s}\le N T^s/s!.
$$
Indeed each quotient with at least $s$ bases is counted by at least one $s$-fold squarefree divisor. So the expected demand contributed by this $k$ is at most $O(N(1+k)^2 2^{-k}(eT/s)^s)$.

Only ticket types which can arise from some allowed partition are used below. Their quotients satisfy $N\ge Y^{\lfloor k/2\rfloor}$ because they contain the opposite bin. Every body base is at most $N$ because the opposite bin contains a head at least as large as that body power. In a given high-rank part, writing a candidate as $x=dv$ yields an interval of quotients of length $N/4+O(1)$. Excluding all shared bases of $d$ and $v$ costs at most $k(N/(4Y)+O(1))=o(N)$, so after reserved sites the pool still has $\gg N$ exact candidates. For every $p>Y$ up to $N$ dividing $v$, use the upper bound $N/(4p)+O(1)$, where for a consecutive quotient segment the endpoint error has absolute value bounded independently of the interval. Summing before imposing the exactness restrictions gives $O(N(T+1))$, and the conditional mean of the number of such extra bases in $v$ is $O(T+1)$.

At a candidate independently select each base greater than $Y$ occurring in $x$ with probability $1/2$, excluding the fixed head base in a primary pool, and order by base. For any body of rank $r$, assign the probability that its bases are the first $r$ selected bases, multiplied by $1/(r(r+1))$. The exponents are forced by exactness. For a fixed body size, these events are disjoint across types in the pool, and $\sum_{r\ge1}1/(r(r+1))=1$, so the total weight of any site is at most one. On an exact candidate the probability is at least $2^{-r-E}$ if $E$ is the number of extra bases in the quotient up to $N$. Only bases up to the largest specified body base can block the event. Jensen's inequality therefore gives a total type weight of at least
$$
   c N(1+r)^{-2} 2^{-r}\exp[-C(T+1)]
$$
with absolute $c,C>0$. This takes account of both reserved sites. Since $r=k/2+O(1)$ and $s=k/2+O(1)$, choosing a sufficiently large fixed $K$ makes this weight more than four times the total expected demand for every type. The smallest such lower bound grows faster than $\log M$ since $N\ge Y^{\lfloor k/2\rfloor}$, $k>K(T+1)$, and $Y$ exceeds every power of $\log M$. There are polynomially many types because $d$, the possible heads and ranks are bounded by $M$. Chernoff's bound for the independent row choices implies that one partition outcome has demand at most the available weight at every type. Each row contributes at most two to one type, so scalar contributions can be divided by two before using the bound. Scale the fractional weights to equal the integral demand of each type. For every set of requests the weight bound of one at each site gives Hall's inequality. Use the resulting primary and backup matchings.

## Rows with at most $K(T+1)$ full powers

Set $J=\lceil K(T+1)\rceil$. Split each low-rank interval part into $J$ consecutive subintervals of lengths $M/(4J)+O(1)$ indexed by body rank. For each row greedily distribute its descending full powers between two bins, at each step taking a bin of smaller current product. With $qu$ the product of a nonsingleton bin, the final opposite bin has product at least $u$. At the last insertion in the bin $qu$ its earlier product did not exceed the opposite product. Its earlier product is at least $u$ because the inserted power is no larger than $q$. Thus $qu^2\le a\le M$.

For a primary group with fixed head $q$ use $N=M/q$, and for a backup group use $N=M$. For either group the body obeys $u\le\sqrt N$ and contains at least one prime base greater than $Y$, so $N\ge Y^2$. A row with fixed primary type $qu$ has nontrivial quotient by $qu$ because the opposite bin is nonempty. A row with fixed backup type $u$ has a nontrivial quotient by $u$ because it retains at least its head. The number of distinct $Y$-rough integers $1<v\le X$ is bounded above by
$$
  O\big(X\exp(T)/\log Y\big).
$$
To see this remove the largest full prime power, fixing the cofactor $b$. Only $X/b\ge Y$ can contribute, and the number of prime powers up to $X/b$ is $O((X/b)/\log(X/b))$ by the Chebyshev bound and the elementary higher-power count. The sum of $1/b$ over $Y$-rough cofactors up to $M$ is at most $\prod_{Y<p\le M}(1+\sum_{j:p^j\le M}p^{-j})\le e^T$. Apply this to $X=N/u$. For each type the request count is at most $O(Ne^T/(u\log Y))$, allowing up to two copies per row for backup.

Fix the body rank $r$ and a nonempty set of body types $U$. Write $S=\sum_{u\in U}1/u$ and $Z=\sum_{u\in U}1_{C_u}$ for the sum of candidate indicators. There are $\gg N/(Ju)$ candidates of type $u$, since the quotient length is $N/(4Ju)+O(1)$, with at most $r+1\le J+1$ bases to exclude for exactness and two reserved sites to remove. The minimum raw quotient length is $\gg Y/J$, and each excluded base is above $Y$, so the relative loss tends uniformly to zero. It follows that $\sum Z\gg NS/J$.

Distinct body types specifying different powers of the same base have disjoint exact candidate sets. A compatible pair has overlap at most $N/\operatorname{lcm}(u,v)+1$. For any fixed $u$, the sum of $\gcd(u,v)/v$ over compatible $v$ is at most
$$
 D_r=\sum_{i=0}^r \binom ri \frac{T^{r-i}}{(r-i)!}\le 2^r e^T,
$$
by choosing shared powers and summing the reciprocals of the remaining powers. Also $S\le T^r/r!\le D_r$, and $|U|\le\sqrt{N}S$. Consequently $\sum Z^2=O(NSD_r)$, including the $O(|U|^2)$ endpoint terms. The union is at least $cNS/(J^2D_r)$ by Cauchy--Schwarz. This pays the total demand $O(NSe^T/\log Y)$ for all $U$ provided that
$$
       J^2 \exp(2T)\,2^J=o(\log Y).
$$
Choose $\delta>0$ so small that $(2+K\log2)\delta<1-\delta$. This gives the displayed relation from $T=\delta w+o(1)$ and $J=K\delta w+O(1)$. Since every subset of individual requests has demand no greater than that of its represented types, Hall provides all the matchings.

Finally apply the registration and prime-wise completion above. Two reserved rows use two sites and each other row uses at most two. This proves the announced bound. For $n=1$ choose a multiple of its sole row. If the interval contains zero choose that site as a product cover, and if it is wholly negative apply reflection.

## A fixed small part and extension to more rows

The same upper bound holds if the entire product of prime powers with base at most $Y$ is the same number $h$ for every source row. Choose $N=\lfloor M/h\rfloor$ consecutive quotient positions from the multiples of $h$ in $I$, and divide the source rows by $h$. The quotients are distinct elements of $[1,N]$ with all prime factors above $Y$, including at most one quotient equal to one. For $n\ge2$ at least one is greater than $Y$, so $N$ is sufficiently large as $M$ grows. The rough theorem applies because its cutoff is increasing and $N\le M$. Discarding a quotient equal to one is harmless. A singleton of quotients above one is covered by one multiple. Add arbitrary quotient positions until at least $n$ have been selected, which is possible because the quotient interval has length $N\ge n$. Their original positions cover every layer of each prime dividing $h$ in addition to all quotient layers. The number selected is at most $2n-2$ since $n\ge2$.

If only a subset $H\subseteq A$ of at least two rows has this property, its layerwise cover can also be extended to all rows at an additional cost of at most $\sum_{a\notin H}\omega(a)$. Indeed defer each full power of every added row and apply the highest-valuation completion. If the remaining rows average at most two distinct prime factors, the resulting cover still uses at most $2n-2$ positions.
