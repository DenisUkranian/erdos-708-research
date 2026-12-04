# A power saving in the quadratic regime of the Erdős–Surányi problem

**Theorem.** Let $A\subseteq\{2,\ldots,M\}$, $|A|=n$, and let $I$ be an arbitrary interval of $M$ consecutive integers. Write $\tau(A,I)$ for the least cardinality of $B\subseteq I$ such that $\prod_{a\in A} a$ divides $\prod_{b\in B} b$. For all sufficiently large $n$,
$$
 M\ge (n-10^{-4}n^{1/4})^2\quad\Longrightarrow\quad \tau(A,I)\le2n-0.001n^{1/4}.
$$
For $M\ge 4n^2$ the exponent of the saving can be increased:
$$
 \tau(A,I)\le 2n-0.010n^{1/3}.
$$
If $M\ge n^2$ or $M\sim n^2$, write $j=(n-\lfloor\sqrt M\rfloor)_+$. The sharper estimate is
$$
 \tau(A,I)\le 2n-0.0019n^{1/4}+4j+3.
$$
In particular, for $M=n^2$ this gives a power saving over $2n$.

Theorem 2 of Qingzhen Hu's preprint *Partial Progress Toward the Asymptotic 2n Upper Bound for Erdős Problem #708* (27 November 2026) states $2n+3$ for $M\ge n^2$ and $2n$ for $M\ge(n+3)^2$. We use Hu's decomposition into three classes and his bound for the union of progressions. We extract a large subset with a cheap cover, prove that the matching survives removal of occupied positions, and account for the residual deficit. The argument below applies directly to arbitrarily large $M$. [Hu's preprint](https://aixiv.science/pdf/aixiv.261127.000002v1.0.pdf)

When $0\in I$ take $0$. By reflection we may assume $I$ is positive. For every prime $p$,
$$
 \nu_p\!\left(\prod_{b\in I}b\right)\ge\sum_{e\ge1}\left\lfloor\frac{M}{p^e}\right\rfloor=\nu_p(M!).
$$
Since the elements of $A$ are distinct, $\prod_{a\in A}a\mid M!$. In particular, if one unit of $p$-adic valuation is missing from a partial cover, $I$ contains an unused multiple of $p$.

## 1. Extracting and covering a subset

Let $M\ge r^2$ with $r$ sufficiently large. Given a set $A_0\subseteq[1,M]$ of $r$ elements, put
$$
 k=\lfloor r^{1/4}/10\rfloor,\qquad P=M^{1/5},\qquad H=\lfloor M/(2k)\rfloor,\qquad s=\lceil0.49k\rceil.
$$
We show that the product of a subset of $k$ elements of $A_0$ can be covered by $F\subseteq I$ of size at most $k+s$.

Choose distinct $a_j\in A_0$ successively subject to
$$
 \gcd(a_j,\operatorname{lcm}(a_1,\ldots,a_{j-1}))\le M/k,
$$
taking the lcm of an empty set to be one. If $k$ numbers can be chosen, assign each to any multiple in $I$. Each representative covers the lcm of those assigned to it. The product of the assigned numbers divided by their lcm is the product of the gcd of each number after the first with the lcm of its predecessors in that group. These factors are at most $M/k$. Assign each to a fresh multiple in $I$. Each has at least $k$ candidates and the total number of representatives and extra factors is $k$.

If the selection stops early, let $N$ be the current lcm. Each unchosen $a$ satisfies $a/\gcd(a,N)<k<P$, so all its prime factors exceeding $P$ divide $N$. A source has at most four such factors counted with multiplicity, since five primes exceeding $P$ have product exceeding $M$. All belong to a fixed set of at most $4k$ primes. Label each unchosen $a$ by $d(a)$, the product of all its prime factors exceeding $P$ if there are at most three, or of any three otherwise. Keep multiplicities. There are at most $(4k+1)^3\le(5k)^3$ labels by using ordered triples padded with ones. For large $r$, $r-k\ge 2k(5k)^3$. Thus at least $2k$ distinct unchosen numbers have the same label $d$, so $d\le H$. Unique factorization determines the number of primes in $d$.

Take $k$ of these numbers. If $d$ has three large prime factors, consider two cases. If $d\ge M^{0.72}$, every $a/d\le M^{0.28}$. Take $k$ tasks of value $d$ and combine the remainders $a/d$ in triples, giving at most $\lceil k/3\rceil$ additional tasks of value at most $M^{0.84}$. If $d<M^{0.72}$, take its smallest prime factor $p$. Then $M^{0.20}<p<M^{0.24}$. Use $k$ main tasks of value $a/p<M^{0.80}$ and group the remaining copies of $p$ in triples, giving at most $\lceil k/3\rceil$ tasks of value at most $p^3<M^{0.72}$. In both cases all tasks are at most $H$ because $k\le M^{1/8}/10$.

If the common label contains fewer than three large prime factors, every prime factor of $a/d$ is at most $P$. For each selected number start with $d$ and multiply by the remaining primes in any order until the next multiplication would exceed $H$. This gives a factor $q\le H$. If any primes remain, $q>H/P$, so the remainder is less than $MP/H$. Use all $k$ values of $q$ as separate tasks. Group all remaining primes into products of at most $H$. Each completed product except the last exceeds $H/P$. Hence the number of additional tasks is at most
$$
 1+k\frac{\log(MP/H)}{\log(H/P)}
 \le\left(\frac{13}{27}+o(1)\right)k\le s.
$$
Here $\log k/\log M\le1/8$ and $\log H/\log M\ge7/8-o(1)$ uniformly for $M\ge r^2$. Each of the at most $k+s$ tasks has at least $2k$ multiples in $I$, so they can use distinct positions. This proves the assertion about $F$.

## 2. Factorizations and multiples of large divisors

Set $r=\min(n,\lfloor\sqrt M\rfloor)$ and $Y=M/r\ge r$. Take any $r$ sources. Cover $k$ of them as in Section 1. Divide the other $r-k$ into three classes.

1. Numbers having a prime divisor $p>Y$. This prime is unique and occurs once. Its cofactor is less than $r$.
2. Numbers without such a prime admitting $uv$ with $u,v\le Y$. Fix one such pair per number, and let $m$ count these sources.
3. For each remaining $a$ take its smallest divisor $d>r$. It exists, since $a\le Y$ would admit $1\cdot a$. Every prime divisor of $a$ is at most $r$: a prime divisor $x$ satisfying $r<x\le Y$ would give the feasible pair $(x,a/x)$ since $a/x<M/r=Y$. For the same reason $d>Y$, and $d$ is composite.

We prove $d\le M^{2/3}$. Starting with the prime factors of $a$, merge two factors whenever their product is at most $M^{2/3}$. At most two factors remain, since otherwise the product of three pair products would exceed $M^2$. Some remaining divisor exceeds $Y$, which gives the bound.

Let $p$ be the smallest prime factor of $d$, let $u=d/p\le r$ be its largest proper divisor, and put $a=dc$. We have $c<r$ and $pc>Y$, since otherwise $u\cdot(pc)$ is a class-two factorization. Since $pc\mid a$ and $pc>r$, minimality of $d$ gives $c\ge u$. The multiplicity of $d$ satisfies
$$
 m_d\le q_d-u+1,\qquad q_d=\lfloor M/d\rfloor.
$$
Indeed $c\in [u,q_d]$, and the sources are distinct.

We show that all occurrences can use distinct multiples outside $F$. Put $K=k+s$. Let $N_d$ count the available multiples of $d$ and $N_{de}$ the available common multiples. Uniformly $N_d\ge q_d-K=(1-o(1))M/d$ because $q_d\gg M^{1/3}$. For $e\ne d$ the two divisors are incomparable under divisibility: all proper divisors of either are at most $r$. Hence $\gcd(d,e)\le u$ and $N_{de}\le Mu/(de)+1$. If
$$
 E_d=\sum_{e\ne d}\frac{m_eN_{de}}{N_dN_e}
$$
then we obtain, using $e\le M^{2/3}$,
$$
 E_d\le (1+o(1))(r-m_d)\frac uM\left(1+\frac{p}{M^{1/3}}\right).
$$
Also $1-m_d/N_d\ge (u-1-K)/(q_d-K)>0$ because $u\ge\sqrt d>\sqrt r$ and $K=o(\sqrt r)$. If $E_d+m_d/N_d\ge1$ held along a growing sequence, dividing by this margin and using $q_d\le M/d$ would give
$$
 1\le(1+o(1))\left(\frac{r-m_d}{d}+\frac{r}{uM^{1/3}}\right).
$$
The second term is at most $r^{-1/6}$ because $u>\sqrt r$ and $M\ge r^2$. Moreover $d>Y\ge r$. Thus $d/r\to1$, $m_d/r\to0$ and $M/r^2\to1$. But then $N_d\sim r$, $u\le d/2$, $p\le\sqrt d$, and the original bound gives $E_d\le1/2+o(1)$. This contradiction proves $E_d+m_d/N_d<1$.

For a nonempty family $T$ of such divisors define on $I\setminus F$
$$
 f(v)=\sum_{d\in T}\frac{m_d}{N_d}\mathbf1_{d\mid v}.
$$
We have $\sum f=\sum_{d\in T}m_d$, and expanding the square gives $\sum f^2\le\sum_{d\in T}m_d(m_d/N_d+E_d)<\sum_{d\in T}m_d$. Cauchy–Schwarz makes the support larger than $\sum_{d\in T}m_d$. Hall's theorem gives distinct representatives for the full family with multiplicities.

Assign the class-one primes $p>Y$. If the $k$ sources already covered contain $p$ with multiplicity $t_p$, mark at most $t_p$ positions in $F$ carrying the required $t_p$ valuation units. In $I$ there are at least as many multiples of $p$ as there are sources in $A_0$ divisible by $p$. Therefore assign the remaining occurrences of each $p$ to distinct unmarked multiples. Different primes may use the same position. The class-three divisors are coprime to these $p$. We have now covered $k$ entire sources and one distinguished divisor for every class-one and class-three source. The occupied positions total $R\le r-m+s$.

## 3. Residual factors and the matching deficit

There are at most $r-k+m$ tasks left, two for each class-two source and one cofactor for each class-one or class-three source. Factors at most $Y/2$ have at least $2r$ multiples and can be assigned greedily later. Consider only $v$ with $Y/2<v\le Y$. For $v$ in this interval let $t_v$ count the cofactors of value $v$ from classes one and three. If $t_v>0$, their $t_v$ distinguished divisors are distinct and satisfy $Y<d\le M/v$, giving $\lfloor M/v\rfloor\ge\lfloor Y\rfloor+t_v\ge r+t_v$. The last estimate also holds for $t_v=0$. Write $C_v$ for all multiples of $v$ in $I$.

For one or two distinct values $S$ the number of class-two tasks is at most $m+3$. Each source contributes at most one, except when both factors lie in $S$, giving at most three distinct products. For a single value, this and $R\le r-m+s$ give Hall's condition after adding $s+3$ common dummy positions. For two values $x<y$ we have $\operatorname{lcm}(x,y)>3Y/2$: if $x/y=i/j$ in lowest terms, then $i\ge2$. If $i=2$ then $j=3$ and $y>3Y/4$. Therefore
$$
 |C_x\cup C_y|\ge 2r+t_x+t_y-2r/3-1.
$$
This suffices after deleting $R$ occupied positions for large $r$, since $s=o(r)$.

For any three values $x<y<z$ Hu's Lemma 2.2 gives
$$
 |C_x\cup C_y\cup C_z|\ge(2+1/9)r-6.
$$
Here is the calculation. Without a pair of ratio $2/3$, each pair lcm is at least three times the larger number. Inclusion–exclusion through pairs gives density at least $1/x+2/(3y)+1/(3z)$, with total error at most six in the count on $I$. If $x\le0.9Y$ the density is at least $19/(9Y)$. Otherwise all ratios exceed $0.9$, all lcms are at least ten times the larger number and the density is at least $2.7/Y$. At most one exceptional pair $v/w=2/3$ is possible since $(2/3)^2<1/2$. The additional pair-intersection loss is $1/(6w)$, while the gain in the indicated sum from $v<w$ is at least $(2/3)(1/v-1/w)=1/(3w)$ because $v$ is not the largest of the three. This yields at least $2/Y+1/(6w)>19/(9Y)$.

Thus with three or more values the union contains at least $2r$ positions before deleting occupied ones. This suffices since the occupied positions plus all outstanding tasks total at most $2r-k+s<2r$. Hall's theorem with $s+3$ common dummy positions assigns all but $h\le s+3$ long tasks. Assign the short tasks successively to free positions. At most $2r-k+s-h$ positions have been used.

Each of the $h$ missing factors $v\le Y$ splits into at most two factors each either at most $H_1=\lfloor Y/3\rfloor$ or prime. A prime above $H_1$ has cofactor at most two. Otherwise keep merging factors up to $H_1$. Three remaining factors with pair products exceeding $H_1$ would contradict $H_1^{3/2}>Y$. Assign small factors to free positions from at least $3r$ candidates each. Supply the missing large-prime valuation units using the $M!$ bound at the start. Repairs cost at most $2h$. For $r$ sources the total cost is at most
$$
 2r-k+s+h\le 2r-k+2s+3.
$$

## 4. Restoring the other sources

When $M\ge n^2$ we have $r=n$ and there are no sources to restore. Otherwise $M<n^2$ and $M\sim n^2$. There are $j=n-r=o(n)$ sources left. Put $H_2=\lfloor M/(3n)\rfloor\asymp n$. Each has at most two primes above $H_2$. Group its other factors into at most four products of size at most $H_2$, because five final parts with pair products above $H_2$ would have product above $H_2^{5/2}>M$. The small factors may use fresh positions, since each has at least $3n$ candidates and at most $2r+O(k+j)<3n$ positions are used. Then supply the missing large-prime valuation units. This costs at most $6j$ extra positions. We obtain
$$
 \tau(A,I)\le 2n-k+2s+4j+3.
$$
Here $k\sim n^{1/4}/10$ and $k-2s\ge0.02k-2$, proving the quantitative bound. For $M\ge(n-10^{-4}n^{1/4})^2$ we have $j\le10^{-4}n^{1/4}+1$, so the saving for large $n$ is at least $0.001n^{1/4}$.

## 5. A cube-root saving for $M\ge4n^2$

**Theorem.** For all sufficiently large $n$, uniformly for $M\ge4n^2$,
$$
 \tau(A,I)\le 2n-0.010n^{1/3}.
$$

Put $k=\lfloor n^{1/3}/10\rfloor$, $P=M^{3/10}$ and $H=\lfloor M/(2k)\rfloor$. Cover $k$ sources with $k+s$ positions, where $s=\lceil0.89k\rceil$. Begin with the greedy gcd selection from Section 1. If it succeeds, $k$ positions suffice. If it stops, all prime factors of the unchosen numbers above $P$ divide the existing lcm. There are at most $3k$ of them since $P^4>M$. Give each unchosen $a$ a label $d$ as follows. Use $d=1$ if there are no large prime factors, the sole large factor if there is exactly one with multiplicity, and use as $d$ the product of any two otherwise, respecting multiplicity. The number of labels is at most $(3k+1)^2$. Since $n-k\ge2k(3k+1)^2$, at least $2k$ distinct sources have the same label $d$ and it is therefore at most $H$. Select $k$ such numbers. Unique factorization determines which case the common label represents.

If $d$ is composite, then $d>P^2=M^{3/5}$. The remainder for each chosen $a$ is $a/d<M^{2/5}$. Use $k$ tasks of value $d$ and pair the remainders into $\lceil k/2\rceil$ tasks. All have value at most $H$ since $M^{4/5}\le H$ for $k\le M^{1/6}/10$ and large $M$.

In the other two cases all remaining prime factors are at most $P$. As in Section 1, begin each first product at $d$ and fill up to $H$, then group the remaining primes. Alongside the $k$ main tasks at most the following number of additional tasks is needed:
$$
 1+k\frac{\log(MP/H)}{\log(H/P)}
 \le \left(\frac{3/10+1/6}{1-3/10-1/6}+o(1)\right)k
 = (7/8+o(1))k\le s.
$$
Here $\log k/\log M\le1/6$. In both cases each of at most $k+s$ tasks has at least $2k$ multiples. Assign distinct positions $F$.

For the other $n-k$ numbers apply the decomposition of Section 2 with $R_0=2n$ in place of $r$ and $Y=M/R_0$. Since $M\ge4n^2$ we have $Y\ge R_0$. The matching proof for composite divisors uses only the bound $R_0$ on the number of sources and $|F|=O(n^{1/3})=o(\sqrt{R_0})$. In particular $q_d\gg M^{1/3}$ and $u>\sqrt{R_0}$ still give all required estimates after deleting $F$. Reserve valuation units at $F$ and assign the large class-one primes as before.

If $m$ remaining sources belong to class two, there are at most $k+s+(n-k-m)=n-m+s$ occupied positions. Of the at most $n-k+m$ remaining tasks each has value at most $Y=M/(2n)$ and therefore at least $2n$ multiples. Successively assign them all to unused positions since the total cost is at most $2n-k+s<2n$. For sufficiently large $n$ we have $k-s\ge0.010n^{1/3}$, proving the theorem.
