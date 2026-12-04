# Exact covering at and below the quadratic threshold

**Theorem.** There is an absolute $N$ such that if $|A|=n\ge N$, $A\subseteq[2,M]$ and $M\ge n(n-1)$, then every interval $I$ of $M$ consecutive positive integers has a subset $B$ with
$$
 |B|\le 2n-1,\qquad \prod_{a\in A}a\mid \prod_{b\in B}b.
$$

Qingzhen Hu's [Section 2](https://aixiv.science/pdf/aixiv.261127.000002v1.0.pdf) gives the divisor decomposition and weighted Hall argument below, with $2n+3$ at $M\ge n^2$ and the exact $2n$ at $M\ge(n+3)^2$. We strengthen the multiple-union bounds and clear the final singleton deficits by prescribing at most four sites before the initial matching. This gives the stronger bound $2n-1$ from $M\ge n(n-1)$.

## Decomposition

Write $Y=M/n\ge n-1$ and $D=M^{2/3}$. Give each row with a prime factor $p>Y$ the decomposition $pc$. Here $c<n$, and $p$ is unique and occurs to exponent one: if $M\ge n^2$, then $Y\ge\sqrt M$, and if $M<n^2$, then $p\ge n>\sqrt M$. Call any remaining row *ordinary* if it admits a factorization $uv$ with $u,v\le Y$, and fix one such pair per ordinary row. Let $m$ be the number of ordinary rows.

Every remaining row has all prime factors at most $\min(n,Y)$. Indeed, a prime $p\in(n,Y]$ would give an ordinary decomposition $p(a/p)$. Choose its smallest divisor $d>Y$ and write the row as $dc$. Then $d\le D$ and $c<n$. To see the upper bound, merge any two prime-factor blocks whose product is at most $D$. If three blocks remain, each pair product exceeds $D$, so the product of the three exceeds $D^{3/2}=M$, which is impossible. A final block must exceed $Y$ since the row has no ordinary decomposition. The smallest divisor $d>Y$ is at most that block. All proper divisors of $d$ are at most $Y$.

For such a divisor $d$, let $p$ be its smallest prime factor, let $u=d/p$, and let $m_d$ be the number of rows using $d$. Then $u\ge\sqrt d$. Every cofactor $c$ of a row using $d$ satisfies $c\ge u$. Otherwise $pc<pu=d$, and $pc$ must exceed $Y$ since $a=u(pc)$ and $u\le Y$. This contradicts the choice of $d$. Writing $q_d=\lfloor M/d\rfloor$, distinct rows give
$$
 m_d\le q_d-u+1. \tag{1}
$$

## Prescribing a few sites

Put $b=\lfloor Y
floor$. For each long label $x$ with $Y/2<x\le Y$, let $s_x$ count the cofactors of value $x$ from the nonordinary rows, and let $q_x=\lfloor M/x
floor$. Always $q_x\ge n$. The $s_x$ corresponding first factors are distinct integers in $[b+1,q_x]$, so $q_x\ge b+s_x$ when $s_x>0$. Call a label tight if $q_x<n+s_x$. This is possible only for $M<n^2$, where $b=n-1$, and then $q_x=n-1+s_x$. In particular all first factors in $[n,q_x]$ occur opposite a tight label $x$.

We first reserve a multiple of one complete source row. This row will require only one position.

- If a long label $x$ occurs more than $m$ times in the ordinary factors, it occurs $m+1$ times. The unique double occurrence is the row $x^2$, and every other ordinary row uses $x$ once. Reserve a multiple of $x^2$ and delete both of its ordinary requests.
- If no long label occurs more than $m$ times and there is a nonordinary row, reserve a multiple of any such row. Delete both of its requests. If its cofactor is tight, this label needs no further special treatment: the available bank size is short by at most one and its cofactor demand has decreased by one.
- If all rows are ordinary and no long label occurs more than $n$ times, at most one long label occurs exactly $n$ times. Two such labels would account for all $2n$ factors, yielding at most three distinct row products. Choose any ordinary row containing that label if it exists, and any ordinary row otherwise. Delete both requests of the chosen row and reserve a multiple of that row.

For each tight label still requiring special treatment, we prescribe at least one first-factor site outside its multiples.

- When at least two such labels exist, there are at least two unassigned first-factor requests of value $n$, since each label has a distinct source row with that first factor. Prescribe two consecutive multiples of $n$ for two of those requests. Their difference is $n$, so for every such $x\nmid n$ at least one prescribed site is outside its multiples. If just one such label exists and it does not divide $n$, prescribe a single multiple of $n$ outside its multiples. The at least $n-1$ consecutive multiples of $n$ in $I$ leave an available consecutive pair even after excluding the site reserved for the complete row.
- For a tight $x$ dividing $n$, necessarily $x=n/2$ since $(n-1)/2<x<n$. In this case $q_x\ge 2n-2$ and the first factor $n+1$ also occurs opposite $x$. Prescribe one multiple of $n+1$ outside the multiples of $x$. Since $x\nmid(n+1)$ for large $n$, in each consecutive pair of multiples of $n+1$ at least one is outside its multiples. There are at least $n-2$ multiples of $n+1$ in $I$, so we can avoid the at most three sites already reserved.

## Matching the first factors

The unassigned composite first factors can be matched while avoiding all prescribed sites. For a fixed bound $r=4$ on the number of excluded sites, let $C_d$ be the remaining multiples of $d$ in $I$, let $N_d=|C_d|$, and put $N_{de}=|C_d\cap C_e|$ for $e\ne d$. Then $N_d\ge q_d-r\ge M/d-(r+1)$. The divisors $d,e$ do not divide each other because they exceed $Y$ and their proper divisors are at most $Y$. In this step, $m_d$ counts only the unassigned requests, so (1) still holds. Also $\gcd(d,e)\le u$, and
$$
 N_{de}\le M u/(de)+1.
$$
Uniformly over active $d$ and $e$, this gives
$$
 \frac{N_{de}}{N_dN_e}
 \le (1-(r+1)M^{-1/3})^{-2}\,\frac uM
       \left(1+\frac{p}{M^{1/3}}\right). \tag{2}
$$
Here $de/(Mu)=pe/M\le p/M^{1/3}$. Also $q_d\ge u\ge\sqrt n$ on each active divisor. By (1),
$$
 1-\frac{m_d}{N_d}\ge\frac{u-r-1}{q_d-r}.
$$
Write $E_d=\sum_{e\ne d}m_e N_{de}/(N_dN_e)$. Equations (1) and (2), and $\sum_{e\ne d}m_e\le n-m_d$, imply
$$
 \frac{E_d}{1-m_d/N_d}
 \le (1+o(1))\left(\frac{n-m_d}{d}+\frac{n}{uM^{1/3}}\right).
 \tag{3}
$$
The error is uniform as $n\to\infty$, and the second summand is $O(n^{-1/6})$. If a sequence violated $m_d/N_d+E_d<1$, (3) and $d\ge n$ would force $d/n\to1$, $m_d/n\to0$, and $M/n^2\to1$. In that regime $N_d/n\to1$, $p\le\sqrt d$ and $u\le d/2$. By (2), $E_d\le(1+o(1))nu/M\le1/2+o(1)$, a contradiction.

For any family of labels $T$, the function $f=\sum_{d\in T}(m_d/N_d)1_{C_d}$ has $\sum f=\sum_{d\in T}m_d$ and $\sum f^2\le\sum_{d\in T}m_d$, by the row-sum bound. Cauchy–Schwarz gives $|\bigcup_{d\in T}C_d|\ge\sum_{d\in T}m_d$. This gives Hall's condition for individual requests, so all composite first factors can be assigned to distinct multiples.

For each removed prime $p>Y$, select distinct multiples for its source occurrences, including any prescribed ones. If the reserved complete row has first prime $p$, its reserved multiple already counts as one of the required sites. The interval has at least as many multiples of $p$ as there are source occurrences. Different removed primes use disjoint prime bases, which are also distinct from the prime bases of the composite first factors. If the reserved row is ordinary or has a composite first factor, all its primes are at most $Y$. Thus these assignments may share a site whenever the assigned factors are coprime.

The number of sites used before assigning the remaining factors is at most $n-m+1$ if an ordinary row was reserved and at most $n-m$ otherwise. At least one of these sites is outside the multiple set of each tight label still requiring special treatment.

## Matching the remaining factors

Write $C(x)$ for the full multiple set of a long label $x$ in $I$. Then $|C(x)|\ge q_x\ge n+s_x-1$, with $q_x\ge n+s_x$ except at tight labels.

For distinct long $x<y$, the least common multiple is at least $2y$, since $x\nmid y$. It also satisfies $1/\operatorname{lcm}(x,y)\le1/x-1/y$, since $\gcd(x,y)$ divides $y-x$.

For a pair of long labels $x<y$, if $y\ge2Y/3$, their intersection has at most $3n/4+1$ positions. Adding $|C(x)|\ge n+s_x-1$ and $|C(y)|\ge n+s_y-1$ and subtracting the intersection gives a union of size at least $n+s_x+s_y+n/4-3$. If $y<2Y/3$, counting multiples directly gives at least $M/x+M/(2y)-3\ge9n/4-3$ positions in their union. Since $s_x+s_y\le n$, both cases give the uniform bound
$$
 |C(x)\cup C(y)|\ge n+s_x+s_y+n/4-3.
$$
At most three ordinary rows can use two factors from $\{x,y\}$, because their products must belong to $\{x^2,xy,y^2\}$. Thus the ordinary demand on a pair is at most $m+3$. After excluding up to $n-m+1$ used positions, the pair union still suffices for large $n$.

For three distinct long labels $x<y<z$, put $U=M/x$, $V=M/y$, $W=M/z$. Bonferroni and the two intersection bounds above give, respectively, at least $U+V/2-6$ and $-U+V+3W-6$ positions in their union. Averaging gives at least $9n/4-6$, since $V,W\ge n$. This is at least $2n+1$ for large $n$, enough for all remaining requests after excluding up to $n-m+1$ used positions.

For a singleton long label $x$, first allow $n-m$ blocked sites, which includes the reserved site if the reserved row is nonordinary. A label that is not tight has $|C(x)|\ge n+s_x$. A tight label that still requires special treatment has $|C(x)|\ge n+s_x-1$ and at least one of the sites used so far lies outside its bank. If a nonordinary row was reserved and removed the need for special treatment on the label, its demand has dropped from $s_x$ to $s_x-1$, exactly paying the one-position shortfall.

If a nonordinary row was reserved, ordinary demand is at most $m$ and the reservation already counts against the first-factor budget. If an ordinary row was reserved, at most one additional site can be blocked, and the remaining ordinary demand for each long label is at most $m-1$. This follows from the square choice in the first case and the saturated-label choice in the all-ordinary case. In each case the singleton demand fits.

These tests give Hall's condition for the long requests in the unused target sites. After assigning them, place the short factors one at a time. Each short factor has at least $2n$ multiples, and fewer than $2n$ sites have been used when a new request remains. The complete row costs one position, and each other row costs at most two, giving $2n-1$. Shared first-factor sites carry only coprime credits, and all remaining assignments use fresh sites. Thus the selected product is divisible by the source product.

[QuadraticExact.lean](QuadraticExact.lean) checks the two- and three-bank estimates, the ordinary-row reservations, and the arithmetic used to force first factors for tight labels. The decomposition, first-factor matching and final assembly are proved above. This result leaves the unrestricted exact problem open for intermediate lengths, including $M$ of order $n$ below the known density threshold.
