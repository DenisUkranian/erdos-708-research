# A direct integral cover for sources with at most four prime factors

Let $A\subseteq\{2,\ldots,M\}$, and let $I$ be any interval of $M$ consecutive positive integers. Write $\omega(a)$ for the number of distinct prime divisors of $a$. A full prime power of $a$ is $p^{v_p(a)}$ for a prime $p$ dividing $a$.

**Theorem.** For all sufficiently large $M$, if $\omega(a)\le4$ for every $a\in A$, then there is a set $B\subseteq I$ of size at most $2|A|$ such that, for every prime $p$ and integer $j\ge1$,
$$
 \#\{b\in B:p^j\mid b\}\ge \#\{a\in A:p^j\mid a\}.
$$
In particular, the product divisibility in problem 708 holds. The threshold for $M$ is uniform in $A$ and the shift.

More generally, for every fixed integer $K$, the same construction for sources with $\omega(a)\le K$ uses at most $\sum_{a\in A}b(\omega(a))$ positions, where $b(1)=1$, $b(2)=2$, and $b(k)=\lceil k/2\rceil$ for $k\ge3$. The threshold for $M$ can depend on $K$.

## Pair requests and deferred prime powers

First consider a row with $k\ge3$ full prime powers. In increasing numerical order, pair its smallest $\lfloor k/2\rfloor$ powers with its largest $\lfloor k/2\rfloor$ powers, in the same order in both lists. For odd $k$ defer the middle power. For example, at rank four the requests are $(a,c)$ and $(b,d)$ when $a<b<c<d$. Orient each pair $(u,q)$ towards its larger endpoint $q$. The row submits at most $b(k)$ requests, counting both pairs and the optional deferred power. At ranks one and two, defer every power directly.

In every requested pair $(u,q)$ there is another full power $r>u$. At rank three this is the middle power, and at larger rank another power in the upper list suffices. We can always take $r$ to be the largest among the powers outside the pair. In particular, $r$ exceeds every other unpaired power.

Fix a threshold $N_0$ to be chosen as a function of $K$. If a row has a pair with $M/q<N_0$, remove the whole row from the pair-matching step and write that row as $hq$ for one such head $q$. The cofactor $h$ is at most $N_0$. Later we give this row a fresh multiple of $h$ and defer the full power $q$. This costs at most two positions for the row.

## Matching separately at each larger endpoint

Fix a full prime-power value $q$ of a remaining pair and put $N=M/q\ge N_0$. For each possible smaller endpoint $u$, let $t_u$ count its requests for this fixed $q$. The candidate list $L_u$ consists of the positions in $I$ where both $u$ and $q$ are exact full prime powers. The arithmetic bound distinguishing the two scales of the construction is
$$
 t_u\ll_K\frac{N}{u\log N}(1+\log\log N)^{K-3},
 \qquad u\le\sqrt N. \tag{1}
$$
For the inequality $u\le\sqrt N$, every witnessing source has $ur\le N$ with $r>u$. To bound the demand, fix the rank $k\in[3,K]$ of the source. Specify its other $k-3$ full powers $t_1,\dots,t_{k-3}$ apart from $u,q,r$. Then $r\le T=N/(u\prod_i t_i)$. Only choices with $T>u$ and $T>t_i$ for every $i$ can contribute, since $r$ is the greatest remaining power and exceeds $u$. For these choices, $N=uT\prod_i t_i\le T^{k-1}$, so $\log T\ge(\log N)/(k-1)$. The number of prime powers at most $T$ is $O(T/\log T)$, by the Chebyshev prime-counting bound and the estimate $O(\sqrt{T}\log T)$ for higher powers. Each admissible factor tuple fixes at most one source number. Sum over the other $k-3$ powers, using $\sum_{p^j\le N}p^{-j}=O(1+\log\log N)$, and then over the possible ranks. This proves (1). The reciprocal upper bound follows by partial summation from the same prime-counting bound and by summing the higher powers.

For any nonempty set $U$ of smaller endpoint types let $S_U=\sum_{u\in U}1/u$. Direct inclusion-exclusion of the two further base divisibilities gives
$$
 |L_u|\ge\frac{N}{4u}-4.
$$
For distinct prime bases of $u,u'$, one has $|L_u\cap L_{u'}|\le N/(uu')+1$. Unequal powers of one base have disjoint lists. With $Z(b)=\sum_{u\in U}1_{b\in L_u}$, use $|U|\le\sqrt N S_U$ from (1). For sufficiently large $N$ this gives
$$
 \sum_{b\in I} Z(b)\ge\frac{NS_U}{8},\qquad
 \sum_{b\in I} Z(b)^2\le NS_U+2NS_U^2.
$$
The diagonal counting errors contribute at most $|U|$, and the ordered off-diagonal errors at most $|U|(|U|-1)$. Their sum is $|U|^2\le NS_U^2$, while the off-diagonal main term is at most $NS_U^2$. Consequently the union of the lists has size at least $NS_U/[64(1+2S_U)]$. By (1), the sum of the corresponding demands is at most
$$
 O_K\!\left(NS_U\frac{(1+\log\log N)^{K-3}}{\log N}\right).
$$
Since $S_U=O(1+\log\log N)$, the union pays this demand for every $N\ge N_0(K)$ once the threshold is chosen sufficiently large. This includes Hall's inequality for every subfamily of individual requests, since such a subfamily has the same union as its set of represented types and has no larger demand. Thus each $q$ admits an injective matching to its own candidate positions. Matchings for different $q$ are chosen independently and may share positions.

## Accounting for shared positions

At any occupied position $b$, consider the graph whose vertices are the distinct full prime powers that appear in the placed pair requests, with an edge for each pair request. There are no parallel edges because the requests for each head $q$ were placed injectively. Each vertex has at most one incoming edge. An undirected cycle would have a greatest vertex with two incoming edges, so this graph is a forest. If there are $m_b\ge1$ edges with $v_b$ vertices, then $v_b\ge m_b+1$.

Keep one copy of each of the $v_b$ full-power requests at this position. Their prime bases are distinct because all were required to be exact full powers of $b$. The repetitions leave $2m_b-v_b\le m_b-1$ deferred single-power requests. Therefore one position for $b$ and one position for each of these deferred requests costs at most $m_b$. This is precisely the original one-position budget per pair. Each distinct head counts as a vertex. The tail of the edge with least head lies outside the head set, giving the extra vertex directly.

Next handle the rows set aside with cofactor $h\le N_0$. Uniformly over families of rank at most $K$ we have $|A|=o(M)$. For an elementary proof, choose a fixed finite prime set $F$ with $\sum_{p\in F}1/p=L$ arbitrarily large. Over complete periods modulo $\prod_{p\in F}p$, the count of primes from $F$ dividing a position has mean $L$ and variance at most $L$, by the Chinese remainder theorem. Its proportion at most $K$ is at most $L/(L-K)^2$. In $[1,M]$ the incomplete period costs $O_F(1)$ positions. Take $M\to\infty$ and then $L\to\infty$, using the divergence of the reciprocal prime sum. Thus the provisional pair positions and all previously chosen cofactor positions together use at most $O_K(|A|)=o(M)$ sites. Each $h\le N_0$ has at least $\lfloor M/h\rfloor$ multiples in $I$. Greedily choose a distinct fresh multiple for each set-aside row, credit all the powers in $h$ there, and defer the one full power $q$ of that row.

Finally, for each prime $p$, let $m_p$ be its count of deferred requests. At each layer $p^j$ the currently selected sites supply at least the number of credited requests at that layer, because each site supplies at most one credited request of base $p$. Hence the positive layer deficit is at most $m_p$. The full interval supplies every source layer, since its number of multiples of $p^j$ is at least $\lfloor M/p^j\rfloor$. Add the $m_p$ still unselected sites of highest $p$-valuation, or all still unselected sites if fewer exist. At each layer this adds the minimum of $m_p$ and the remaining supply at that layer, and so fills every deficit. The union of the augmentations over the primes costs at most $\sum_p m_p$. The total budget is $b(k)$ per original rank-$k$ row or at most two per row that was set aside. This proves the theorem.

The local vertex count and site budget are checked in Lean 4.30.0 by [OrientedPairBudget.lean](OrientedPairBudget.lean). The prime-power estimates, Hall matchings and summation of budgets are proved above.

Reflection handles intervals of negative integers for product divisibility. A set containing zero covers any source product whenever zero belongs to the interval.

## Relation to the other proofs

This construction uses separate Hall matchings for larger endpoints and a forest bound at the shared positions. It gives an integral, shift-uniform result for bounded source rank without using the signed half-sampling comparison from the unrestricted asymptotic proof. Earlier project work uses the same standard prime-power level repair. The simultaneous matching and collision treatment in [Five Quarters](../sparse_threshold_2026_11_26/FIVE_QUARTERS.md) concern sources of arbitrary rank in a sparser range. The rank in the present theorem is the actual number of prime bases in the source integer, so the result does not extend the coefficient two to arbitrary rank.
