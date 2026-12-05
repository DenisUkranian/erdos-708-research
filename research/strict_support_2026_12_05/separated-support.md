# Exact covers for separated full prime powers

**Theorem.** Fix a real number $0<\delta<1/2$. There exists $\epsilon_0(\delta)>0$ such that, for every fixed $0<\epsilon<\epsilon_0(\delta)$ and all sufficiently large $M$, the following holds. Let $A\subseteq[2,M]$ consist of $n\ge 2$ distinct integers. Put $y=M^\epsilon$. Write $a=d_a e_a$, where $d_a$ contains all full prime powers with base at most $y$. Suppose every $e_a$ is nontrivial, and every full prime power dividing $e_a$ is at least $M^\delta$. Every interval of $M$ consecutive positive integers admits a set of at most $2n-2$ sites that dominates $A$ at every prime-power level. The constants and threshold are independent of the interval shift and of $A$. No restriction on the prime-factor count of $d_a$ is needed.

The argument uses the primary and backup placement idea of Chen Zhisui (zsc907) and a balanced split of the large full powers. The entire smooth factor is assigned to the smaller product of the two bins. This gives extra room in its pairwise intersections, where both an upper and a lower sieve estimate are needed. [Chen's manuscript](https://github.com/zsc907/Erdos_708_solution/blob/ee6aa1381f356ab527f8626c54e4698ab930e268/paper/erdos-708-paper-arxiv-en.tex)

## Counting and sieve ingredients

Write $\mathcal Q$ for the possible full powers with base above $y$ and value in $[M^\delta,M]$, and put $K=\lfloor 1/\delta\rfloor$. Every $e_a$ is a product of at most $K$ members of $\mathcal Q$ with distinct bases. Uniformly in $\epsilon$,
$$
 S_{\mathcal Q}=\sum_{Q\in\mathcal Q}Q^{-1}=O_\delta(1).
$$
For the first powers this follows from Mertens' reciprocal-prime estimate on $[M^\delta,M]$. The reciprocal sum of all higher prime powers is bounded. For $M^\delta\le X\le M$ the number of prime powers at most $X$ is $O_\delta(X/\log M)$ by Chebyshev's bound and the elementary estimate $O(\sqrt X\log X)$ on the higher powers. Consequently the number of nontrivial products of distinct-base powers in $\mathcal Q$ of size at most $X$ is $O_\delta(X/\log M)$ for every $1\le X\le M$. To see this, choose one factor as the largest and sum the count for it over ordered lists of the other factors. Each list of length $j$ costs at most a constant times $XS_{\mathcal Q}^j/\log M$. A term contributes nothing when $X$ divided by the product of its fixed factors is below $M^\delta$. Sum for $0\le j<K$.

Allowing an additional $y$-smooth factor in those products changes the last bound to
$$
 O_\delta(X\log y/\log M)=O_\delta(\epsilon X).
$$
Indeed one sums the same bound weighted by the reciprocal of the smooth factor, and the Euler product and Mertens' theorem give $\sum_{d\text{ is }y\text{-smooth}}1/d\ll\log y$. These counts concern actual integers at most $X$ and therefore bound the number of possible source rows for every fixed complementary factor.

We use a short-interval consequence of the dimension-one fundamental lemma of sieve. If $J$ is any interval of $L\ge c M^\delta$ consecutive integers, with fixed $c>0$, and $\epsilon$ is sufficiently small in terms of $\delta$, then
$$
 \#\{x\in J: \text{no prime at most }y\text{ divides }x\}\asymp L/\log y.
$$
The constants can be chosen absolute, with the starting threshold allowed to depend on $c,\epsilon,\delta$. For each squarefree divisor of the prime product the counting error is at most one. Apply upper and lower fundamental-lemma weights at level $L^{1/2}$. For $\epsilon\ll\delta$ the sieve parameter is sufficiently large for both main terms to be bounded respectively below and above by fixed positive multiples of $L\prod_{p\le y}(1-1/p)$. The total remainder is $O(L^{1/2})$, and Mertens' product estimate gives the result. If one additionally excludes divisibility by at most $K+1$ distinct primes greater than $y$, the lower bound remains valid: the extra loss is at most $(K+1)(L/y+1)=o(L/\log y)$. This applies without any restriction on the starting point of $J$. [Sieve weights, Proposition A.2](https://ndl.ethernet.edu.et/bitstream/123456789/23450/1/E.%20Kowalski.pdf#page=223)

## Reserved rows and the two bins

Reserve two distinct positions that dominate two chosen source rows at every prime-power level. For rows $a,b$, choose one multiple of each. If these coincide, the common site pays the larger power of each prime in the two rows. A different multiple of $\gcd(a,b)$ pays the smaller power, and the interval supplies one since $2\gcd(a,b)\le\max(a,b)\le M$. Exclude these two positions from the four pools below.

For each other row with at least two large full powers, sort those powers in decreasing order and successively put the next one into the bin of smaller current product, using a fixed rule for ties. Both bins are nonempty. In each bin write the product as $qu$, where $q$ is its largest full power and $u$ is the product of the rest, possibly $1$. At the last insertion into a bin, its previous product was at most the opposite product at that time. Its final product with its largest power removed is at most that previous product, since the last factor is at most its largest power. Therefore $u$ is at most the opposite final product. For either bin this gives
$$
 qu^2\le e_a.
$$
Choose the lighter of the two final bins to carry $d_a$. For that bin, additionally $qu$ is at most the opposite product, so that
$$
 q^2u^2\le e_a\le M/d_a.
$$
The corresponding [square and lcm bounds](LighterBin.lean) are checked in Lean. The other bin carries no smooth factor. Each bin with head $q$ requests a primary site and a backup site. A row with only one large full power $q$ makes just one request for a backup of smooth signature $d_a$, and defers its $q$. Handle requests for $u=1$ by using the empty product.

## The four matching pools

Split the target interval consecutively into four parts, each of length $M/4+O(1)$. Use separate primary and backup pools for the bins carrying a smooth factor and for the bins carrying none.

For a bin carrying $d$, its primary candidates are the sites with exact small-prime signature $d$ (the product of their full prime powers at bases at most $y$) and with exact full powers $q$ and every factor of $u$ at their bases. Match primary requests injectively for each fixed $(d,q)$. Its backup candidates require exact signature $d$ and the exact powers from $u$. Match backup requests injectively for each fixed $d$, across all heads. Include in this same backup matching the requests from the one-head rows, with $u=1$. Distinct $d$ have disjoint candidate lists.

For a bin carrying no smooth factor, match primary requests injectively at each fixed $q$, requiring exact $q$ and the exact powers from $u$. Match its backup requests injectively across all heads, requiring exact powers from $u$. There is no restriction on small primes in these two pools.

For a matching group set $N=M/(dq)$ for a fixed primary $(d,q)$, $N=M/d$ for backup at fixed $d$, $N=M/q$ for a primary without a prescribed smooth factor, and $N=M$ for a backup without one. Put $B=\log y$ for the groups prescribing $d$, and $B=1$ for the others. Denote by $C_u$ the candidate set for a body in the group. There are constants $c_\delta,C_\delta>0$, uniform in all sufficiently small fixed $\epsilon$, such that
$$
 |C_u|\ge c_\delta\frac{N}{uB},\qquad
 |C_u\cap C_v|\le C_\delta\frac{N}{\operatorname{lcm}(u,v)B}
$$
for compatible $u,v$. Bodies giving different exponents at a common prime have disjoint candidate sets, so they contribute zero to the intersection bounds.

Here are the sieve arguments for these inequalities. A quotient by the required modulus, whether $dqu$, $du$, $qu$ or $u$, ranges over an interval of length $N/(4u)+O(1)$. Every request has $N/u\ge M^\delta$: for primary lists the opposite bin includes a large power, and for backup lists the head is absent from the required modulus. In the sole-head class the deferred large power gives the same assertion. For exact smooth signature the quotient must avoid every prime at most $y$. Requiring exact powers at the other bases excludes at most $K+1$ additional primes greater than $y$. The quoted sieve bounds and the finite extra exclusion loss prove the individual lower bound, including the deletion of the two reserved positions. For the upper intersection bound with a smooth signature, the quotient modulus uses the common fixed factors and $\operatorname{lcm}(u,v)$. In a primary group the lighter-bin inequality gives $u,v\le\sqrt{N}/M^{\delta/2}$. In a backup group it gives $u,v\le\sqrt{N}/M^\delta$, because the head $q\ge M^\delta$ is now omitted from the modulus. The body $1$ of a sole-head request also satisfies this last bound whenever another represented body exists in the group. If the group has only body $1$, each individual list bound suffices. Thus in all needed pairwise comparisons $N/\operatorname{lcm}(u,v)\ge M^\delta$. The upper sieve for an interval of that quotient length gives the required bound. Without a smooth signature $u,v\le\sqrt{N}$ by the balanced split estimate, so ordinary floor counts suffice even at an intersection of quotient length less than one in a quarter. The endpoint error of one is bounded by $N/\operatorname{lcm}(u,v)$. The lower bound in those two pools follows by excluding at most $K+1$ external prime bases from the quotient interval, with cost $O_\delta(N/(uy)+1)$.

For a fixed body $u$, every compatible $v$ has $\gcd(u,v)$ equal to the product of its full powers shared with $u$. Hence
$$
 \sum_{v\text{ compatible with }u}\frac{\gcd(u,v)}{v}
 \le 2^K\sum_{j=0}^K S_{\mathcal Q}^j
 = O_\delta(1).
$$
For any nonempty set $U$ of represented body values write $S=\sum_{u\in U}1/u$ and $Z=\sum_{u\in U}1_{C_u}$. The individual lower bounds give $\sum Z\gg_\delta NS/B$. The intersection estimates and the reciprocal gcd sum give $\sum Z^2\ll_\delta NS/B$. Cauchy-Schwarz therefore yields
$$
 |\bigcup_{u\in U}C_u|\gg_\delta NS/B.
$$

For the groups with prescribed $d$, the demand of a fixed body is $O_\delta(N/(u\log M))$. Fix the required factors. Each row then has a nontrivial complementary product of large full powers of size at most $N/u$. The complement is the opposite bin in a primary group, and it includes at least the omitted head in a backup group. For the one-head rows this complement is their deferred head. The earlier counting estimate bounds all possibilities. For the groups without prescribed $d$, the complement includes a nontrivial product of large full powers, and may include any smooth factor. The second counting estimate thus gives demand $O_\delta(\epsilon N/u)$. There is at most one request per row in every group, also when bodies occur in more than one bin of a row. Using $B=\epsilon\log M$ in the first kind of group, in both cases total demand for body set $U$ is $O_\delta(\epsilon NS/B)$. Choose $\epsilon_0(\delta)$ small enough that this is bounded by the candidate union. Hall's theorem gives all the claimed matchings, since a subset of requests has no more demand than the total demand of its represented body types.

## Registering prime powers and the budget

At a primary site shared by $t$ matched requests, retain all their heads and the body of the request with smallest head. In a pool carrying a smooth factor also retain one copy of that request's smooth factor. Exactness and injectivity within a fixed head ensure the heads have distinct bases. Every full power in the retained body is smaller than the smallest retained head, so its base cannot be the base of any retained head: different powers at that base would contradict the exactness of the primary site. Each head has base greater than $y$, so no head conflicts with the smooth factor. Send the $t-1$ other bodies (together with their respective smooth factors if prescribed) to their distinct assigned backups. Separate pools and injective backup matching ensure every prime receives at most one credited power per site. Thus the $t$ requests use at most $t$ positions. Each two-bin row costs at most two sites.

A one-head row uses its backup for the smooth signature. For each prime $p$, let $r_p$ count its remaining deferred heads. The already registered powers of base $p$ use distinct sites and supply every lower layer under each recorded power. Add the $r_p$ remaining sites of highest $p$-valuation, or all remaining sites if there are fewer. Every deficit at the layers of this prime is at most $r_p$, and the full interval provides at least $\lfloor M/p^j \rfloor$ multiples of every $p^j$, as many as the source could require. Thus these additions close all its layer deficits. Taking the union of additions across primes uses at most one more site per one-head row. The two reserved rows cost two sites and all other rows cost at most two each, giving $2n-2$.

For a separated core of at least two rows, this also allows arbitrary additional source rows whose average number of distinct prime factors is at most two. After covering the separated core layerwise, defer all full powers of such rows and apply the last repair argument, paying at most their total prime-factor count. Intervals below zero are handled by reflection, and a zero-containing interval admits a singleton product cover.

## Scope

The hypotheses permit positive density and unbounded total prime-factor count. For example, for prime $M$, take rows $dp$ with $1\le d\le M^{\epsilon/2}$ and primes $M^{1-\epsilon}<p\le M/d$, including the row $M$. The large prime is unique, and for fixed sufficiently small $\epsilon$ the prime number theorem gives $\gg\epsilon M$ such rows by summing $\gg M/(d\log M)$ over $d$. Cofactors formed from all primes up to a small fixed multiple of $\log M$ fit in this range and have $\gg\log M/\log\log M$ distinct prime factors. This construction and proof concern the separated-support hypothesis. The argument leaves open how to handle general source sets with prime powers of intermediate sizes and general rows with no qualifying large power.
