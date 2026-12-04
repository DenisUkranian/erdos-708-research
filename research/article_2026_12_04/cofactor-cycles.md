# Exact covering from cofactor cycles

Let $A\subseteq[2,M]$ have $n\ge1$ elements and let $I$ be any interval of $M$ consecutive positive integers. Write each $a$ as $d_a q_a$, where $q_a$ is a full prime power of $a$. For each nonunit cofactor $d$, let $m_d$ count its rows. Form the bipartite graph whose vertices are occupied cofactors and their prime bases, with an edge for $p\mid d$. Order the cofactors. For a simple cycle $C$, write $D_C$ for the least common multiple of its cofactor labels and $d_C$ for its last cofactor.

**Integral criterion.** Suppose for every occupied $d>1$,
$$
 m_d+1+
 \sum_{C:d_C=d}\min\left(\left\lceil M/D_C\right\rceil,\ \min_{e\in C,\ e\ne d}m_e\right)
 \le \lfloor M/d\rfloor,
$$
where the inner minimum ranges over the other cofactor labels on the cycle. Then there is a cover of at most $2n-1$ positions that dominates the source count at every prime-power level.

**Proof.** Pick a multiple of one complete source row and reserve that site. For each cofactor $d$ in order, assign its remaining requests to distinct multiples of $d$. At a site, retain the bipartite incidence graph of cofactor requests assigned there and their prime bases. Adding $d$ creates a cycle only if the site already contains all the other cofactor labels of a cycle $C$ with $d_C=d$. These sites are multiples of $D_C$ and are among the assigned sites of every other cofactor in $C$. The displayed inequality leaves room for all requests while avoiding these sites and the reserved site. All resulting site graphs are forests.

At a site with $k$ cofactor requests, $v$ distinct prime bases and $e$ incidences, a forest has $e-v\le k-1$. Retain one full-power credit of highest exponent per prime and defer the other $e-v$ credits. The site plus these deferred credits cost at most $k$ positions. Also defer the deleted atom $q_a$ of each unreserved source. For a prime with $r$ deferred credits, choose the $r$ still available positions of largest valuation, or all if fewer remain. At each level the deficit is at most $r$ and the full interval has enough multiples, so this repairs all levels. The cost is at most $1+(n-1)+(n-1)$.

**Consequences.** If the whole incidence graph is a forest, there are no cycle terms and the condition is automatic. For fixed $d$, its distinct quotients $q_a\ge2$ give $m_d\le\lfloor M/d\rfloor-1$. This includes arbitrarily many cofactors sharing one common prime with otherwise disjoint supports. More generally a component with exactly one cycle satisfies the criterion whenever $D_C>M$ and the last cycle cofactor has $M/d\ge6$. Its cycle term is at most one, and the prime-power quotients omit both 1 and 6. The conclusion also applies separately to all such components. Neither example imposes a bound on the number of prime bases in a source row.

A different bound can replace the cycle sum. For a given $d$, choose earlier cofactor labels $T_d$ meeting every path through earlier cofactors between two distinct prime bases of $d$. A cycle created by adding $d$ must use one of them. In the criterion it therefore suffices to use $\sum_{e\in T_d}\min(m_e,\lceil M/\operatorname{lcm}(d,e)\rceil)$ instead of the cycle sum. The two bounds can be minimized for each cofactor.

## Averaging over placements

There is also an order-free sufficient test. Keep the reserved site and assign each remaining cofactor batch independently to a uniformly chosen subset of its available multiples. For a fixed cycle $C$, its expected number of occurrences at target sites is at most
$$
 \left\lceil M/D_C\right\rceil\prod_{d\in C}\frac{m_d}{\lfloor M/d\rfloor-1}.
$$
The denominator is positive and upper bounds on the probabilities use that at most one site was reserved. The cycle rank of a nonempty site graph is at most its number of simple cycles. Its repair cost is at most its number of cofactor requests plus that cycle rank. Thus if the sum of the displayed bounds over all cycles is smaller than two, some placement has at most one extra repair. This proves the exact $2n$ bound. A sum smaller than one proves $2n-1$. Bounds of order $o(n)$ give $2n+o(n)$ for the corresponding cofactor families.

The forest accounting and valuation repair are the existing tools from [Placement, matching, and cuts](../twelve_routes_2026_11_26/MATCHING_AND_CUTS.md). Here they allow arbitrary cofactors, and the capacity test excludes completed cycles by their joint multiple counts or earlier path cuts. The criterion is sufficient. An unrestricted argument would need to arrange suitable deleted powers and capacities for every source family.
