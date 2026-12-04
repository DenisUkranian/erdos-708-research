# Exact covers from a forest coloring of cofactors

Let $A\subseteq[2,M]$ have $n\ge1$ elements. Split each row as $a=d_aq_a$, where $q_a$ is one full prime power of $a$. Group nonunit cofactors $d$ with multiplicities $m_d$. Join a cofactor label to each distinct prime dividing it. Suppose the labels have $K$ colors such that the graph of the labels of any one color and their prime bases is a forest. Take a power of two $P\ge2K$. If
$$
m_d+1\le\left\lfloor \frac{M}{Pd}\right\rfloor\qquad(d>1),
$$
then every interval of length $M$ has a prime-power level cover with at most $2n-1$ positions.

**Construction.** Identify the colors with distinct odd residues modulo $P$. Give an integer the color of its odd part modulo $P$. For a label $d$, let $c_d$ be its assigned residue and let $d_0$ be its odd part. Every multiple $dv$ with $v\equiv c_dd_0^{-1}\pmod P$ has color $c_d$. This progression of step $Pd$ supplies at least $\lfloor M/(Pd)\rfloor$ positions. Reserve one position that is a multiple of a complete source row. Use a distinct position of the required color for each remaining copy of each fixed $d$. Different labels may share positions, but the local cofactor graph is a subgraph of a single color forest.

At a shared position with $k$ labels, $v$ distinct primes and $e$ incidences, keep the highest full-power credit for each prime. A forest gives $e-v\le k-1$, so opening that position and repairing the other credits costs at most $k$. Also repair the one deleted prime power per remaining source. For each prime, repair by choosing the highest valuations still available. The whole interval has enough multiples at each level. This costs at most one position per deferred credit. Hence the reserved position and the two budgets of $n-1$ suffice. Reflect a negative interval, and select zero if it belongs to the interval.

**Large-$M$ consequence.** Delete a largest full prime power in every row. Put $U=M/d$. Every full prime power of the row is at most $U$, so $M\le U\operatorname{lcm}(1,\dots,\lfloor U\rfloor)$. In particular $\log U\gg\log\log M$. The distinct removed prime-power quotients give $m_d\ll U/\log U$. Thus the capacity holds for sufficiently large $M$ if $K=o(\log\log M)$, using $P<4K$. If $\Delta$ bounds the degree in the graph formed by edges lying on cycles, then $K\le\Delta(\Delta-1)+1$ suffices. Color the cofactor graph that joins two labels when they are consecutive on a cycle. Every vertex in that graph has degree at most $\Delta(\Delta-1)$. In particular bounded cyclic degree suffices, with no bound on the number of attached tree edges or the lcm of any cycle.

The level-repair accounting is the one in [Placement, matching, and cuts](../twelve_routes_2026_11_26/MATCHING_AND_CUTS.md). The residue allocation supplies forest-colored banks at every shift, even when the cofactors share factors with the coloring modulus. The required coloring is established for the stated restricted families.

One can leave a hub set of primes uncolored. If the incidence graph restricted to a prime set $R$ is a forest, color labels properly only across primes outside $R$. It suffices to use at most
$$
1+\max_d\sum_{p\mid d,\ p\notin R}(\deg(p)-1)
$$
colors. For a single color, each prime outside $R$ is then a leaf, so the induced graph remains a forest. For example $R$ may include arbitrarily many high-degree hubs if each cofactor contains at most one of them.

## A limit of the coloring test

Let $X$ grow. Take primes $p\in[X,1.05X]$ and $q\in[1.10X,1.15X]$ and all rows $6pq$. Add $3r^2$ for a prime $r\in[1.12X,1.14X]$ and $2s^2$ for a prime $s\in[1.4X,1.5X]$. All rows exceed $M/2$, their gcd is one, and their prime incidence graph is connected. With largest-atom deletion the main cofactors $6p$ all share the bases 2 and 3. A forest color can contain at most one of them. There are $\Theta(X/\log X)$ such labels, each with $m_d=\Theta(X/\log X)$ and $M/d=\Theta(X)$. The necessary number of colors for this splitting is too large for the residue capacity test. Even if whole uniform bank fractions are allocated to forest-colored subsets, their required total $\sum_d m_d/(M/d)$ tends to infinity. Nonuniform bank matching and other splittings can still work. Indeed the earlier four-prime result already covers these rows for all sufficiently large $M$.

## Two-block formulation

The same theorem lets each row split into **at most two blocks of disjoint full prime powers**, with neither block required to be a single prime power. Defer pure prime-power blocks. Form the colored incidence graph only from mixed block labels, and let $m_d$ count block occurrences. Apply the same reserve, residue placement and forest repair. The mixed-block budgets and deferred pure blocks total at most $2(n-1)$ after reserving one row. The conclusion is again $2n-1$. The largest-atom deletion hypothesis was used only for the automatic multiplicity estimate, so the two-block version checks the displayed capacities directly.

For the family in the preceding section, choose blocks $2p$ and $3q$ on each main row. The mixed-block graph is two disjoint stars and uses one color. Each block label has $m_d=O(X/\log X)$ while $M/d=\Theta(X)$, so it fits its bank. Split the exceptional rows into pure prime powers. This recovers an exact cover for that test family without the four-prime theorem.
