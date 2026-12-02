# A rank-seven certificate above the one-third price floor

Let the finite label universe have costs $1/8<x_i\le1$ and prices $w_i\in\{0\}\cup[1/3,1]$. A mask is feasible when its costs sum to at most one, and $W(B)=\sum_{i\in B}w_i$. For every $0\le d\le1$ there is a multilinear polynomial $G$ supported on feasible nonempty monomials such that
$$
G(B)\le (W(B)-d)_+\quad\text{on every mask},\qquad
G(B)\ge (W(B)-d-1)_+\quad\text{on every feasible mask}.
$$
In particular the coefficient-two hinge comparison on this price class includes external prime exponents above $1/8$.

Delete the zero-price labels. For $d=0$ use $W$. The normalization in [FiveRank.md](FiveRank.md) reduces $0<d\le1$ to $d=1$, with positive normalized prices $\min(w_i/d,1)$ still at least $1/3$.

## Four corner prices

Intersect $[1/3,1]^P$ with the closed half-spaces $z_i+z_j\le1$ or $z_i+z_j\ge1$ according to the given pair sums. Every vertex of this polytope has coordinates in $\{1/3,1/2,2/3,1\}$. To prove this, form the graph given by the active pair equalities at a vertex. Any component meeting an active coordinate bound has alternating values $a,1-a$ along its edges, with $a=1/3$ or $a=1$. The box excludes zero, so a component with a coordinate at one is a singleton. An odd cycle forces its whole component to $1/2$. A remaining component is bipartite and meets no active coordinate bound. Perturbing its two sides by opposite amounts preserves all active constraints, and sufficiently small perturbations in both directions also preserve the inactive constraints. This contradicts extremality.

On the entire closed cell, the target hinge at a mask of at least three labels is affine because its load is at least one. At singletons and the empty mask it is zero, and at pairs it is affine by the cell's defining inequality. Write the given price vector as a convex combination of the vertices of its cell. The same convex combination of vertex certificates satisfies the target bound with equality in the averaging of the hinge. Convexity of the source hinge gives the source bound. It therefore suffices to handle the four corner prices.

## A rooted charge from singles and pairs

Order labels by increasing cost with a fixed tie-break. For a root $q$ let $t=w_q$, $F_q(V)=\min(t,(V+t-1)_+)$, and $C_q=\{i<q:2x_i+x_q\le1\}$. On a mask containing $q$ put $S=C_q\cap B$ and $n=|S|$. A pair $ij$ in $S$ is eligible when $2(x_i+x_j)+x_q\le1$. Define
$$
e_i=\min(t,2(w_i+t-1)_+),\qquad E=\sum_{i\in S}e_i,\qquad
v_{ij}=(F_q(w_i+w_j)-e_i-e_j)_+.
$$
With the coefficients in the table, use at a present root the charge
$$
P_q=\alpha E-\frac{\beta}{t}\sum_{i<j\in S} e_i e_j
 +\sum_{ij\ \mathrm{eligible}}v_{ij}\left(c-f(n-2)-\frac{g}{t}(E-e_i-e_j)\right)
 -h\sum_{\substack{\{ij,ik\}\ \mathrm{eligible}\\j\ne k}}\frac{v_{ij}v_{ik}}{t-e_i}.
$$
The last sum is over unordered distinct pairs of eligible edges sharing their unique common vertex $i$. Its summand is defined to be zero when $e_i=t$, in which case both edge weights vanish. Use zero at an absent root.

| $t$ | $\alpha$ | $\beta$ | $c$ | $f$ | $g$ | $h$ |
|---|---:|---:|---:|---:|---:|---:|
| $1/3$ | $1/2$ | $1/5$ | $3/10$ | $1/15$ | $1/12$ | $0$ |
| $1/2$ | $1/2$ | $1/5$ | $1/3$ | $4/57$ | $6/95$ | $1/76$ |
| $2/3$ | $1/2$ | $7/38$ | $1/3$ | $1/24$ | $11/120$ | $1/24$ |
| $1$ | $1/2$ | $1/6$ | $0$ | $0$ | $0$ | $0$ |

All coefficients multiplying inclusion monomials are fixed by the universe. A root and two labels from $C_q$ fit. An eligible pair costs at most half the budget remaining after the root, so it can be combined with one more label from $C_q$ and can be combined with a second eligible pair. Thus every expanded monomial is feasible.

## Target bound and source nonnegativity

Independently make each member of $S$ heavy with probability $e_i/t$. Conditional on these choices, activate each eligible pair whose endpoints are both light independently, with probability
$$
\frac{v_{ij}/t}{(1-e_i/t)(1-e_j/t)}.
$$
When the denominator is zero the pair is inactive. The ratio is at most one since $v_{ij}/t\le(1-e_i/t)(1-e_j/t)$, using $F_q\le t$ and the definition of $v_{ij}$. Let $K$ be the number of heavy vertices, $m$ the number of active edges and $o$ the number of unordered pairs of active edges sharing a vertex. Then $P_q/t$ is the expectation of
$$
 \alpha K-\beta\binom K2+(c-f(n-2)-gK)m-ho.
$$
In fact each eligible pair is active with probability $v_{ij}/t$. The active edge and a heavy vertex outside its endpoints are independent. For two eligible edges sharing $i$ the joint activation probability is $(v_{ij}/t)(v_{ik}/t)/(1-e_i/t)$ when the denominator is positive. These identities give the displayed expectation.

With $l=n-K$ light vertices and $2m=lq+r$ with $0\le r<l$, the overlap count lies between $l\binom q2+rq$ and $\min(\binom m2,m(l-2))$. The lower endpoint follows by balancing degrees of fixed sum $2m$, since $\binom u2$ is convex on the integers. The upper endpoint follows from $\binom{\deg i}2\le(l-2)\deg i/2$ and from counting all unordered pairs of edges. For $l\le1$ both endpoints are zero. Lean checks the upper bound one for the score at both endpoints for $n\le10$ and its lower bound zero for $n\le6$. The score is affine in $o$. For $n>10$ the edge coefficient is nonpositive because $c\le8f$; dropping both edge terms leaves the quadratic in $K$. Its values for $K\le10$ were checked at $m=0$, and for larger $K$ it is nonincreasing since $\alpha\le9\beta$. This proves $P_q\le t$ for all masks and $P_q\ge0$ for $n\le6$.

To get the stronger target bound when the load of $S$ is less than one, set $b=1-t$, $z_i=\min(w_i,b)$ and $E_0=\sum_i(w_i-b)_+$. If $F_q(W(S))=0$ then all rooted weights vanish. Otherwise
$$
F_q(W(S))-E_0=\sum_i z_i-b,\qquad
 v_{ij}\le(z_i+z_j-b)_+.
$$
The latter inequality follows by replacing each $e_i$ in its definition by the smaller $(w_i-b)_+$, and using $w_i+w_j\le W(S)<1$. For $b>0$, at fixed $\sum z_i$ the convex function $\sum_{i<j}(z_i+z_j-b)_+$ reaches a maximum at a point where all but one $z_i$ lie in $\{0,b\}$. This follows by moving two fractional coordinates in opposite directions to an endpoint and choosing the better of the two endpoints. With $m$ coordinates equal to $b$ and one fractional coordinate $\delta$, the sum is $\binom m2 b+m\delta$ when $m\ge1$. Both endpoints $\delta=0,b$ are bounded by $n((m-1)b+\delta)/2$, so the whole line segment is. If $m=0$, the claimed inequality holds since $\sum z_i\ge b$ in the case under consideration, with equality if this extreme point occurs. The case $b=0$ has all $z_i=0$. Consequently
$$
 \sum_{ij\ \mathrm{eligible}}v_{ij}\le \frac n2(F_q(W(S))-E_0).
$$
The positive part of $c-f(n-2)$ multiplied by $n/2$ is at most one by the finite table through $n=10$ and the tail sign. Also $\alpha E\le E_0$ because $2\alpha=1$. Dropping the negative terms from $P_q$ therefore gives $P_q\le F_q(W(S))$ whenever $W(S)<1$. The case $W(S)\ge1$ was the saturated bound. Hence $P_q\le F_q(W(B_{<q}))$ on all masks by monotonicity. Summing over roots shows that the slack $(W(B)-1)_+-\sum_q P_q(B)$ is nonnegative and nondecreasing along cost-ordered prefixes.

## Exact source calculation

For rank at most six, every nonfinal root sees all predecessors in $C_q$ because a later label can serve as a cost spare. The final root can omit only the penultimate label, since a larger predecessor can serve as spare for each earlier label. At ranks five and six even the penultimate label belongs to $C_q$: its cost is at most $(1-3/8)/2$ or $(1-4/8)/2$ respectively, and the sum of the other predecessor costs exceeds $3/8$ or $4/8$ respectively.

The following lists describe all relevant eligible-pair shapes. In each mask let $a,b,c,d,e,f$ denote the labels in increasing cost order as far as they are present. Edges are downward closed under decreasing their ordered endpoint indices.

- At rank three only the third root can have an eligible pair, and that pair is possible only when it sees both predecessors.
- At rank four with no omitted predecessor, the third root may have its sole pair, and the final root's edges can be any downward-closed family on its three predecessors. If $c$ is omitted at the final root, $2x_c+x_d>1\ge x_a+x_b+x_c+x_d$, so $x_c>x_a+x_b$. The pair $ab$ is eligible at the final root and then also at the preceding root.
- At rank five, the third root has $ab$ and the fourth root has $ab,ac$, with $bc$ optional. These assertions use two distinct other labels that cost at least as much as the two endpoints. At the final root $ab,ac$ are eligible by the same check. At least one of $ad,bc$ is eligible by comparing the two pair costs. If $bc$ is absent the graph is exactly the star $ab,ac,ad$ by downward closure. If $bc$ is present, the graph is the triangle on $a,b,c$ with an initial segment of the possible edges to $d$. In that case $bc$ is eligible at the fourth root too because its root cost is smaller.
- At rank six, the third and fourth roots have all pairs of their predecessors, using the two labels after the fourth root as spares. At the fifth root all pairs on the first four labels are eligible: for $cd$, use $x_f\ge x_d$ and $x_a+x_b>1/4\ge x_c$. At the last root every pair except possibly $de$ is eligible, since $ce$ is eligible by $x_d\ge x_c$ and $x_a+x_b>1/4\ge x_e$. Here $x_c\le1/4$ follows from the four labels costing at least $x_c$, and $x_e\le1/4$ follows from the other four costs exceeding $1/2$ in total.

For these shapes and every assignment of the four corner prices, [ThirdFloorSeventh.lean](ThirdFloorSeventh.lean) checks with exact rational arithmetic that $P=\sum_qP_q\ge W-2$ whenever $W>2$. The target estimate already proves nonnegativity on all masks of size at most seven. Ranks zero, one and two require only that nonnegativity.

## First-six slack and rank seven

For each six-label set $D$ with $R_D=1-x(D)\ge\max_{i\in D}x_i$, add to $P$ the term
$$
 [(W(D)-1)_+-P(D)]y_D H_{R_D}(B\cap E_D),
$$
where $E_D$ consists of labels skipped before the last member of $D$, and $H_R$ is the bounded-budget lower emptiness polynomial from [ParityHinge.md](ParityHinge.md). The guard makes every monomial feasible. On any target there is at most one true prefix payment, and it uses at most the available slack by prefix monotonicity. False terms are nonpositive. On a feasible mask of size at most seven every false term skips at most one label and vanishes. On such a mask of size seven the first six labels pass the guard using the seventh label, and their target hinge is recovered. The remaining root charge is nonnegative. Since the seventh price is at most one, the first-six hinge pays the source hinge of the full mask. No feasible mask has eight labels, by the strict cost cutoff.

For actual prime exponents the usual compatible moment transfer applies as in [MomentRoute.md](MomentRoute.md), with the subpower profile retained and the other nonzero prices in the class above after normalization. In particular the result applies with arbitrary subpower core prices when all nonzero external prices are at least one third and occur at primes above $M^{1/8}$. Lean checks the scalar target and source tables with `native_decide`. The proof of support, price interpolation, cost classification and slack recovery is given above.
