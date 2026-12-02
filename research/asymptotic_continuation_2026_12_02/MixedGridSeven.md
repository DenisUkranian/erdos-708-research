# Mixed rank seven on the sixth grid

Let a finite set of labels have costs $1/8<x_i\le1$ and prices
$$
w_i\in\{0,1/6,1/3,1/2,2/3,5/6,1\}.
$$
A mask is feasible if it has cost at most one. For every $d\in[0,1]$ there is one polynomial supported on nonempty feasible monomials such that
$$
G(B)\le (W(B)-d)_+ \quad\text{for every }B,
\qquad G(B)\ge (W(B)-d-1)_+\quad\text{for feasible }B.
$$
For example this includes arbitrary mixtures of the two prices $1/6$ and $5/6$. The cost condition bounds the feasible rank by seven.

## Rooted construction at threshold one

In fact the threshold-one construction works on every grid $\{0,1/j,\ldots,1\}$ with $1\le j\le6$. Use the rooted charge and the source cost shapes in [ThirdFloorSeventh.md](ThirdFloorSeventh.md), with the coefficient rows below. The rows are independent of the price grid.

| Root price $t$ | $\alpha$ | $\beta$ | $c$ | $f$ | $g$ | $h$ |
|---|---:|---:|---:|---:|---:|---:|
| $0<t<1/3$ | $1/3$ | $1/15$ | $3/10$ | $1/15$ | $1/15$ | $0$ |
| $1/3\le t<1/2$ | $1/2$ | $1/5$ | $671/3420$ | $137/4560$ | $7/684$ | $13/684$ |
| $1/2\le t<13/20$ | $1/2$ | $1/6$ | $1423/6840$ | $89/3420$ | $593/13680$ | $137/13680$ |
| $13/20\le t\le4/5$ | $1/2$ | $41/228$ | $59/304$ | $83/3420$ | $1133/13680$ | $13/1710$ |
| $4/5<t\le1$ | $1/2$ | $1/6$ | $0$ | $0$ | $0$ | $0$ |

A zero-price or absent root has zero charge. For clarity, order labels by cost and fix a present root $q$ of price $t$. Let $S$ be the present predecessors with $2x_i+x_q\le1$, $n=|S|$, and call a pair $ij$ of these predecessors eligible if $2(x_i+x_j)+x_q\le1$. Set $F(V)=\min(t,(V+t-1)_+)$, $e_i=\min(t,2(w_i+t-1)_+)$, $E=\sum_{i\in S}e_i$, and $v_{ij}=(F(w_i+w_j)-e_i-e_j)_+$. The charge is
$$
P_q=\alpha E-\frac{\beta}{t}\sum_{\{i,j\}\subset S}e_i e_j
+\sum_{ij\ \mathrm{eligible}}v_{ij}\left(c-f(n-2)-\frac{g}{t}(E-e_i-e_j)\right)
-h\sum_{\{ij,ik\}\ \mathrm{eligible}}\frac{v_{ij}v_{ik}}{t-e_i}.
$$
The last sum is over unordered pairs of distinct edges sharing the unique vertex $i$, and a term with denominator zero has value zero. Each monomial is feasible because either it uses at most two roster labels with the root, or it uses one eligible pair with one roster label or with another eligible pair. The eligible pair costs at most half the budget remaining after the root.

The target proof in [ThirdFloorSeventh.md](ThirdFloorSeventh.md) applies with the new rows. Its finite tests depend only on the coefficients. In detail, take each roster label heavy independently with probability $e_i/t$ and activate each eligible edge between two light labels with conditional probability $(v_{ij}/t)/[(1-e_i/t)(1-e_j/t)]$, independently given the heavy labels. The ratio is at most one by $F\le t$, and a zero denominator has zero activation. If $k$ vertices are heavy, $m$ edges are active, and $o$ pairs of active edges meet, the expectation of
$$
\alpha k-\beta\binom k2+(c-f(n-2)-gk)m-ho
$$
equals $P_q/t$. The [Lean replay](MixedGridSeven.lean) checks that this score is at most one for $n\le10$ and at least zero for $n\le6$, using the bounding values of $o$ from balanced degrees and from summing the maximum degree estimate. The inequalities $c\le8f$ and $\alpha\le9\beta$ give the upper tail for $n>10$ by discarding the nonpositive edge terms and using the pure heavy score. For a nonsaturated roster of load $V<1$ put $E_0=\sum (w_i+t-1)_+$. The same convex bound on the eligible pair sum gives $\sum v_{ij}\le (n/2)(F(V)-E_0)$ whenever $F(V)>0$, and all weights vanish if $F(V)=0$. All rows have $2\alpha\le1$ and $(c-f(n-2))_+n/2\le1$, as checked through $n=10$ and by the same tail sign beyond. Dropping the negative terms proves $P_q\le F(V)$, which is at most the true target marginal over all present predecessors. Thus $P=\sum P_q$ is below the target hinge, with nonnegative slack nondecreasing along cost-ordered prefixes.

## Exact source calculation at threshold one

For each source mask with up to six labels, its counts and eligible graphs lie in the list proved in the source calculation of [ThirdFloorSeventh.md](ThirdFloorSeventh.md). These geometry statements use only $x_i>1/8$, the fixed cost order, and the budget. The Lean replay runs all $j=1,2,3,4,5,6$ and all vectors of price numerators in $\{0,\ldots,j\}$ for each listed shape. It checks $P\ge W-2$ whenever the sum of the price numerators exceeds $2j$. Source nonnegativity for $W\le2$ follows from the deterministic score bound above, as every root has at most five predecessors. The two smaller ranks also follow from nonnegativity.

Use the same guarded first-six slack correction as [ThirdFloorSeventh.md](ThirdFloorSeventh.md). For every six-set $D$ with remaining budget $R_D=1-x(D)\ge x_{\max D}$, add
$$
[(W(D)-1)_+-P(D)]y_D H_{R_D}(B\cap E_D),
$$
where $E_D$ contains the labels skipped before its last label and $H_R$ is the lower emptiness polynomial of [ParityHinge.md](ParityHinge.md). All monomials fit. On a target at most one true prefix contributes and its coefficient fits the monotone slack. Other terms are nonpositive. A false prefix on a feasible source skips at most one label, which fits the residual budget, so contributes zero. At rank seven the actual first six pass the guard, their full slack is recovered, and the final root charge is nonnegative. Their target hinge therefore pays the full source hinge, since the seventh price is at most one.

## Every threshold on the original sixth grid

For $d=0$ use the linear load $W$. For $d=j/6$ with $j\in\{1,\ldots,6\}$, write $w_i=d\min(w_i/d,1)+(w_i-d)_+$. The normalized prices lie on the $j$-th grid. Multiply their threshold-one certificate by $d$ and add the linear remainder. As in [MixedRankSix.md](MixedRankSix.md), this gives the exact target upper bound. The source lower bound is $R+d(V-2)_+\ge(W-2d)_+$, where $R$ and $V$ are the sums of the linear remainders and normalized weights.

For $d$ between two consecutive sixth-grid thresholds, take the convex interpolation of the endpoint polynomials. For every fixed mask, $W(B)$ lies on the sixth grid, so the target hinge is affine throughout this interval of $d$. The stronger source hinge $(W-2d)_+$ is convex in $d$. The same interpolation therefore proves both inequalities and the stronger lower bound at every threshold.

## Arbitrary real prices at low thresholds

The same cost geometry admits arbitrary real prices $w_i\in[0,1]$ when $0\le d\le1/2$. For $d=0$ take $W$. For positive $d$, normalize $w_i=r_i+d v_i$ with $v_i=\min(w_i/d,1)$ and $r_i=(w_i-d)_+$. Round each normalized price down to $u_i=\lfloor6v_i\rfloor/6$. Let $U$ and $V$ be the two normalized loads, and let $R$ be the sum of remainders on a mask. Make the polynomial $R+dG_1(u)$ using the explicitly constructed threshold-one grid certificate. Since $U\le V$, it is bounded above by $R+d(V-1)_+=(W-d)_+$.

On a feasible mask with at most six labels, the loss $V-U$ is at most one. The lower bound is $R+d(U-2)_+$, which is at least $(W-d-1)_+$ because $d[1+(V-U)]\le1$. To see this, its value is nonnegative and at least $R+d(U-2)=W-d-1+[1-d(1+V-U)]$.

On a feasible mask of size seven, let $D$ be the cost-ordered prefix of size six and let $q$ be the last label. The grid construction pays at least $(U(D)-1)_+$ there, as proved by first-six slack recovery. Hence $R+dG_1(u)$ is nonnegative and is at least
$$
R+d(U(D)-1)
= W-d-1+\left[ 1-d\{V(D)-U(D)+v_q\}\right].
$$
The bracket is nonnegative as $V(D)-U(D)\le1$, $v_q\le1$, and $d\le1/2$. This proves the arbitrary-price corollary.

## Arithmetic consequence

Take costs $x_p=\log p/\log M$ on the external simple prime occurrences. For prices on the sixth grid supported on $p>M^{1/8}$, an arbitrary subpower core is allowed, with zero intervening prices. The moment transfer in [MomentRoute.md](MomentRoute.md) applies just as for the one-third floor, because the certificate works at every residual threshold. Lean checks the finite score inequalities and the source grid with `native_decide`. The source evaluation clears the common denominator $13680\cdot60\cdot j$. The independent [integer replay](check_mixed_grid_seven.py) checks 458,074 source cases with positive excess. For arbitrary prices, the low-threshold corollary applies conditionally in that transfer whenever the effective core load is at least one half, so that the residual threshold is at most one half. The support, target transfer, geometry and threshold interpolation are written proofs.
