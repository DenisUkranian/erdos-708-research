# A rank-seven hinge certificate for prices at most one half

Let a finite set of labels have costs $0<x_i\le1$ and prices $0\le w_i\le1/2$. A mask $B$ is feasible if $x(B)=\sum_{i\in B}x_i\le1$. Write $W(B)=\sum_{i\in B}w_i$. If each feasible mask has at most seven labels, there is one multilinear polynomial $G$ supported on nonempty feasible monomials such that
$$
G(B)\le (W(B)-1)_+\quad\text{for every mask},\qquad
G(B)\ge (W(B)-2)_+\quad\text{for every feasible mask}.
$$

## Rooted polynomial

Order labels by cost with a fixed tie-break. For each root $q$ of price $t=w_q$ define
$$
F(V)=(V+t-1)_+-(V-1)_+=\min(t,(V+t-1)_+).
$$
The predecessor roster is $C_q=\{i<q:3x_i+x_q\le1\}$. On a mask containing $q$ put $S=B\cap C_q$ and $n=|S|$. A triple $T\subseteq S$ is good if $3x(T)+2x_q\le2$. For a pair $P$ let $f_P=F(W(P))$. For a triple $T$ let $z_T=F(W(T))$ and $y_T=\frac13\sum_{P\subset T,\,|P|=2} f_P$. Pay
$$
P_q(B)=c(n)\sum_{\substack{P\subseteq S\\|P|=2}}f_P
       +d(n)\sum_{\substack{T\subseteq S\\T\text{ good}}}(z_T-\theta y_T)_+,
\qquad c(n)=\frac{6-n}{12}.
$$
For $t<2/5$ use $(d(n),\theta)=((6-n)/10,1)$, and for $t\ge2/5$ use $((6-n)/9,3/2)$. Without $q$ the payment is zero. The values $f_P,z_T,y_T$ depend only on the indicated labels and the fixed root, so the affine prefactors couple each pair or triple with at most one extra roster label. The support is feasible because a pair or good triple with one roster label costs at most $1-x_q$. The root payment is nonnegative when $n\le6$.

## Target upper bound

The following rootwise upper bound allows all prices in $[0,1]$. Put $f=F(W(S))$. Every $f_P,z_T$ lies in $[0,f]$. If $n\ge6$, both prefactors are nonpositive, and $P_q\le0$. For $n\le5$, replace $(z_T-\theta y_T)_+$ by its upper bound $z_T-y_T\ge0$. For fixed $n$ the sum of positive coefficients after grouping the pair terms is
$$
 d(n)|\mathcal T|+\sum_P\bigl(c(n)-d(n)\deg_{\mathcal T}(P)/3\bigr)_+.
$$
Here $\mathcal T$ is the good-triple collection. Adding a triple increases the first term by $d(n)$ and reduces each of its three pair summands by at most $d(n)/3$. Thus the display is bounded by its value for all triples, which is $\max(c(n)\binom n2,d(n)\binom n3)$. This is at most one for $n\le5$ in the low-root band and $n\le4$ in the high-root band. The resulting payment is at most $f$. The coefficient claims also hold when no triples exist.

For $n=5$, $t\ge2/5$, enlarge the nonnegative residual sum to all triples. Each pair lies in three triples, so the enlarged payment is
$$
\sum_{|T|=3}\left(\frac{y_T}{12}+\frac{(z_T-3y_T/2)_+}{9}\right).
$$
If $W(S)\ge1$, then $f=t$. Write $p=W(T)$. If all constituent pairs have load at most one, Jensen's inequality gives $y_T\ge(2p/3+t-1)_+\ge(2z_T+t-1)/3$. The second bound follows from $p=z_T+1-t$ if $0<z_T<t$, from $p\ge1$ if $z_T=t$, and from $t\le1$ if $z_T=0$. If a constituent pair has prices $a,b$ with $a+b\ge1$, its pay is $t$. The other two pay at least $F(a)+F(b)\ge a+b+2t-2\ge2t-1$ by monotonicity and $a,b\le1$. Thus $y_T\ge t-1/3\ge(2z_T+t-1)/3$ also in this case. For every triple the summand is at most
$$
\max\{t/12,z_T/9-y_T/12\}
\le\max\{t/12,(t+1)/36\}\le t/10.
$$
The ten triples therefore pay at most $t$.

If $V=W(S)<1$, the sums $\sum_P f_P$ and $\sum_T z_T$ are convex functions of the five prices on the simplex of total $V$, since their individual predecessor loads are at most $V$. Each sum is bounded by its maximum at a vertex of this simplex. At a vertex all the load $V$ is on one label, which belongs to four pairs and six triples, and all other pairs and triples have zero pay. Thus the sums are at most $4f$ and $6f$, respectively, so the ungrouped payment is at most $4f/12+6f/9=f$.

Thus $P_q(B)\le F(W(B_{<q}))$, since $F$ is increasing. Summing over roots gives $P=\sum_q P_q\le (W(B)-1)_+$ and the slack $(W-1)_+-P$ is nondecreasing along cost-ordered prefixes.

## Source masks through rank six

At rank at most four the source hinge vanishes and the root payments are nonnegative. At rank five the last three roots have at least the first two labels in their rosters. Indeed at least three other labels cost at least the second label. Here $2\le n\le4$ at each of these roots, so $c(n)\binom n2\ge1/3$. Any pair at these roots with its root has price at least $W(B)-1$ because the two remaining prices are at most one half. Its pay $f_P$ is at least $(W(B)-2)_+$ as the predecessor pair has price at most one. These three roots suffice.

For a feasible six-mask, name its labels $1,\dots,6$ in cost order. At root 3 both predecessors are eligible, so the root pays $(A-1)_+/3$, where $A=w_1+w_2+w_3$. At each of roots 4, 5 and 6, the first three labels are eligible and form a good triple. Among the five labels other than the root their three costs are the smallest, so their sum is at most three fifths of the residual budget. At least three of the five cost at least $x_3$, proving eligibility.

In a root with $n=3$ keep the first triple. At root 5, if $n=4$, keep the three triples containing label 1. Twice the sum of the two omitted costs (one predecessor and label 6) is at least the triple cost. At root 6, if $n=4$, the excluded predecessor costs more than one third of the residual budget. Thus the sum of all four roster costs is less than two thirds of that budget and all four triples are good. At root 6 with $n=5$, any two bad triples intersect in at least two labels. If they intersect in just one, their combined cost is at most the residual budget plus the cost of that one label, at most four thirds of the residual budget, a contradiction. Such a collection on five labels has at most four triples. To see this, take two of them, relabeling as $123,124$. Each additional triple contains $12$ or equals $134$ or $234$. If one of the latter is present then $125$ is excluded. Thus there are at least six good triples, and we can keep six including $123$.

Let $u=W(B)-2$. For $u<0$ nonnegativity suffices. For a late root of price $t$, let $g$ be the count of kept triples and set
$$
r=(u-1/2)_+,\quad m=\min(t,u),\quad z=\min(t,A+t-1),\quad
d'=\min\bigl(d(n),3c(n)/(\theta(n-2))\bigr).
$$
Every pair pays at least $r$ and every triple at least $m$, by bounding the price of its complement in $B$ by $3/2$ or $1$, respectively. The first triple pays $z\ge m$. Each pair belongs to at most $n-2$ kept triples. Decrease the nonnegative triple coefficient to $d'$, discard the other triples and then drop the positive part in the retained triple terms. This leaves a nonnegative pair coefficient for each pair, with total $c(n)\binom n2-\theta d'g$ and individual coefficient at least $c(n)-\theta d'(n-2)/3$. The three pairs of the first three labels have combined value at least $2A+3t-3$. Hence the payment is bounded below by
$$
J(t,A,u;n,g)=d'g\,m+d'(z-m)
 +\bigl(c(n)\tbinom n2-\theta d'g\bigr)r
 +\bigl(c(n)-\theta d'(n-2)/3\bigr)(2A+3t-3-3r)_+.
$$

The scalar inequality is
$$
\frac{(A-1)_+}{3}+\sum_{i=4}^6 J(t_i,A,u;n_i,g_i)\ge u,\qquad
u=A+t_4+t_5+t_6-2\ge0.
$$
One has $1/2\le A\le3/2$, $0\le t_i\le1/2$ and the six combinations from $(n_4,g_4)=(3,1)$, $(n_5,g_5)\in\{(3,1),(4,3)\}$, $(n_6,g_6)\in\{(3,1),(4,4),(5,6)\}$. The expression is affine on the closed cells cut out by the domain boundaries, $A=1$, $t_i=2/5$, $u=1/2$, $t_i=u$, $2A+3t_i=3$, and $A+3\sum_{j\ne i}t_j=9/2$. The last two are boundaries of the final positive part, with $r=0$ and $r=u-1/2$. There are 23 planes. Each vertex of every cell is an intersection of four independent planes. The exact rational enumeration in [check_low_rank_seven.py](check_low_rank_seven.py) retains 168 vertices satisfying the domain bounds. It checks all six shape combinations and both possible bands at a band boundary, comprising 2,592 inequalities with minimum gap zero. The Lean kernel checks the inequalities again on the enumerated vertex list in [LowRankSeven.lean](LowRankSeven.lean).

## Restoring the first six labels

For each six-set $D$ with $1-x(D)\ge x_{\max D}$, add the monomial $y_D$ times the prefix slack $(W(D)-1)_+-P(D)$ and the lower emptiness polynomial of [ParityHinge](ParityHinge.md) on the skipped labels before $\max D$, with remaining budget $1-x(D)$. All monomials remain feasible. A false prefix contributes nonpositively on any target mask, and the one true prefix, if present, pays no more than the full target slack. On a feasible mask of at most seven labels a false prefix can skip at most one present label and therefore pays zero. On a rank-seven feasible mask the actual first six pass the guard, their full slack is restored, and the seventh root is nonnegative. Dropping its price costs at most one half, so $(W(D)-1)_+\ge(W(B)-2)_+$. Ranks at most six retain their bound.

At zero core load this gives the hinge comparison for external primes $p>M^{1/8}$ with all prices at most $1/2$, by the moment transfer in [MomentRoute.md](MomentRoute.md). The direct modulus count in [CubicHeavyThirdLight.md](CubicHeavyThirdLight.md), with rank seven and the cutoff $M^{1/8}$, gives a shift-uniform dual bound $2n+O(M/\log M)$ for this class. After scaling it also gives the comparison at normalized threshold $d\in(0,1]$ when each external price is at most $d/2$.
