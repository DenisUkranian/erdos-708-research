# Exact mixed-price certificates for either fixed source parity

Let labels have arbitrary costs $0<x_i\le1$ and prices $0\le w_i\le1$. Feasibility is $x(B)\le1$. Fix $0\le d\le1$ and a parity $\sigma\in\{0,1\}$. There is a single polynomial $G_\sigma$ supported on feasible monomials with
$$
G_\sigma(B)\le (W(B)-d)_+ \quad\text{for every }B,
\qquad
G_\sigma(B)\ge (W(B)-d-1)_+
\quad\text{if }x(B)\le1\text{ and } |B|\equiv\sigma\pmod 2 .
$$
There is no rank restriction and the target masks need not have the specified parity. In particular the desired two-hinge comparison holds for any matching feasible-moment probability laws whose source law is supported on feasible masks of a single parity.

## A bounded-budget emptiness polynomial

For a collection of labels all costing at most $R$, there is a polynomial $H_R$ supported on masks of cost at most $R$ with constant term 1 and $H_R(B)\le1_{B=\varnothing}$ for all $B$. On a feasible nonempty mask $S$ it equals 0 except that it may equal $-1$ if $|S|$ is even and $x(S)+\min_{i\in S}x_i>R$.

For a proof, order names by decreasing cost with a tie-break. Expand the nonempty indicator into a subset tree. The term at a nonempty node $E$ is $(-1)^{|E|-1}y_E$ times the product of absent indicators of the names later than the last name in $E$. Writing this product as one minus the nonempty indicator on those later names gives its monomial and one child for each later name. Discard an even node before writing its monomial whenever $x(E)+\min_{i\in E}x_i>R$, and expand every other node. Discarded terms are nonpositive, so this is an upper bound on the nonempty indicator. Every singleton fits by hypothesis. A retained even node and its positive children fit by its test. An even node itself is retained only if it passes that test. This proves admissible support. One minus the resulting upper polynomial is $H_R$.

On a feasible mask $S$ a discarded tree term can be nonzero only when $E\subseteq S$ and no member of $S$ lies later than the smallest member of $E$ in decreasing-cost order. Any omitted member of $S$ would then cost at least $\min_{i\in E}x_i$, contradicting the budget if $E$ is a proper subset. Thus the only possible discrepancy is one even node $E=S$, giving the claimed value $-1$. When the underlying collection is empty take $H_R=1$.

## Guarded prefixes and alternating charges

Order the full label universe by increasing cost, with fixed tie-breaks. Set $f(V)=(V-d)_+$ and $F_q(V)=f(V+w_q)-f(V)$. This function is nondecreasing and lies in $[0,w_q]$. Pay the baseline $F_q(0)y_q$ at every root.

For every nonempty set $D$ of predecessors of $q$ with $|D|\equiv\sigma\pmod2$, consider pretending that $D$ is an initial prefix of the predecessors present in the mask. Write $r=\max D$ in the fixed order and let $E(q,D)$ contain all names strictly before $r$ that were skipped by $D$. Its labels must be absent for a true prefix. Define $R=1-x(D)-x_q$. Use the term only if $R\ge0$ and every forbidden label in $E(q,D)$ costs at most $R$. Its contribution is
$$
y_{D\cup\{q\}}
\bigl(F_q(W(D))-F_q(W(D^-))\bigr)
H_R(B\cap E(q,D)),
$$
where $D^-$ deletes the last two labels of $D$, or all labels if $|D|=1$. Expand $H_R$ on the forbidden coordinates. The budget guard ensures this is a valid lower bound on the prefix indicator, and that every expanded monomial is feasible. The coefficient before $H_R$ is nonnegative.

For a target mask all the true terms telescope over the lengths of the prescribed parity, and the sum of the true coefficients at a root is at most $F_q(W_{<q})$. Every other term is at most zero because its forbidden set is nonempty. Sum over roots to prove the target bound.

For a feasible source mask of the prescribed parity, every true charged prefix passes the guard. Unless $q$ is the last source label and $D$ is its entire predecessor list, there is an unused source label later than $r$ and of cost at least that of each forbidden label. The exceptional full prefix would have length $|B|-1$ and is never charged.

There are also no negative false-prefix contributions. Such a contribution could occur only when the skipped set $S=B\cap E(q,D)$ is nonempty and even, with $x(S)+\min x(S)>R$. Any source label outside $D\cup S\cup\{q\}$ would come after $r$, so would cost at least $\min x(S)$ and violate feasibility. Thus $q$ is last and $|B|=|D|+|S|+1$. This contradicts $|D|\equiv |B|\pmod2$.

The only missing true increments are therefore at roots with source indices $j\equiv\sigma\pmod2$, whose final prefix length is not charged. The first root has no missing increment. For each other such root the missing amount is
$$
 f(W_j)-f(W_{j-1})-f(W_{j-2}+w_j)+f(W_{j-2}),
$$
where $W_i$ is the sum of the first $i$ source prices in cost order. This is the mixed second difference at the consecutive pair $(j-1,j)$. It is nonnegative, at most one, and zero unless $d$ lies strictly in $(W_{j-2},W_j)$. The consecutive pairs for this parity are disjoint, so their load intervals have disjoint interiors. At most one loss is nonzero. The paid sum is also nonnegative, giving the desired source hinge with threshold $d+1$.

## Different parity schedules at different roots

Call a feasible mask of size at least two a boundary mask if its cost plus the cost of its penultimate label exceeds one. It is enough that, for each possible last label $q$, all boundary source masks with last label $q$ have the same parity. Choose that parity as the schedule at $q$. On a source mask away from the boundary, no negative false prefix can occur: the omitted set in such a prefix must fit with a spare label costing at least its minimum. The full final prefix also passes the guard because every forbidden label costs at most the penultimate label. For a boundary source mask, the schedule at its last root has the right parity. The guards and false-prefix argument at earlier roots require no agreement of parities.

It remains to bound the sum of the true losses when different roots choose different schedules. Each is a mixed difference at an adjacent pair, and there can be at most two nonzero ones, at consecutive indices $j,j+1$. If there are two, then $W_{j-1}<d<W_j$. The loss at $j$ is at most $W_j-d$ because the earlier linear hinge terms before $W_{j-1}$ vanish. The loss at $j+1$ is at most $d-W_{j-1}$ by writing its two nonzero linear terms after $W_j$ and using the positive part of the remaining term. Thus the sum is at most $w_j\le1$. This supplies one target polynomial with the stated source bound.

## Limit of the result

A fixed convex combination of the two global schedules does not solve the general case. Use one last label $q$ of cost $1/10$, nine other labels of cost $1/10$ preceding $q$ in the tie-break, and ten labels of cost $9/100$. Give every label price $9/20$, and set $d=1$. The mask consisting of $q$ and the first group has rank ten and cost one. The mask consisting of $q$ and the second group has rank eleven and cost one. Both have last label $q$.

For this example the root increment $F_q$ at one, two and three previous labels is $0,7/20,9/20$, after which it is constant. The correct parity certificates on the two masks give $3.40$ and $3.60$, respectively. For the wrong schedule on the first mask there are $\binom82=28$ false prefixes of size three, each costing $9/20$, so its value is $3.15-28(9/20)=-9.45$. On the second mask the wrong schedule has nine false prefixes of size two costing $7/20$ and $\binom93=84$ of size four costing $1/10$. Its value is $3.85-9(7/20)-84(1/10)=-7.70$. These false terms all occur at the last root and pass the budget guard. Their omitted sets have even rank and exhaust the residual budget. Other false terms have zero coefficient. Thus a mixture with weight $\lambda$ on the even schedule must satisfy both $3.40\lambda-9.45(1-\lambda)\ge2.50$ and $-7.70\lambda+3.60(1-\lambda)\ge2.95$, which is impossible.

The two certificates share the same target hinge. A different common certificate for mixed-parity boundary masks remains open. The Lean file checks the sign, support interval, and budget for the paired increments. The ordered expansion and its budget argument are written above.
