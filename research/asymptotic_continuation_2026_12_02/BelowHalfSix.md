# A rank-six certificate for prices at most one half

Assume every feasible mask has cardinality at most six and every label price is in $[0,1/2]$. Then a polynomial with admissible support lies below $(W-1)_+$ on every mask and lies above $(W-2)_+$ on every feasible mask. The result is at the normalized threshold one. A threshold $d$ in $(0,1]$ can be treated by clipping to that normalized threshold if all original prices are at most $d/2$.

## A rooted increment at low prices

Order labels by increasing cost, with fixed tie-breaks, and set $U(W)=(W-1)_+$. For each root $q$, its target increment is $F_q(V)=U(V+w_q)-U(V)$ with $V$ the load on its predecessors. This is nonnegative and nondecreasing. Let $C_q=\{p<q:3x_p+x_q\le1\}$. On a mask containing $q$ put $S=C_q\cap B$ and $n=|S|$. Pay at this root the polynomial
$$
P_q(B)=\frac{5-n}{6}\sum_{\{p,r\}\subseteq S}F_q(w_p+w_r).
$$
Set its value to zero without $q$. Every monomial uses $q$ and at most three of its eligible predecessors so fits the budget.

Here is the target bound, including masks with arbitrarily large $n$. For any set $S$ of at least two eligible predecessors, the average $F_q(w_p+w_r)$ over its unordered pairs is at most $F_q(W(S))$ by monotonicity. For every integer $n\ge2$ one has
$$
\frac{5-n}{6}\binom n2\le1.
$$
When $n$ is at most five the multiplier is nonnegative. When $n$ exceeds five, the polynomial is nonpositive. At ranks zero and one its sum is zero. Thus $P_q(B)\le F_q(W(S))\le F_q(W_{<q}(B))$ on every mask. The same coefficient inequality says that $(5-n)/6$ is the lower linear interpolant to $1/\binom n2$ at consecutive nodes 3 and 4, for integers $n\ge2$. Its upper-bound property and its nonnegative sign through $n=5$ are separate facts. Consequently $P=\sum_q P_q$ has a nondecreasing slack $U-P$ along cost-ascending prefixes, and its individual root payments are nonnegative on all masks of cardinality at most six.

## Source masks up to rank five

For a feasible mask of rank at most four, the source hinge vanishes and $P$ is nonnegative. For a feasible mask $B$ of rank five, write its costs in ascending order. Any of the last three labels $q$ sees its first two labels as eligible predecessors: there are three other labels with costs at least the second cost and the whole cost is at most one. Thus each of these three roots has $2\le n\le4$. The multiplier $(5-n)\binom n2/6$ is $1/2,1,1$ in these cases.

If the source hinge $L=(W(B)-2)_+$ is positive, then each triple of $B$ has price sum at least $W(B)-1$ since its complement has two prices of at most one half. Also $w_p+w_r\le1$. It follows that
$$
F_q(w_p+w_r)=(w_p+w_r+w_q-1)_+\ge L
$$
for every pair used at these roots. Each of the last three payments is therefore at least $L/2$. The other roots are nonnegative. If $L=0$, nonnegativity suffices.

## Rank six via the first five labels

Add the guarded first-five slack selector, using the residual lower-emptiness polynomial $H_R$ and the same support test as in AboveHalfSix.md. For each five-set $D$ with $x(D)+\max_{i\in D}x_i\le1$, take
$$
[U(W(D))-P(D)]y_D H_{1-x(D)}(B\cap E_D),
$$
where $E_D$ consists of the skipped labels earlier than the last member of $D$. This does not overpay a target mask: at most one true first-five prefix charges, its slack is at most the whole target slack, and all false terms are nonpositive.

On a source of rank at most five no false term occurs. On a feasible source of rank six, the true first five pass the guard and each false prefix can skip at most one present label. A singleton has zero residual lower-emptiness value, so all false terms vanish. The first five now pay their entire target hinge and the sixth root payment is nonnegative. Dropping the sixth price decreases the target hinge by at most one half and therefore gives at least the required source hinge.

BelowHalfSix.lean checks the multiplier inequalities, the scalar three-price bound and the two-cheap-predecessor cost inequalities. The polynomial support, the prefix slack comparison and the extension to rank six are the written proof above.
