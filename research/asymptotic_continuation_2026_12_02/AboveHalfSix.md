# A rank-six certificate with a price floor of 59/100

Assume all feasible masks have cardinality at most six and every positive price is at least 59/100. Then there is a polynomial with admissible support that pays the source hinge $(W-d-1)_+$ on every feasible mask and lies below the target hinge $(W-d)_+$ on every mask, for all $d$ between zero and one. Delete zero-price labels. It suffices to prove this at $d=1$, because the usual clipping $w_i'=\min(w_i/d,1)$ only increases the retained prices. The case $d=0$ is linear.

## The rooted pair polynomial

Fix cost-ascending order. At a root $q$ only use preceding labels $p$ with $2x_p+x_q\le1$. On a mask let $S$ be the set of such labels and put $u_p=(w_p+w_q-1)/w_q$ for $p$ in $S$. The floor makes these numbers nonnegative and they are at most one. The root charge is

$$
w_q\left[\frac23\sum_{p\in S}u_p-\frac13\sum_{\{p,r\}\subseteq S}u_pu_r\right].
$$

It has feasible support. With $K$ the number of successes of independent Bernoulli trials of parameters $u_p$, the bracket equals the expectation of $K(5-K)/6$. At each integer $K$ this lies below the nonempty indicator, so the bracket lies below $\min(1,\sum_{p\in S}u_p)$. The latter, multiplied by $w_q$, lies below the true increment of the target hinge. Indeed the sum of the nonnegative terms $w_p+w_q-1$ lies below $(W_{<q}+w_q-1)_+$. Sum these rooted charges to obtain a polynomial $P$ below the target hinge on every mask. Its slack from the target hinge increases along a chain of cost-ascending prefixes, since each increment pays no more than the true increment.

On feasible masks every predecessor is eligible at all roots except the largest and the largest excludes at most its immediately preceding label. Moreover every root charge is nonnegative through five eligible predecessors, by the sign of the quadratic in $K$. In particular all roots are nonnegative on every feasible mask of cardinality at most six.

## Rank at most five

Fix a mask of size at most five and fix whether its largest root omits the penultimate label. At each root of price $t$, write $\delta_i=1-w_i$ for the eligible preceding prices and $k$ for their number. The root charge equals

$$
\frac{t k(5-k)}6 + \frac{k-3}3\sum_i\delta_i - \frac{1}{3t}\sum_{i<j}\delta_i\delta_j .
$$

In each predecessor price this is affine, and in $t$ it is concave. Thus the difference $P(B)-(W(B)-2)$ is separately concave. Its minimum on the price box is attained at a corner, by minimizing successively in the price coordinates. AboveHalfSix.lean checks every corner for both last-root patterns and every rank up to five. All corners have nonnegative difference. The nonnegative rooted charges handle masks of price sum at most two.

## Rank six by an extra guarded prefix

For every five-set $D$ whose total cost plus its maximum cost is at most one, let $R_D=1-x(D)$, let $E_D$ consist of the labels before the last member of $D$ and outside $D$, and take the residual ordered lower-emptiness polynomial $H$ from GuardedSpan.md. Add to $P$ the terms

$$
[U(D)-P(D)]y_D H_{R_D}(B\cap E_D),
\qquad U=(W-1)_+.
$$

All charges before $H$ are nonnegative because $P$ is a target minorant. Its support stays feasible because the guard ensures that every label in $E_D$ costs at most $R_D$. On each target mask at most one term for a true prefix can contribute positively, and that true prefix's slack is bounded by the whole slack. False prefix terms contribute at most zero. This leaves a target minorant.

On a source of rank at most five the additional sum is nonnegative. On a feasible source $B$ of rank six, its true first five labels pass the guard thanks to the sixth and last label. A false term anchored on five labels can skip at most one present label. A singleton has exact residual lower-emptiness zero when it costs at most the guard budget, so all false terms vanish. The modified polynomial therefore pays the full target hinge of the first five labels, plus a nonnegative root charge at the last label. Dropping the last label costs at most one in price, and the target hinge of the first five labels is at least the source hinge of $B$.

The Lean file checks the exact price-box corners and the integer quadratic bound. The separate concavity, rootwise comparison and guarded extension are the written arguments above. This theorem only treats the stated price floor and does not supply the unrestricted mixed-parity comparison.
