# Mixed prices near reciprocal mass one

Let $J=[1,M]\cap\mathbb Z$, let $I$ consist of $M$ consecutive positive integers, and assume $y\to\infty$, $w_p=0$ for $p\le y$ and $X(v)=\sum_p w_pv_p(v)$. Split positive prices into light prices $0<w_p\le1/2$ and unit prices $w_p=1$. Order all light labels first and then the unit labels by increasing prime. Fix $0\le t_0<1$, put $d=1-t_0$ and $u_p=\min(w_p/d,1)$, and for each unit label $q$ define
\[
 T_q=\sum_{p\prec q,\ pq\le M}u_p/p.
\]
If $\max_{q:w_q=1}T_q\le1+o(1)$, then uniformly over these prices and the shift,
\[
 \sum_{v\in J}(t_0+X(v)-2)_+
 \le \sum_{v\in I}(t_0+X(v)-1)_++o(M).
 \tag{1}
\]
In particular, for $t_0=0$ it suffices that $\sum_pw_p/p\le1+o(1)$. This condition is on weighted reciprocal mass. For $t_0=1$ the comparison holds for any $T_q$ by comparing total valuations: the source is at most $X$ and the target equals $X$.

**Corollary.** Under $t_0=0$ and $\sum_pw_p/p\le1+o(1)$, inequality (1) also holds when every nonzero price belongs to $[1/2,1]$.

## Proof

Replace exterior valuations by first-occurrence indicators. The average source loss is at most $\sum_{p>y}1/[p(p-1)]=o(1)$, and restoring powers on the target only increases its hinge. Write $r_p=1/p$, $Y_p=1_{p\mid v}$ and $W=\sum_p w_pY_p$.

The case $\sum_p u_pr_p\ge3-\sqrt3$ follows from the quadratic estimate for the canonical cap, as in the [proof for prices from $16/25$](ProductHinge_RU.md). For a shifted threshold normalize on each mask by $w_p=(w_p-d)_++du_p$. On the target,
\[
 (W-d)_+=\sum_p(w_p-d)_+Y_p+d\left(\sum_p u_pY_p-1\right)_+,
\]
and on the source,
\[
 (W-1-d)_+\le\sum_p(w_p-d)_+Y_p+d\left(\sum_p u_pY_p-2\right)_+.
\]
The first identity holds because a positive linear correction implies the presence of a label with $u_p=1$. The second relation follows from $1+d\ge2d$ and nonnegativity of the correction. The mean corrections on the two intervals differ by $o(1)$ by counting prime multiples. The quadratic bound for normalized prices from zero to one requires no positive lower price threshold. Henceforth assume $\sum_pu_pr_p<3-\sqrt3$.

Sum the load increments in label order. The [two-spare-prime argument](TieredSpares_RU.md) compares the increments of the light prefix since all prefix prices are at most $1/2$. It remains to compare the sum of the other increments, one for each unit label $q$.

Let $L=\sum_{p\prec q}w_pY_p$ and $V=\sum_{p\prec q}u_pY_p$. At $Y_q=1$ the source increment equals $(L-d)_+-(L-1-d)_+$ and the target increment equals $1-d+d\min(V,1)$. On the source,
\[
 (L-d)_+-(L-1-d)_+\le1-d+d(V-1)_+.
\tag{2}
\]
Indeed, if $V\ge2$ the right-hand side is at least one. If $V<2$, at most one present label has a positive correction $(w_p-d)_+$, so $L\le dV+1-d$. Now (2) follows from $L-d\le1-d+d(V-1)$ and $1-d\ge0$. These scalar steps are checked in `UnitAnchors.lean`.

Partition the compatible predecessors into $C_q=\{p\prec q:p^2q\le M\}$ and the remaining $D_q$. On a canonical row at most one label from $D_q$ can appear alongside $q$. Independently thin the present predecessors with probabilities $u_p$. Using $(N-1)_+\le\binom N2$ for integral $N$ gives
\[
 (V-1)_+\le\sum_{p\prec j\prec q}u_pu_jY_pY_j.
\]
On multiplication by $Y_q$ only compatible triples $pjq\le M$ need to be retained on the canonical side. On the target,
\[
 \min(V,1)\ge\sum_{p\in C_q}u_pY_p-\sum_{p\prec j,\ p,j\in C_q}u_pu_jY_pY_j
\]
by the second Bonferroni bound for the same thinning. Every monomial used here is compatible.

Write $B_q=\sum_{p\in C_q}u_pr_p$. The term $(1-d)Y_q$ is identical on both sides. After subtracting the target minorant, the mixed pairs between $C_q$ and $D_q$ contribute at most $d r_q B_q(T_q-B_q)$, and the double contribution of the internal pairs of $C_q$ is at most $d r_qB_q^2$. The target linear term is $d r_q B_q$. Thus the reciprocal mean of the increment difference is at most
\[
 d\sum_{q:w_q=1} r_q B_q(T_q-1)\le o(1).
\]
Here $\sum_{q:w_q=1}r_q$ and $\sup_q B_q$ are bounded by the total normalized mass. These costs refer to exact telescoping decompositions of the two functions.

The passage from reciprocal moments to interval means is uniform in the shift. For a compatible product $f$ of at most three distinct primes, each mean count of multiples differs from $1/f$ by at most $1/M$. For $f\le M^{1-\delta}$ the relative error is $O(M^{-\delta})$. The weighted reciprocal moment is bounded because the coefficient of each monomial is bounded by a constant times the product of its normalized prices. For boundary products $f>M^{1-\delta}$, fixing the other primes restricts the largest prime to a logarithmic exponent band of width $\delta$ with lower endpoint at least $(1-\delta)/3$. Mertens' estimate bounds its reciprocal mass by $O(\delta)+o_\delta(1)$. The remaining reciprocal masses are bounded, so the boundary error is $o(1)$ on taking the successive limits. This proves the comparison.

For the corollary, independently round each positive $w_p$ to $1$ with probability $2w_p-1$ and to $1/2$ otherwise. On each target row with fewer than two active occurrences all hinges are zero. With at least two, the threshold-one hinge is affine, so its rounding expectation equals its original value. Convexity bounds the canonical hinge by its rounding expectation. The random reciprocal mass has expectation at most $1+o(1)$ and variance at most $\sum_{p>y}p^{-2}=o(1)$. With probability $1-o(1)$ that mass is at most $1+o(1)$, when the theorem applies. On the other outcomes the canonical mean load is bounded by twice the original reciprocal mass, with uniform error $o(1)$. Their total contribution is $o(1)$. This proves (1) for every price in $[1/2,1]$ at the stated mass.
