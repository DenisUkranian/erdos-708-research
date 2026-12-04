# Arbitrary external prices between three quarters and one

**Theorem.** Suppose $M\to\infty$, $\log y=o(\log M)$, $0\le w_p\le1$ for $p\le M$, and
$$
 p>y\implies w_p=0\quad\text{or}\quad 3/4\le w_p\le1.
$$
Set $X(n)=\sum_{p\le M}w_pv_p(n)$. For every interval $I$ of $M$ consecutive positive integers and every $0\le t_0\le1$, uniformly in the shift and prices,
$$
 \sum_{n=1}^M(t_0+X(n)-2)_+\le\sum_{b\in I}(t_0+X(b)-1)_+ +o(M).
$$
There is no upper bound on the reciprocal mass of the active support. At $t_0=0$ the dual objective for any $A\subseteq[1,M]$ of size $n$ is at most $2n+o(M)$ for every price vector satisfying the stated hypothesis. An arbitrary source need not have an optimal vector in this price class.

## Comparison at a fixed small-prime profile

First construct certificates on the external support $P$ with zero core load, then transfer them conditionally on the small-prime profile. Give $p$ the cost $x_p=\log p/\log M$ and reciprocal weight $r_p=1/p$. Write $W(B)=\sum_{p\in B}w_p$. Increasing $y$ to $\max(y,\log M)$ ensures $\max r_p=o(1)$. Use monomials $y_E=1_{E\subseteq B}$ with $\sum_{p\in E}x_p\le1$, and define the reciprocal functional by $\mathcal R(y_E)=\prod_{p\in E}r_p$. Put $u=3-\sqrt3$, $a=3/4$.

**Large weighted mass.** If $m=\sum w_pr_p\ge u$, select $P'\subseteq P$ of mass $m'\in[u,u+\max r_p]$. Given any mask, retain each present $p\in P'$ independently with probability $w_p$, and let $N$ be the number retained. Concavity of the cap and the integer inequality $\min(k,2)\ge k-\binom k2/3$ give
$$
 \min(W,2)\ge \sum_{p\in P'}w_p y_p-
 \tfrac13\sum_{p<q\in P'}w_pw_q y_{pq}.
$$
For $k\ge2$ the integer inequality is equivalent to $(k-3)(k-4)\ge0$, and for $k=0,1$ it is immediate. Infeasible pairs vanish on canonical rows. The mean of the right side there is at least $m'-(m')^2/6-o(1)=1-o(1)$: the first-moment floor errors cost at most $\pi(M)/M=o(1)$ and each pair has canonical mean at most $1/(pq)$. Since the target cap $\min(X+t_0,1)$ is at most one and the total linear load on the target dominates the canonical one, this proves the theorem when the original external mass is large, for arbitrary core prices. If a large mass occurs only after profile normalization, use $H=W-1$ on the target and $V=W$ minus this cap minorant on the source, deleting infeasible pair monomials. Then $\mathcal R(V-H)\le1-m'+(m')^2/6=o(1)$.

**Small weighted mass.** Suppose $m<u$. Order the labels by increasing prime. For the current label $q$, divide its individually compatible predecessors into the cheap set $C=\{p<q:2x_p+x_q\le1\}$ and $D=\{p<q:x_p+x_q\le1,\ 2x_p+x_q>1\}$. A feasible row containing $q$ has at most one member of $D$. Write
$$
 b=\sum_{C}r_p,\quad T=\sum_{C\cup D}r_p,\quad
 e_p=1-w_p,\quad d_C=\sum_{C}e_pr_p,\quad d_0=\sum_{C\cup D}e_pr_p,\quad m_q=T-d_0 .
$$

For a pair of present predecessors $p,j$, set $k_{pj}=w_q-e_p-e_j\ge w_q/3$. To majorize the increment from adding $q$ to the canonical hinge at two, sum $k_{pj}y_{pqj}$ over feasible triples. With at most one predecessor the increment is zero. With two it equals $k_{pj}$, since $3a>2$, and with at least three the sum over pairs is at least $w_q$, the largest possible increment.

For a minorant of the increment in the target hinge at one take
$$
 y_q\left[\sum_{p\in C}(w_q-e_p)y_p-\sum_{p<j\in C} k_{pj}y_py_j\right].
$$
All these monomials are feasible. If $k=0,1,2$ cheap predecessors are present the bracket equals $0,w_q-e_p,w_q$, respectively. These are the actual increments when there are no other predecessors. Additional predecessors can only increase the increment. For $k\ge3$ the bracket equals $w_q(k-\binom k2)+(k-2)\sum e_p$, summed over the present cheap labels. This is at most $w_q$ because $\sum e_p\le kw_q/3\le(k-1)w_q/2$. The true increment in this case equals $w_q$.

Summing over $q$ telescopes the hinges. For the numerical upper bound on the reciprocal cost of the source majorant include all pairs in $C\times D$, even those whose triple with $q$ is infeasible. All added coefficients are nonnegative. Complete the twice-counted $C$ pairs with the diagonal, which increases the upper bound since $w_q-2e_p\ge0$. After subtracting the target minorant, the remainder divided by $r_q$ is at most
$$
 F_q=w_q b(T-1)+d_C(1-T)-b d_0
     =(T-1)(w_q b-d_C)-b d_0. \tag{1}
$$
If $T\le1$, $F_q\le0$. If $T>1$, then $F_q\le b(m_q-1)$ since $w_q\le1$ and $d_C\ge0$.

Set $z_q=\sum_{p<q}w_pr_p$. Then $b\le z_q/a$ and $m_q\le z_q$. The total positive contribution is at most
$$
 \sum_q r_q(F_q)_+
 \le a^{-2}\int_1^{u} z(z-1)\,dz +o(1)<0.076.
$$
The partition $z_q$ has mesh $w_qr_q\le\max r_p=o(1)$. If there are no positive terms, the comparison is proved. Otherwise some $m_q>1$. Each individually compatible predecessor has $x_p\le1/2$, since $x_p<x_q$ and $x_p+x_q\le1$. The weighted mass in $1/3<x_p\le1/2$ is at most $\log(3/2)+o(1)$ by Mertens' theorem. Thus the initial labels with $x_p\le1/3$ carry weighted mass at least $1-\log(3/2)-o(1)>0.59$.

Within the first $0.59$ units of this mass all predecessors are cheap. Here $b=T$, $d_C=d_0=T-z_q$, so (1) gives
$$
 -F_q/w_q=T(1-T)+(2T-1)(T-z_q)/w_q.
$$
If $T\ge1/2$, this is at least $z_q(1-z_q)$, because replacing $1/w_q$ by one yields $z_q(1-z_q)+(T-z_q)^2$. For $T<1/2$, the loss in making this substitution is at most
$$
 (1/a-1)(1-a)T(1-2T)\le 1/96.
$$
All these early labels have $T\le0.59/a+o(1)<1$, so none contributes to the positive terms already counted. The negative contribution has magnitude at least
$$
 \int_0^{0.59}[z(1-z)-1/96]dz-o(1)>0.099-o(1).
$$
This exceeds $0.076$. We have thus constructed $H\le(W-1)_+$ on all masks and $V\ge(W-2)_+$ on feasible masks, with $\mathcal R(V-H)\le o(1)$. The coefficients are absolutely bounded, the degree is at most three, and the argument imposes no bound on the number of labels.

## Small primes and higher valuations

When the original external weighted mass is less than $u$, the reciprocal mass of the support is at most $u/a$. Use the [small-profile transfer lemma](708-mass-micro.md) for bounded-degree polynomials depending on $\min(k,v_p)$ for $p\le y$. For each unsaturated core load $s<1$, put $d=1-s$, $v_p=\min(w_p/d,1)$ and $b_p=(w_p-d)_+$. Every positive $v_p$ is at least $a$. Exactly,
$$
 (s+W-1)_+=\sum b_p y_p+d\left(\sum v_py_p-1\right)_+,
$$
On the source $(s+W-2)_+\le\sum b_py_p+d(\sum v_py_p-2)_+$ by $W=\sum b_py_p+d\sum v_py_p$ and $2d\le1+d$. Apply the two mass cases above to $v_p$ on each profile, with the same uniform bounds. For a capped core load $s=1$, the common polynomial $W$ has the required signs at both thresholds. Handle any core excess above one, restore valuations and let $k\to\infty$ as in the transfer lemma: the target linear total dominates the source, while the bounded part of the core has the same distribution up to $o(1)$ in total variation. This completes the proof.

The argument extends Denis's [binary-price calculation](../../cofactor_flow_2026_11_26/MIXED_BINARY_PRICES.md). The coefficients in (1) depend on all three prices of a triple and cover the full interval of unequal fractional prices with lower endpoint $3/4$.
