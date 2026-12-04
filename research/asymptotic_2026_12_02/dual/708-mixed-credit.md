# A heavy-price margin that pays for arbitrary additional prices

Set $a=3/4$ and $u=3-\sqrt3$. Fix $0<\varepsilon\le u-1$ and let $y=M^{o(1)}$ tend to infinity. Split the active external primes $p>y$ into $H$ and $L$. Prices on $H$ belong to $[a,1]$, and prices on $L$ and at $p\le y$ are arbitrary in $[0,1]$. Suppose
$$
 m_H=\sum_{p\in H}w_p/p\ge1+\varepsilon,\qquad
 m_L=\sum_{p\in L}w_p/p\le3\varepsilon^2/400 .
$$
For $X(n)=\sum_{p\le M}w_pv_p(n)$, every interval $I$ of $M$ consecutive positive integers, and $0\le t_0\le1$, we have
$$
 \sum_{b\le M,\,b\ge1}(t_0+X(b)-2)_+
 \le\sum_{b\in I}(t_0+X(b)-1)_+ +o(M).
$$
The two classes may occupy arbitrary positions on the logarithmic scale, and $\sum_L1/p$ may be unbounded. The lower bound on the heavy mass applies above the stated growing cutoff. Removing further fixed primes from a heavy class defined using a fixed cutoff need not preserve that bound.

## A strict margin for the heavy class

Use the notation of the [comparison for prices at least $3/4$](708-threequarters.md). When $1+\varepsilon\le m_H<u$ the certificates can be chosen to satisfy
$$
 \mathcal R(V-H_{\rm pol})\le-\varepsilon^2/50+o(1).
$$
If some label has positive remainder $F_q$, the proof there gives a margin of $0.099-0.076>\varepsilon^2/50$. If all remainders are nonpositive, let $\alpha$ be the weighted mass of labels with $x_p\le1/3$.

If $\alpha\ge\varepsilon/4$, consider the first $\varepsilon/4$ units of weighted mass. The inequalities $-F_q/w_q\ge z_q(1-z_q)-(1/a-1)(1-a)T$ and $T\le z_q/a$ from that proof give $-F_q/w_q\ge z_q(8/9-z_q)$. The margin is at least
$$
 \int_0^{\varepsilon/4}z(8/9-z)\,dz-o(1)
 \ge (8/9-\varepsilon/4)\varepsilon^2/32-o(1)>\varepsilon^2/50-o(1).
$$

If $\alpha<\varepsilon/4$, use $W_H-1$ as a target minorant. The source hinge $(W_H-2)_+$ is at most the number of feasible triples present, since $W_H\le N_H$ and $(N_H-2)_+\le\binom{N_H}{3}$. Each feasible triple contains a label of cost at most $1/3$. The reciprocal cost of the source majorant is at most $(\alpha/a)(u/a)^2/2<2\alpha$, and that of the target minorant is at least $\varepsilon$. The margin is therefore at least $\varepsilon/2$.

## Arbitrary additional prices and a conditional small-prime core

If the original heavy mass $m_H\ge u$, the mean of the canonical heavy load capped at two is already at least $1-o(1)$. Every target load capped at one is at most one, even after adding $L$. Assume henceforth that $m_H<u$, so the reciprocal mass of $H$ is bounded by $u/a$. Truncate valuations as in the [small-profile proof](708-mass-micro.md). Fix an unsaturated core profile of load $s$, put $d=1-s$, and use first occurrences for the external primes.

If $d\ge3/8$, set $v_p=\min(w_p/d,1)$. The normalized heavy prices remain at least $a$ and their weighted mass is at least $1+\varepsilon$. When that mass is less than $u$, the margin proved above is $\varepsilon^2/50$. Adding the labels of $L$ to the source costs at most the linear polynomial $\sum_Lv_py_p$, while the target hinge can only increase. Its reciprocal cost is at most $m_L/d\le\varepsilon^2/50$. If the normalized heavy mass is at least $u$, the heavy cap at two again has canonical mean at least $1-o(1)$ and the target cap at one is at most one. Use $W_{H\cup L}-1$ on the target and $W_{H\cup L}$ minus the quadratic lower bound on the heavy cap on the source, with normalized loads in these polynomials. Multiply the normalized hinges by $d$ and restore the common linear term $\sum (w_p-d)_+ y_p$.

If $0<d<3/8$, let $K=\sum_H1/p\ge m_H\ge1$, $N=N_H$ and $h=1/(1+K)$. On feasible masks,
$$
 \min(W_{H\cup L},1+d)\ge a1_{N>0}\ge a(2h N-h^2N^2).
$$
Discard infeasible monomials on expanding the right side, which leaves its value on canonical masks unchanged. The reciprocal mean of the resulting polynomial is at least $a(2hK-h^2(K+K^2))=aK/(1+K)\ge3/8\ge d$. Use $W_{H\cup L}-d$ as a target minorant and $W_{H\cup L}$ minus the cap minorant as a source majorant. Their reciprocal difference (source minus target) is nonpositive. At a saturated core use the common linear certificate from the transfer theorem.

Every nonlinear term involves only heavy labels, whose reciprocal mass is bounded. After undoing the normalization, light labels occur only in linear terms with coefficients $O(w_p)$ and total reciprocal norm $O(m_L)$. For $p\le M^{1-\delta}$ sum the total-variation errors with these weights. The remaining primes have reciprocal mass $O(\delta)+o(1)$ by Mertens' theorem. This extends the transfer to unbounded $\sum_L1/p$ and completes the proof.

## Mixing at arbitrary heavy mass

Put
$$
 \eta=\min\left(1,\sum_{y<p\le M^{1/3},\,p\in H}\frac{w_p}{p}\right).
$$
The same conclusion holds without a lower bound on $m_H$ if $m_L\le3\eta^3/400+o(1)$. Again $m_H\ge u$ is covered by the heavy class alone. Suppose $m_H<u$ and $\eta\ge\eta_0>0$. Normalization can only increase the heavy prices, so the weighted mass from costs at most $1/3$ is still at least $\eta$. If the normalized heavy mass is below $u$, a positive $F_q$ gives margin greater than $0.023\ge\eta^2/50$. If all $F_q\le0$, all predecessors in the first $z_*=\min(0.59,\eta)$ units of weighted mass are cheap. The early-label formula gives a margin of at least
$$
 \int_0^{z_*} z(8/9-z)\,dz-o(1)
 \ge (8/9-0.59)z_*^2/2-o(1)>\eta^2/50-o(1),
$$
because $z_*\ge0.59\eta$ and $0\le\eta\le1$. If $d\le3\eta/8$, the heavy quadratic cap minorant has reciprocal mean at least $aK_H/(1+K_H)\ge a\eta/(1+\eta)\ge3\eta/8$. If $d>3\eta/8$, the normalized light cost is at most $m_L/d\le\eta^2/50+o(1)$ and is paid by the margin. When the normalized heavy mass reaches $u$, use the preceding quadratic certificate. On a subsequence where $\eta\to0$, we have $m_L=o(1)$ and dropping the light labels costs at most their canonical mean load $m_L+o(1)$. These subsequence alternatives prove the result. Taking $t_0=0$ bounds the dual objective by $2n+o(M)$ for this class of mixed prices.
