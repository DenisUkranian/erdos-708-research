# An explicit bound on the unrestricted dual at every fixed positive density

Let $A\subseteq[1,M]$ have size $n$, and let $I$ be an interval of $M$ consecutive positive integers. Write $X_w(b)=\sum_{p\le M}w_pv_p(b)$ and
$$\mathcal O=\max_{0\le w_p\le1}\left[\sum_A X_w-\sum_I(X_w-1)_+\right],\qquad \rho=n/M.$$
For $0<\rho\le1/2$, uniformly over $A,I$ with $\rho$ in compact subsets of this range, the following bound holds:
$$\frac{\mathcal O}{M}\le B(\rho)+o(1),\qquad B(\rho)=\frac{1+5\rho-\sqrt{1-2\rho+9\rho^2}}2.$$
In particular, if $n/M\to\rho>0$, then
$$\frac{\mathcal O}{n}\le3-\frac{4\rho}{\sqrt{1-2\rho+9\rho^2}+1-\rho}+o(1).$$
At $\rho=1/4$ the factor is $(9-\sqrt{17})/2\approx2.43845$. These bounds apply to the minimum integral cover as well: rounding a basic feasible solution of the primal LP upward adds at most $\pi(M)=o(M)$ rows. Intervals entirely below zero reduce by reflection; one row suffices on intervals containing zero. For $n\ge M/2$ selecting the entire interval gives an integral cover of size at most $2n$.

The unrestricted primal minimizes $\sum_b z_b$ subject to $0\le z_b\le1$ and $\sum_{b\in I}z_bv_p(b)\ge\sum_{a\in A}v_p(a)$ for all $p$. Its unbounded-price dual has the same maximum as above: clipping $w_p>1$ to $1$ decreases the target hinge on each affected row by exactly the linear change in load, and $\sum_Iv_p\ge\sum_Av_p$ by counting multiples of every $p^j$. Consequently a maximizer on the bounded price cube is also a maximizer for the unbounded-price dual. Complementary slackness at prices equal to one is therefore available.

Choose primal and dual optima $z,w$, with the primal variables indexed by $b\in I$. Then $0\le z_b\le1$, $\sum_bz_b=\mathcal O$, $z_b=0$ where $X_w<1$, and $z_b=1$ where $X_w>1$. The valuation constraint for every prime with $w_p>0$ is tight. For every new vector $v$ supported inside the positive support of $w$ its exact loss is
$$\mathcal O-\Phi_A(v)=\sum_{b\in I}\big[(X_v(b)-1)_+-z_b(X_v(b)-1)\big].$$
The following per-prime decomposition is the endpoint identity in the repository’s [complementary-path proof](../asymptotic_2026_12_02/dual/ComplementaryPath_RU.md). Keep all prices in $[0,1/2]\cup\{1\}$ fixed. Every other prime $p$ of price $1/2<t=w_p<1$ can be rounded down to $1/2$ or up to $1$. On a row containing a unit occurrence or at least two intermediate occurrences, both the old and the new load are at least one. The original load on such an affected row is strictly above one, so $z_b=1$ and the loss is zero. Multiplicity counts, including repeated occurrences of the same prime. Rows with no altered occurrence keep their old load and have zero loss. The exceptional groups $G_p$ are consequently disjoint. Group $G_p$ comprises rows with exactly one occurrence of $p$, no other intermediate occurrence, and no occurrence of a unit-price prime. Any actual change of the hinge or its subgradient takes place in exactly one such group.

Write $L_b$ for the load from prices at most $1/2$ on a row of $G_p$. The exact total costs within that group, for rounding down or up respectively, are
$$D_p=\sum_{G_p}z_b(1/2-L_b)_+,\qquad U_p=\sum_{G_p}(1-z_b)L_b.$$
For the first identity, when $L_b\ge1/2$ the old load exceeds one and $z_b=1$. For the second, the new load is always $1+L_b$. On a row with $z_b>0$, optimality implies $L_b\ge1-t$. On a row with $z_b<1$, it implies $L_b\le1-t$. These facts also hold at ties. Let $N_p=|G_p|$ and $Z_p=\sum_{G_p}z_b$. Then
$$D_p\le(t-1/2)Z_p,\qquad U_p\le(1-t)(N_p-Z_p).$$
The two coefficients sum to $1/2$. For $N_p>0$ this gives
$$\min(D_p,U_p)\le\tfrac12 Z_p(1-Z_p/N_p).$$
Indeed the maximum of the minimum of $aZ_p$ and $(1/2-a)(N_p-Z_p)$ on $0\le a\le1/2$ is attained when they agree. Empty groups cost zero. Each prime can choose its cheaper endpoint independently. The resulting $v$ belongs to the class $[0,1/2]\cup\{1\}$, for which the [December mixed-price theorem](../asymptotic_2026_12_02/dual/FullMixedCore_RU.md) gives $\Phi_A(v)\le2n+o(M)$ uniformly.

## The binary heavy-price certificate

Let $H=\{p:w_p>1/2\}$, including the primes of unit price, and $K(b)=\sum_{p\in H}v_p(b)$. Test the same primal optimum against the price vector $v_H=\mathbf 1_H$. On rows with $K\ge2$, the old load is strictly above one, hence $z_b=1$ and the loss is zero. On rows with $K=1$ the new load equals one, so the loss is again zero for every $z_b$. On rows with $K=0$, the loss equals $z_b$. The exact loss identity gives
$$\sum_{b:K(b)\ge1}z_b=\Phi_A(v_H)\le2n+o(M).$$
In fact the mixed-price theorem bounds the right hand side by $\sum_{a\in A}\min(K(a),2)+o(M)$. Each group $G_p$ belongs to $\{K=1\}$. Set $Z=\sum_p Z_p$, $U=\sum_p(N_p-Z_p)$, and $\theta=\mathcal O/M$. Thus $Z\le2n+o(M)$ and $U\le M-\mathcal O$.

For $Z+U>0$ use concavity of $q(1-q)$ on the groups, with weights $N_p/(Z+U)$. It yields
$$\sum_pZ_p(1-Z_p/N_p)\le\frac{ZU}{Z+U}.$$
When $Z+U=0$ both sides are interpreted as zero. Combining the two test vectors gives
$$\mathcal O\le2n+\frac12\frac{ZU}{Z+U}+o(M).$$
The function $(x,y)\mapsto xy/(x+y)$ is nondecreasing and 1-Lipschitz in each nonnegative variable, extended by zero at the origin. Hence
$$\theta\le2\rho+\rho\frac{1-\theta}{2\rho+1-\theta}+o(1).$$
Multiply through by $2\rho+1-\theta$ to obtain, on every convergent sequence of densities and objectives with $\rho>0$,
$$P(\theta)=\theta^2-(1+5\rho)\theta+3\rho+4\rho^2\ge0$$
in the limit. Writing $r=\theta-2\rho$, the same expression equals $r^2-(1+\rho)r+\rho(1-2\rho)$. Its value at $r=1$ is $-2\rho^2<0$. Since $r\le1-2\rho<1$, the inequality forces $r$ below or equal to the smaller root. The stated expression $B(\rho)$ follows. Rationalizing $3-B(\rho)/\rho$ gives the ratio form. At every $0<\rho<1/2$, the numerical upper bound $B(\rho)$ lies strictly above $2\rho$, so this argument alone leaves the full factor two open.

The underlying data-dependent bound can be applied directly with $\sum_p\min(D_p,U_p)$ or with the two measured group masses $Z,U$. These versions retain any advantage arising from scarcity of mixed rows or asymmetry in their loads.
