# Proof of the density-3/8 theorem

For $A\subseteq [2,M]$ of size $n$ with $M=\max A$, put $\rho=n/M$. In a positive interval $I$ of $M$ consecutive integers the ordinary valuation LP has dual objective
$$
\Phi_A(w)=\sum_{a\in A}X_w(a)-\sum_{b\in I}(X_w(b)-1)_+,
\qquad X_w(b)=\sum_{p\le M}w_pv_p(b),\quad 0\le w_p\le1.
$$
Here $(t)_+=\max(t,0)$. The [previous density theorem](../density_and_gluing_2026_11_26/DENSITY_THRESHOLD.md) proves the eventual bound $\tau(A,I)\le2n$ for $\rho\ge0.3920$. We give the additional inequalities and finite certificate for $0.3750\le\rho\le0.3920$. The [profile-transfer proof](../density_2026_11_26/PROOF.md) supplies the analytic inputs. The [vanishing-density audit](../asymptotic_continuation_2026_12_02/VanishingDensityAudit.md) gives the distinct reduction for sequences with $\rho\to0$.

## A sharp correction for fractional prices

For a finite list $v_j\in[0,1]$ set $W=\sum_jv_j$, $d_j=v_j(1-v_j)$, $V=\sum_jd_j$, and $P_2(v)=\sum_{i<j}v_iv_j$. Then
$$
 \min(W,1)\ge W-P_2(v)+\tfrac12 P_2(d).
$$
The coefficient $1/2$ is sharp. For $m$ identical prices $2/m$, the ratio $(P_2(v)-1)/P_2(d)$ tends to $1/2$.

For $W\le1$, use $d_j\le v_j$. For $1\le W\le2$ put $u=W-1$. By $2P_2(v)=W^2-W+V$ it suffices to prove $V-P_2(d)\ge u(1-u)$.

- If $V\ge1/2$, then $V-P_2(d)\ge V-V^2/2$. The minimum of the latter concave function on $[1/2,1+u]$ is attained at an endpoint. Both endpoint values, $3/8$ and $(1-u^2)/2$, are at least $u(1-u)$.
- If $V\le1/2$, choose two fractional entries $x\ge y$ and move $t=\min(1-x,y)$ from $y$ to $x$. Put $k=x+y$, $z=xy$, $z'=(x+t)(y-t)\le z$, and let $R$ be the sum of the other $d_j$. The old value of $V-P_2(d)$ minus the new one is $(z-z')(1+k-2R-z-z')\ge0$, since $R\le1/2$ and $2xy\le x+y$. Also $V$ decreases, by the identity $d_x+d_y=k-k^2+2z$. At least one fractional entry disappears. At termination the integral entries have zero charge and the sole possible fractional entry gives $V-P_2(d)=u(1-u)$, including both endpoints.

For $W\ge2$, reduce one coordinate from $x$ to $t$ with total sum still at least two. Let $S,T$ be the sums of the other prices and charges. The decrease of $P_2(v)-W+1-P_2(d)/2$ is
$$
 (x-t)[S-1-(1-x-t)T/2].
$$
If $x+t\ge1$ the bracket is nonnegative by $S+t\ge2$. For $x+t<1$ use $T\le S$ and $x\ge t$ to bound the bracket below by $(1/2+t)(2-t)-1=t(3/2-t)\ge0$. Finitely many reductions reach $W=2$. This proves the correction on the whole cube.

## Divisibility by an upper prime

Use the [transfer decomposition](../density_2026_11_26/PROOF.md) with $\eta=(\log M)^{-1/4}$, $y=\exp(\sqrt{\log M})$. There are 24 upper-prime exponent bands between $1/3-\eta$ and $1/2-\eta$. The lower pool starts above $y$ and ends below these bands. Each band $i$ has an initial segment $R_i$ of lower primes such that $qpp'\le M^{1-3\eta}$ for $q$ in the band and distinct $p,p'\in R_i$. Write
$$
 L_i(b)=\sum_{p\in R_i}w_p1_{p\mid b},\quad
 r_i=\sum_{p\in R_i}w_p/p,\quad a_i=\sum_{p\in R_i}w_p(1-w_p)/p .
$$
Write $L$ for the lower-pool load, $U$ for the set of upper primes dividing $b$, and $t=(1-L)_+$. Since $(s-t)_+$ is superadditive for $s\ge0$, and $L_i\le L$,
$$
 (L+\sum_{q\in U}w_q-1)_+-(L-1)_+
 =(\sum_{q\in U}w_q-t)_+
 \ge\sum_{q\in U}(w_q-1+\min(L_{i(q)},1))_+ .
$$
The increments are available in addition to the lower-only hinge estimate.

On the progression $q\mid b$, put $T=\min(L_i,1)$. Transferring the first two moments and applying the pair correction gives $ET\ge F_i+o(1)$, where
$$F_i=r_i-r_i^2/2+a_i^2/4.$$
Replacing a sum over distinct primes by the corresponding square costs $O(\sum_{p>y}p^{-2})=o(1)$ on its positive diagonal. These conditional estimates are understood after summing over $q$, with any bounded small-profile indicator. Their total transfer error is $o(M)$ uniformly in the shift. One can select either affine minorant $0$ or $w_q-1+T$ before transfer according to the sign of $w_q+F_i-1$.

A second minorant follows from $T^2\ge\min(\sum_{p\in R_i}w_p^2 1_{p\mid b},1)$. Applying the ordinary pair bound to the squared weights gives $ET^2\ge h_i-h_i^2/2+o(1)$ for $h_i=r_i-a_i\in[0,1]$. Since $(T-d)_+\ge T(T-d)$ for $T,d\in[0,1]$ and $ET\le r_i+o(1)$, we obtain the additional minorant $h_i-h_i^2/2-(1-w_q)r_i$. This uses the same moduli $qpp'$.

## Moment tests and integer covering

Let $q_i=\sum_{q\in i}w_q/q$, $C_i\ge\sum_{q\in i}1/q$ and $B_Q=\sum_i\sum_{q\in i}w_q(1-w_q)/q$. If $H$ is the total upper-prime increment, the first minorant yields
$$
 H\ge H_0=\left[\sum_i q_i-\sum_i C_i(1-F_i)\right]_+,\qquad
 B_Q+H\ge\sum_i q_i F_i .
$$
The second inequality uses $w(1-w)+(w+F-1)_+\ge wF$ for $w,F\in[0,1]$. The verifier interpolates three affine lower bounds to common slopes $j/8$, $1\le j\le8$. Multiplying the nonpositive intercept by the capacity $C_i$ gives a valid lower bound after summing across a band. It retains the strongest admissible $H_0$ and the joint inequality $B_Q+2H\ge\sum_i q_iF_i+H_0$.

Let $W$ be the canonical load from primes between $y$ and $M^{1-\eta}$ and $\mu=\sum w_p/p$ over this range. Write $G$ for the certified lower estimate on the target mean of $(W-1)_+$, $g=\max((\mu-1)_+,G)$, and $D$ for the lower bound on twice the incompatible pair mass. For a putative sequence with $\Phi_A/M\ge2\rho-o(1)$, the previous density argument gives
$$
 \Phi_A/M\le\rho+\tfrac12-\tfrac12(1-\rho)\Gamma+o(1).
$$
Its integer-valued divisor-count argument gives, for $k=1,2,3,4$ and the mass $\nu$ above $M^{1/2}$,
$$
 \Phi_A/M-2\rho\le \rho((k-1)/2-\mu)
      +(\mu^2-\nu^2-D)/(2k)-(1-\rho)g+o(1).
$$
With unrounded prices, the centered residual $Y_0$ satisfies $E[1_A Y_0]\ge(1-\rho)g-o(1)$ and $EY_0=o(1)$. Cauchy on $A$ and its complement gives $E Y_0^2\ge(1-\rho)g^2/\rho-o(1)$. This source term can accompany the target estimate while retaining the correction from fractional prices. The verifier also uses the cubic minorant $(L-1)(2tL-t^2L^2)\le(L-1)_+$ for $0\le t\le2$, and the previous exact optimization over the mean on the complement of $A$. The [target estimates](target-estimates.md) derive the detailed $\Gamma$ terms, prefix choices, joint charges and outward rounding. The [compatible-prefix estimate](compatible-prefix.md) controls the omitted-prime mass by Cauchy.

For each closed band $[a,b]$ the code certifies either $\Gamma\ge(1-2a)/(1-a)+16/32000000$ or an upper bound of $-16/32000000$ for the right-hand side of the second test in the limit. All operations enclose the continuous parameter boxes by outward-rounded integers on five coordinates. Division produces two closed children. An unresolved terminal box returns failure. The [replay record](replay.txt) covers both mean branches on $[0.3750,0.3920]$.

Either successful test contradicts the proposed limiting sequence. The [quantitative margin](strict-margin.md) tracks the perturbation under $\Phi_A/M\ge2\rho-10^{-9}$ and shows that the total error is at most $114\cdot10^{-9}$ against a margin of $5\cdot10^{-7}$. Thus uniformly on this interval $\sup_w\Phi_A(w)\le2n-5\cdot10^{-10}M$ for sufficiently large $M$. Rounding up an optimal primal vertex adds at most $\pi(M)=o(M)$ positions, so half the linear margin is retained. Reflect intervals below zero. A single zero covers the product when zero lies in the interval.

## Other densities

For $0<\rho<r_0=3/8$, enlarging $A$ to $\lceil r_0M\rceil$ elements, combined with the [common-rounding bound](pulse-bound.md) and [fixed-density curve](density-curve.md), gives on compact positive-density subintervals
$$
\frac{\tau(A,I)}M
 \le \min\left\{2r_0,\ 2\rho+5-2\sqrt6,\
 \frac{1+5\rho-\sqrt{1-2\rho+9\rho^2}}2\right\}+o(1).
$$
At $\rho=1/4$ the additive bound gives $(2.404083+o(1))n$. At $\rho=0.1$ the curve gives $((15-\sqrt{89})/2+o(1))n$. At $\rho\to r_0$ from below the enlargement costs $o(n)$. The [moment example](moment-obstruction.md) explains why further box subdivision alone cannot establish the full asymptotic for the displayed tests.
