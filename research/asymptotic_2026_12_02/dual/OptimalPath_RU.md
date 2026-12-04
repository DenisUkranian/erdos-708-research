# Gain of an optimal dual price vector over a binary vector

Let $A\subseteq[1,M]$, $n=|A|$, and let $I$ be an interval of $M$ positive integers. Define
\[
 \Phi(w)=\sum_{a\in A}X_w(a)-\sum_{b\in I}(X_w(b)-1)_+,
 \qquad X_w(v)=\sum_{p\le M}w_pv_p(v),\qquad 0\le w_p\le1.
\]
Let $w$ maximize $\Phi$ on this cube. Split the positive prices into $H=\{p:w_p>1/2\}$ and $L=\{p:0<w_p\le1/2\}$. Set $N_H(b)=\sum_{p\in H}v_p(b)$ and $L(b)=\sum_{p\in L}w_pv_p(b)$. Write $\mathbf 1_H$ for unit prices on $H$ and zeros outside $H$.

**Theorem 1.** For all $M,A,I$ we have the exact inequalities
\[
 \#\{b\in I:N_H(b)=0,\ L(b)>1\}
 \le\Phi(w)-\Phi(\mathbf 1_H)
 \le\#\{b\in I:N_H(b)=0,\ L(b)\ge1\}.
 \tag{1}
\]
Heavy prices may be arbitrary elements of $(1/2,1]$. Inequalities (1) require optimality and do not generally follow from pointwise hinge comparison for arbitrary prices.

**Theorem 2.** Suppose every active prime tends to infinity and light primes are at most $M^{1/2}$. Write $m_L=\sum_{p\in L}w_p/p$ and $s_H=\sum_{p\in H,\ p\le M^{1/3}}1/p$. If
\[
 m_L\le \frac{\min(s_H,1)}{\sqrt{120}}+o(1),
 \tag{2}
\]
then $\Phi(w)\le2n+o(M)$. With the additional condition $\sum_{p\in H}1/p\le1+o(1)$ the right-hand side of (2) may be replaced by $s_H/\sqrt{12}+o(1)$.

Independently of (2), if $\max_{p\in L}w_p=o(1)$ and $m_L\le1-\eta$ for some fixed $\eta>0$ then $\Phi(w)\le2n+o(M)$, without a lower bound on $s_H$. The total reciprocal mass of the light support may be arbitrary in this last case.

**Theorem 3.** If
\[
 Q_L=\sum_{p\in L}w_p^2/p=o(1),
 \tag{3}
\]
then $\Phi(w)\le2n+o(M)$ irrespective of the primes' locations, the two reciprocal masses or the sizes of the heavy prices. In particular, $\max_{p\in L}w_p=o(1)$ suffices for bounded $m_L$. The same condition also suffices for arbitrary $m_L$ by the proof below.

## One-sided slopes

Take the path $w_h(t)=1-t(1-w_h)$ on $h\in H$ and $w_\ell(t)=tw_\ell$ on $\ell\in L$, keeping all zero prices zero. At $t=0$ this gives $\mathbf 1_H$ and at $t=1$ the original optimum. The path is feasible on $[0,1+\varepsilon]$ for some $\varepsilon>0$ since $H$ is strict and light prices are at most $1/2$. Shrink $\varepsilon$ if necessary to keep every heavy price at least $1/2$. This is a finite, exact argument, so $\varepsilon$ may depend on the instance.

On each target row with at least two heavy occurrences counted with multiplicity the load stays at least one, giving an affine hinge. With a single heavy occurrence of $h$ the hinge equals $t(L(b)-(1-w_h))_+$, again affine for $t\ge0$. Without a heavy occurrence it is $(tL(b)-1)_+$. The source is linear, so for some $D$,
\[
 \Phi(w(t))=\Phi(\mathbf 1_H)+Dt-\sum_{b\in I:\,N_H(b)=0}(tL(b)-1)_+.
\]
The left and right slopes at the optimum $t=1$ give
\[
 \sum_{N_H=0,L>1} L(b)\le D\le\sum_{N_H=0,L\ge1} L(b).
\]
Subtracting $\sum_{N_H=0}(L(b)-1)_+$ proves (1).

## Small-prime profiles and a general binary starting point

The exact formula allows a fixed nonnegative core load $C(b)$ and optimization of exterior prices alone. Set $c=C(b)+N_H(b)-1$, $z=L(b)-\sum_{h\in H}(1-w_h)v_h(b)$ and $g(t)=(c+tz)_+$. On every row,
\[
 g'_+(1)-g(1)+g(0)=
 \begin{cases}
 (-c)_+,&c+z>0,\\
 |c|,&c+z=0,\\
 c_+,&c+z<0.
 \end{cases}
\]
The same formula holds for $g'_-(1)$ except that it gives zero at $c+z=0$. See `OptimalPath.lean`. Summing the formulas over target rows and using optimality gives upper and lower bounds for the gain over the base vector. With a core the upper cost is bounded by
\[
 \sum_{N_H=0,\ C<1,\ C+L\ge1}(1-C)
 +\sum_{N_H=1,\ C+X_w\le1} C,
\]
where $X_w$ denotes the exterior load in the final sum. With two or more heavy occurrences there is no crossing of the threshold.

This applies to any binary base vector $v$ agreeing with $w$ at coordinates where $w_p$ equals zero or one. This condition ensures that the path $v+t(w-v)$ is feasible slightly past one. Without a core $c=X_v(b)-1$ and $c+z=X_w(b)-1$. The gain over $v$ is bounded by the sum of initial distances $|X_v(b)-1|$ on rows reaching or crossing the threshold. Rows starting at exactly one cost zero.

## Target rows without a heavy label

The fraction of target positions with $p^2\mid b$ for at least one active prime is $o(1)$ when $\min\operatorname{supp}(w)\to\infty$: it is bounded by $\sum_{p\in\operatorname{supp}(w)}p^{-2}+\pi(M)/M$. Thus in the count in (1) we may retain only first occurrences at cost $o(M)$. Put $L_1(b)=\sum_{p\in L}w_p1_{p\mid b}$. When $L_1(b)\ge1$,
\[
 \sum_{p<q,\ p,q\in L}w_pw_q1_{pq\mid b}
 =\tfrac12\left(L_1(b)^2-\sum_{p\in L}w_p^21_{p\mid b}\right)
 \ge\tfrac14,
\]
since $w_p\le1/2$. When $p,q\le M^{1/2}$ the number of admissible pairs is $O(\pi(M^{1/2})^2)=o(M)$ and their means may be replaced by reciprocal products at total cost $o(1)$. The saturated light rows therefore have fraction at most $2m_L^2+o(1)$.

A second estimate uses variance. When $m_L\le1-\eta$ the mean of $L_1$ is $m_L+o(1)$ and
\[
 \operatorname{Var}_I L_1\le\sum_{p\in L}w_p^2/p+o(1)
 \le m_L\max_{p\in L}w_p+o(1)
\]
by the same pair count. Chebyshev bounds the fraction $L_1\ge1$ by a quantity tending to zero for $\max_{p\in L}w_p=o(1)$. With a fixed gap below one we may also use the smaller of $\operatorname{Var}_I(L_1)/(1-m_L)^2+o(1)$ and $2m_L^2+o(1)$.

For the binary vector $\mathbf 1_H$ the [comparison with a margin](CoupledPrices_RU.md#paying-the-rounding-cost) gives
\[
 \Phi(\mathbf 1_H)\le2n-\frac{\min(s_H,1)^2}{60}M+o(M).
\]
When the full mass $H$ is at most $1+o(1)$ all remainders (3) in the [unit budget](UnitAnchorBudget_RU.md) are nonpositive up to total error $o(1)$, since $T_q\le1+o(1)$. The early margin $s_H^2/2-s_H^3/3\ge s_H^2/6-o(1)$ is thus available in full. Both versions of (2) follow from (1) and the light-row count. Vanishing light price follows from the variance bound and the binary comparison.

## Vanishing quadratic mass of light prices

Put $Y(v)=\sum_{p\in L,\ p\le\sqrt M}w_p1_{p\mid v}$ and $m_Y=\sum_{p\in L,\ p\le\sqrt M}w_p/p$. Cauchy–Schwarz and Mertens give
\[
 m_L-m_Y\le Q_L^{1/2}\left(\sum_{\sqrt M<p\le M}1/p\right)^{1/2}=o(1).
\]
For each light prime exclude the target position, if present, divisible by its first power $p^e>M$. There are at most $\pi(M)=o(M)$ such positions since each such condition marks at most one row in an interval of length $M$. Remaining rows only contain prime powers up to $M$. Their total mean price beyond first occurrences is at most
\[
 \sum_{p\in L}\frac{w_p}{p(p-1)}+o(1)\le
 Q_L^{1/2}\left(\sum_p\frac1{p(p-1)^2}\right)^{1/2}+o(1)=o(1).
\]
The power-count error is at most $O((\pi(M)+\sqrt M\log M)/M)=o(1)$. The linear first-occurrence count also shows that the load from light $p>\sqrt M$ converges to zero in measure on any target interval. Thus $L(v)-Y(v)$ tends to zero in measure uniformly in the shift.

If $m_L\le1-\eta$ for fixed $\eta>0$, pair counts for $p,q\le\sqrt M$ give $\operatorname{Var}_I(Y)\le Q_L+o(1)$ and $\mathbb E_IY=m_Y+o(1)$. Chebyshev shows the fraction $L(v)\ge1$ vanishes. Equation (1) reduces the claim to the binary comparison with arbitrary small primes from [ProductHinge_RU.md](ProductHinge_RU.md).

If $m_L\ge1-o(1)$, choose primes from $Y$ of weighted reciprocal mass $1+o(1)$, possible since each increment $w_p/p$ is at most $Q_L^{1/2}$. By the same variance estimate their canonical load converges to one in mean absolute deviation. Hence the canonical cap $\min(X_w,2)$ has mean at least $1-o(1)$. The target cap at one is at most one and its total linear valuation dominates the canonical total by counting multiples. Consequently $\Phi(w)\le2n+o(M)$. Passing to subsequences covers every $m_L$.

For $\max_{p\in L}w_p=o(1)$ without restriction on $m_L$, in the first case $m_L$ is bounded and $Q_L=o(1)$. In the second choose a canonical subset of the original light prices up to $\sqrt M$ of mass $1+o(1)$ and quadratic mass $o(1)$, since the weight above $\sqrt M$ is at most $\max_{p\in L} w_p\, (\log 2+o(1))=o(1)$. The same cap argument applies.

For $n\ge cM$ with fixed $c>0$, the error $o(M)$ is $o(n)$. This excludes a fixed relative excess for the stated optima. The exact count in (1) may have positive density in general. A universal bound paying for it remains open here.
