# One-dimensional Bohr sets and correlations under prime dilation

Let $J_M=[1,M]\cap\mathbb Z$, $A\subseteq[2,M]$, $M=\max A$, and $n=|A|\ge\rho_0M$, where $\rho_0>0$ is fixed. For an interval $I$ of $M$ consecutive integers, let $H(A,I)$ be the minimum size of $B\subseteq I$ containing at least as many multiples of each prime power as $A$. Then $\tau(A,I)\le H(A,I)$.

**Theorem 1.** Suppose that, up to deleting $1$ and possibly adjoining $M$, the source $A$ has the form
\[
 \{m\in J_M:\ \alpha_M m+\beta_M\pmod 1\in D_M\},
\]
where $D_M$ is an arbitrary arc of $\mathbb R/\mathbb Z$. Uniformly over $\alpha_M,\beta_M,D_M,I$, one has $H(A,I)\le n+o(n)$. The leading coefficient is sharp. The final segment $[M-n+1,M]$ is realized by frequency $1/M$ and a suitable arc. For $I=J_M$ the product of its $n$ elements exceeds the product of any $n-1$ available elements.

**Theorem 2.** If $H(A,I)>(1+\eta)n$ along an infinite sequence with fixed $\eta>0$, then, for each fixed $P_0$, there exist distinct fixed primes $p,r>P_0$, a constant $c>0$, and a subsequence on which $a_M(m)=1_A(m)-n/M$ satisfies
\[
 \frac1M\sum_{m\le M/\max(p,r)}a_M(pm)a_M(rm)\ge c.
\]
In particular, this condition is necessary for $\tau(A,I)>2n$ along such a sequence. The primes can be drawn from a finite set and $c$ can be chosen uniformly in terms of $\rho_0,\eta,P_0$.

**Dual weights.** Use the full prime-power level program from the [shift estimates](../foundations/density/shifts.md). Its load is $X(m)=\sum_{p,j}w_{p,j}1_{p^j\mid m}$, with $w_{p,j}\ge0$, $\sum_jw_{p,j}\le1$ for each $p$, and $p^j\le M$. At optimal weights its objective $\Phi=\sum_A X-\sum_I(X-1)_+$ differs from $H$ by $o(M)$. When $\Phi\ge0$ and $n/M\le1-\epsilon$, the same estimates give $M^{-1}\sum_{m\le M}X(m)^2\ll_\epsilon1$. If $n/M\to1$, take all of $I$. For $\rho=n/M$, the bounds $(s-1)_+\ge\rho(s-1)$ and $\sum_I X\ge\sum_{J_M}X$ yield
\[
 \Phi\le n+\sum_{m\le M}(1_A(m)-\rho)X(m). \tag{1}
\]

**An elementary Kátai lemma.** Suppose $|b_M(m)|\le1$ and $f_M$ is multiplicative with $|f_M|\le1$. For a fixed finite prime set $\mathcal P$ put $W=\sum_{p\in\mathcal P}1/p$ and $C_{pr}=M^{-1}\sum_{m\le M/\max(p,r)}b_M(pm)\overline{b_M(rm)}$. Then
\[
 W\left|M^{-1}\sum_{m\le M} f_M(m)b_M(m)\right|
 \le \sqrt{W+o(1)}+2\sum_{p\in\mathcal P}p^{-2}
 +\left(W+2\sum_{p<r\in\mathcal P}\Re(f_M(p)\overline{f_M(r)}C_{pr})\right)^{1/2}. \tag{2}
\]
In the sum replace $W$ by the number of distinct divisors from $\mathcal P$. This costs at most $\sqrt{W+o(1)}$ by Cauchy–Schwarz and the second moment of the divisor count. Replacing $f_M(pm)$ by $f_M(p)f_M(m)$ in the resulting sum over $p$ costs at most $2\sum p^{-2}$, since they agree when $p\nmid m$. Apply Cauchy–Schwarz in $m$ with $M^{-1}\sum|f_M(m)|^2\le1$. In the expanded square the diagonal is at most $W$, and the off-diagonal is the real-part sum in (2). In particular the final radicand is nonnegative. If $C_{pr}\to0$ for each pair of distinct fixed primes, (2) gives $M^{-1}\sum f_M b_M=o(1)$ uniformly in $f_M$: first let $M\to\infty$, then take $W$ arbitrarily large using divergence of the prime harmonic series. For real $b_M$ and nonnegative $f_M(p)$, it suffices that $\limsup C_{pr}\le0$.

**The inverse statement.** Since $H\le M$, the hypothesis $H>(1+\eta)n$ forces $\rho<1/(1+\eta)$, so the second moment of the optimal load is at most a constant depending on $\eta$. By (1), $M^{-1}\sum a_M X\ge\eta\rho_0-o(1)$. Take $f_M(m)=e^{-uX(m)}$, a positive multiplicative function. From $0\le e^{-ut}-1+ut\le u^2t^2/2$ and $\sum a_M=0$, a sufficiently small fixed $u=u(\eta,\rho_0)>0$ gives $|M^{-1}\sum a_M f_M|\ge c_0>0$. Choose finitely many primes above $P_0$ with $c_0W>3\sqrt W+3$. By (2) at least one of their finitely many correlations is bounded below by a positive constant along a subsequence. This proves Theorem 2.

**Irrational and moving frequencies.** For Theorem 1, pass to subsequences with $\alpha_M\to\alpha\pmod1$ and $\rho\le1-\epsilon$. If $\alpha$ is irrational, $M\|h\alpha_M\|\to\infty$ for each nonzero integer $h$. The same holds if $\alpha=a/q$ in lowest terms and $M\|\alpha_M-a/q\|\to\infty$. For $q\mid h$, use $\|h(\alpha_M-a/q)\|=|h|\|\alpha_M-a/q\|$ eventually. For $q\nmid h$ the norm stays away from zero. With $b_M(m)=e^{2\pi i h(\alpha_Mm+\beta_M)}$, the geometric progression gives $|C_{pr}|\ll1/(M\|h(p-r)\alpha_M\|)=o(1)$ for $p\ne r$. Thus (2) gives $M^{-1}\sum f_M b_M=o(1)$ for each $h\ne0$. The same geometric estimate and Weyl's criterion give equidistribution of $\alpha_Mm+\beta_M$ itself. Pass to a subsequence on which the oriented arcs converge in initial point and length. Approximate the limit arc from above and below by trigonometric polynomials with arbitrarily small integral error. Equidistribution also controls the shrinking neighborhoods of the moving endpoints. Hence $M^{-1}\sum a_M f_M=o(1)$ for every bounded multiplicative $f_M$ of norm at most one. Apply this with $f_M=e^{-uX}$ for each fixed $u>0$. The second-moment bound and the Taylor estimate above give $M^{-1}\sum a_M X=o(1)$ by sending $u\downarrow0$ after $M\to\infty$. Now apply (1) and round. The argument treats frequencies separately because the centered arc indicator itself may have resonant correlations for fixed dilations.

**Frequencies close to a rational.** It remains to consider $\alpha=a/q$ and $M\|\alpha_M-a/q\|=O(1)$. In each residue class $r\bmod q$, the source is a union of a bounded number of intervals in that progression: the phase is the constant $ar/q+\beta_M$ plus a monotone drift of bounded total range. The endpoint adjustments add at most two more intervals. Write $n_r$ for the source size and $m_r$ for the size of $J_M$ in the class. Set $t_b=n_r/m_r$ on the target members of that class. Eventually every $m_r>0$, and $\sum_I t_b=n+O(q)$ because class counts on the two intervals differ by at most one. For $d=p^j\le M$ and $g=(d,q)$, every $d/g$-th element of the class is divisible by $d$ if $g\mid r$, and none is if $g\nmid r$. Thus both $\sum_A1_{d\mid a}$ and $\sum_I t_b1_{d\mid b}$ equal $\sum_{r:g\mid r}n_rg/d+O(1)$, uniformly in $d$ on this subsequence. Using $(X(b)-1)_+\ge t_b(X(b)-1)$ gives
\[
\Phi\le\sum_I t_b+\sum_A X-\sum_I t_bX\le n+O(1)+O(\pi(M)+\sqrt M\log M)=n+o(M).
\]
Rounding finishes the proof.

**Polynomial phases.** If a fixed real polynomial $P$ has an irrational coefficient of positive degree, the same upper bound holds for the source defined by $\{P(m)+\beta_M\}\in D_M$. Replace the geometric estimates by Weyl's theorem for polynomial phases. For $h\ne0$ and $p\ne r$, the coefficient $h(p^j-r^j)[t^j]P$ is irrational whenever $[t^j]P$ is irrational and $j\ge1$. Thus the average of the phase of $h(P(pm)-P(rm))$ tends to zero. The zero frequency is treated as above.
