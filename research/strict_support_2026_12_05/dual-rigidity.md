# Necessary price conditions for a fixed-density obstruction

Use the valuation covering LP with one variable in $[0,1]$ per target position. For a prime price vector $z$ with $0\le z_p\le1$, put $W(t)=\sum_p z_pv_p(t)$ and write
$$
 \Phi(z)=\sum_{a\in A}W(a)-\sum_{b\in I}(W(b)-1)_+.
$$
The maximum of $\Phi$ is the fractional optimum. If $n/M$ is bounded below and an integral cover of size $2n-1$ fails, a maximizing vector has $\Phi(z)\ge2n-o(M)$ because LP vertex rounding adds at most $\pi(M)=o(M)$ positions. The following are necessary conditions along any such sequence:
$$
 \lim z_p=0\quad\hbox{for each fixed prime }p,\qquad
 \lim_{b\downarrow0}\limsup_{M\to\infty}
 \sum_{\substack{p\le\sqrt M\\ z_p\le b}}\frac{z_p}{p}=0.
$$
The second says that infinitesimal weights cannot retain positive total reciprocal mass by moving to larger prime bases.

## Comparison retaining a stronger threshold

We use the half-sample certificate from the proof by begcdn. With a bounded periodic background $u(t)\ge0$ and a pool $P$ of primes of bounded reciprocal mass, set $V(t)=\sum_{p\in P}z_p1_{p\mid t}$, $a(t)=(u(t)-1)_+$, and $v(t)=(1-u(t))_+$. The certificate $C_v(t)$ in the published proof satisfies
$$
 C_v(t)\le (V(t)-v(t))_+\quad(t\in I),\qquad
 C_v(t)\ge (V(t)-2v(t))_+\quad(1\le t\le M).
$$
The stronger source threshold is already in that proof. In the first hit step of `cert_reference`, `top_pivot_bound` and the exact certificate for the tail give $V-2v\le C_v$. The same argument gives $C_v\ge0$ by nonnegativity of the pivot rows on a canonical integer. Only the final relaxation from $2v$ to $v+1$ was needed there. [Certificate](https://github.com/begcdn/erdos-708/blob/bb2a4ae9851a5fb7dca7388cc872395f7dbbe42f/HalfSampleCertificate.lean).

The polynomial expansion of the certificate is over squarefree, $P$-supported products at most $M$. For a bounded reciprocal mass that family has $o(M)$ elements uniformly. Coefficients are bounded and periodic with the period of $u$, so each summand transfers between the two intervals with error $O(Q)$ for fixed period $Q$. This is the same estimate used in the existing periodic comparison. The transfer also permits any fixed periodic indicator mask, by multiplying every coefficient by that mask. [Periodic comparison and coefficients](https://github.com/begcdn/erdos-708/blob/bb2a4ae9851a5fb7dca7388cc872395f7dbbe42f/HalfSampleFiniteBound.lean) · [Counting supported moduli](https://github.com/begcdn/erdos-708/blob/bb2a4ae9851a5fb7dca7388cc872395f7dbbe42f/DenseModuli.lean).

Since $a+C_v\le(u+V-1)_+$ on the target, the resulting price cap on chosen canonical rows is
$$
 u+V-a-C_v\le
 \begin{cases}
 2-u,&0\le u\le1,\\
 1,&u\ge1.
 \end{cases}
$$
Indeed, in the first case $V-C_v\le2(1-u)$, and in the second $v=0$, so $C_v\ge V$. On unchosen rows $a+C_v\ge0$.

## Every fixed prime's price tends to zero

For a fixed prime $p_0$ and $\gamma>0$, suppose $z_{p_0}\ge\gamma$. Fix an integer $J\ge 2/\gamma$. Carry out the small/large and weak/strong splits of the published dense comparison, with $p_0$ always in the fixed periodic part and with $p_0$-valuation truncation at least $J$. The large-mean estimate at the end lets us assume the reciprocal price mean up to $\sqrt M$ is at most eight.

In the bounded-mean case, approximate $W$ by $u+V$ as in the published proof: keep finitely many small-prime valuations to fixed truncation and replace weak first-occurrence prices up to $\sqrt M$ by their reciprocal mean. Include the fixed prime in $u$. The canonical error in the source upper comparison and the target error in the lower comparison can be chosen arbitrarily small relative to $M$. The high prime-power and weak-prime errors are precisely the one-sided comparisons in that proof. All approximations can be chosen with errors below $p_0^{-J}/10$ times $M$, and the reciprocal mass of the retained strong pool is bounded for fixed approximation parameters. [Approximation estimates](https://github.com/begcdn/erdos-708/blob/bb2a4ae9851a5fb7dca7388cc872395f7dbbe42f/DenseComparison.lean).

On the periodic class $p_0^J\mid t$, $u\ge2$. Here the identities
$$
 (u+V-2)_+=u+V-2,qquad (u+V-1)_+=u+V-1
$$
allow direct linear transfer. Each periodic contribution transfers with $O(Q)$ boundary loss; each distinct-prime term transfers with $O(Q)$ loss, hence in total $o(M)$ since $|P|\le\pi(M)$. The class has $M/p_0^J+O(1)$ terms. On its complement, apply the ordinary hinge certificate with the periodic mask. This gives a strict hinge margin $M/p_0^J-o(M)$ for $u+V$, and a strict margin of at least $M/(2p_0^J)$ for $W$ for large $M$. Thus $\Phi(z)\le2n-M/(2p_0^J)$, impossible in an obstruction sequence.

## The weak-price mass tends to zero

Assume the small-prime reciprocal mean is bounded. For a threshold $b$ between zero and one, the same published approximation replaces all weak-price first occurrences up to $\sqrt M$ by their mean $\mu=\sum_{p\le\sqrt M,z_p\le b}z_p/p$. The $L^1$ error is $O(\sqrt b\,M)$ uniformly, by the distinct-prime variance estimate. Weak higher powers and weak primes above $\sqrt M$ contribute $O(bM)$ on the canonical side and only help the target. Fixed truncation parameters for the strong prices can make their canonical error arbitrarily small. The periodic background of this approximation is $u(t)\ge\mu$. The source cap in the first section gives
$$
 \Phi(z)\le (2-\min(\mu,1))n+O(\sqrt b\,M)+o_b(M),
$$
with an arbitrarily small additional $\varepsilon M$ from the choice of fixed truncation. Let $M\to\infty$ first, then $b\downarrow0$, and use $n\ge \rho_0 M$ for some $\rho_0>0$.

For both arguments, a mean at least eight can in fact be excluded by a fixed strict margin independently of the approximation. Write $U$ for the canonical first-occurrence load from $p\le\sqrt M$ and $\nu=\sum_{p\le\sqrt M}z_p/p$. It has $EU\ge\nu-o(1)$ and $E U^2\le\nu^2+\nu$. Hence
$$
 E\min(2,U)\ge 2-\frac{E(U-\nu)^2}{4(\nu-2)}
 \ge 2-\frac{\nu(1+o(1))}{4(\nu-2)}\ge\tfrac32
$$
for $\nu\ge8$ and sufficiently large $M$. The square inequality holds pointwise by completing a square for $U\le2$ and is immediate for $U>2$. Using the linear supply comparison, $\sum_{t=1}^M(W(t)-2)_+\le\sum_{b\in I}(W(b)-1)_+-M/2$, so $\Phi(z)\le2n-M/2$ in this case as well.

The two-hit argument then gives [a strict bound above the density threshold](density-threshold.md).
