# A source pair bound for the valuation dual

Let $J=\{1,\dots,M\}$, $A\subseteq\{2,\dots,M\}$, $n=|A|$ and $\rho=n/M$. Let $I$ consist of $M$ consecutive positive integers. Write $v_p(b)$ for the exponent of $p$ in $b$ and $t_+=\max(t,0)$. For $0\le w_p\le1$, set

$$
 X_w(b)=\sum_{p\le M} w_p v_p(b),\qquad
 \Phi_A(w)=\sum_{a\in A}X_w(a)-\sum_{b\in I}(X_w(b)-1)_+.
$$

Take $y=\exp(\sqrt{\log M})$, $z=M^{1-(\log M)^{-1/4}}$, $P=\{p:y<p\le z\}$, and $\mu=\sum_{p\in P}w_p/p$. The prices on primes up to $y$ may have arbitrary reciprocal mass. All errors here are uniform in $w,A$ and the shift of $I$.

**Theorem.** Define $A_{pq}=\{a\in A:pq\mid a\}$ and $Q_A=(2/M)\sum_{p<q,\ p,q\in P}w_pw_q|A_{pq}|$. Then

$$
 \frac{\Phi_A(w)}{M}\le \rho+\sqrt{\rho Q_A}+o(1),\qquad
 Q_A\le\mu^2.
$$

Thus $Q_A\le\rho+o(1)$ suffices for $\Phi_A(w)\le2n+o(M)$. In particular, $\mu\le\sqrt{\rho}+o(1)$ suffices at each fixed positive limiting density. At such a density, $\Phi_A(w)\ge(2+\delta)n$ for fixed $\delta>0$ requires $Q_A\ge(1+\delta)^2\rho-o(1)$.

## Transfer of the excess price of each prime

Put $s(b)=\sum_{p\le y}w_pv_p(b)$ and $W(b)=\sum_{p\in P}w_p\mathbf1_{p\mid b}$. Replacing $X_w$ by $s+W$ costs $o(M)$ on the source. This follows from Mertens' estimate for $\sum_{z<p\le M}1/p$ and $\sum_{p>y}1/(p(p-1))=o(1)$ for repeated occurrences. On the target, the replacement can only decrease the subtracted penalty. Put $u=\min(s,1)$ and $d=1-u$. At each position define

$$
 U=\sum_{p\in P}(w_p-d)_+\mathbf1_{p\mid b},\qquad
 T=\sum_{p\in P}\min(w_p,d)\mathbf1_{p\mid b}.
$$

Then $W=U+T$ and

$$
 (s+W-1)_+=(s-1)_++U+(T-d)_+ .
$$

For $s\ge1$ the identity is linear. If $s<1$ and $U>0$, some summand in $T$ equals $d$ and $T\ge d$. When $s<1$ and $U=0$, the formula follows directly.

The sum of $(s-1)_+=s-u$ over $I$ dominates its sum over $J$ up to $o(M)$. The linear term has this property by counting multiples of each prime power. The bounded term $u$ has the same mean on the two intervals up to $o(1)$ by small-prime profile transfer. The sums of $U$ on the two intervals also differ by $o(M)$. For each $p\in P$, division by $p$ preserves the small-prime valuation profile on the multiples of $p$. The profile function $(w_p-d)_+$ takes values in $[0,w_p]$ and can depend on $p$. The quotient intervals have lengths $M/p+O(1)\ge M/z-O(1)$. Their total variation errors decrease exponentially in a positive constant times $\log(M/z)/\log y=(\log M)^{1/4}$. The aggregate multiplier is $O(\sum_{p\le z}1/p)$ and the rounding errors contribute $O(\pi(z))=o(M)$. [Profile transfer, Section 1](../density_2026_11_26/PROOF.md)

Both transferred terms are nonnegative, so their target sums also cover their source sums over $A\subseteq J$, up to $o(M)$. Since $u=1-d$, this gives

$$
 \Phi_A(w)\le n+\sum_{a\in A}(T(a)-d(a))
               -\sum_{b\in I}(T(b)-d(b))_++o(M).
$$

## Pairs on the source

At $a$, choose one largest price $h$ among primes from $P$ dividing $a$. Set $R=W-h$, with $h=R=0$ for an empty list. The contribution of $h$ to $T$ is at most $d$, so $T-d\le R$. Each remaining weight $v$ satisfies $v^2\le hv$. Expanding the square of their sum gives

$$
 R^2\le 2\sum_{\substack{p<q,\ p,q\in P\\pq\mid a}}w_pw_q .
$$

Cauchy–Schwarz yields $\sum_A R\le\sqrt{nM Q_A}$. Each $|A_{pq}|\le\lfloor M/(pq)\rfloor$, hence $Q_A\le2\sum_{p<q}w_pw_q/(pq)\le\mu^2$. One can subtract from $\mu^2$ the square of the reciprocal price mass on $P\cap(\sqrt M,M]$, because two such distinct divisors cannot divide the same $a$. This proves the theorem. The rational finite-list square inequality is checked in [TailPair.lean](TailPair.lean).

## A cubic estimate

The same transfer also gives

$$
 \Phi_A(w)\le 2n+\frac{16}{81}\mu^3M+o(M).
$$

On a source row with $d>0$, retain each contributing prime independently with probability $v/d$, where $v=\min(w_p,d)$. If $N$ is the number retained, $\mathbb EN=T/d$ and convexity gives $(T-1-d)_+\le\mathbb E(dN-1-d)_+$. For an integer $k\ge3$, the maximum of $((k-1)d-1)_+/d^3$ over $0<d\le1$ is $4(k-1)^3/27$. Dividing by $\binom{k}{3}$ gives $8(k-1)^2/(9k(k-2))\le32/27$. For $k=0,1,2$ the positive part vanishes. Taking expectations gives $(T-1-d)_+\le(32/27)e_3(v)$, where $e_3$ sums products over triples of distinct divisors. The bound also holds at $d=0$. Counting multiples of $pqr$ on $J$ and using $v\le w_p$ bounds the mean of $e_3(v)$ by $\mu^3/6$. The transfer inequality finishes the proof.

For the price family $\mu=4\rho$, the pair bound yields $\Phi_A(w)/n\le1+4\sqrt{\rho}+o_\rho(1)$, at most $1.126492+o_\rho(1)$ for fixed $0<\rho\le0.001$. At $\rho=10^{-3}$ it gives coefficient two whenever $\mu\le\sqrt{0.001}$. The [mixed-incidence and cubic-moment bounds](README.md) extend both conclusions.
