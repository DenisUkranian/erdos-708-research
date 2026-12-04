# A single inverse iterated logarithm in the uniform comparison

Let $I$ be an interval of $M$ consecutive positive integers, $J=[1,M]\cap\mathbb Z$, and $X(v)=\sum_{p\le M}w_pv_p(v)$ with $w_p\in[0,1]$. Write $h_d(x)=(x-d)_+$.

**Theorem.** Uniformly in the prices and the shift,
$$
 \sum_{v\in J}h_2(X(v))
 \le \sum_{v\in I}h_1(X(v))+ O\left(\frac{M}{\log\log M}\right).
 \tag{1}
$$
For any fixed $\rho_0>0$ and $n\ge\rho_0M$, the minimum product-cover size is at most $2n+O_{\rho_0}(n/\log\log n)$. More generally, (1) gives $2n+o(n)$ whenever $(n/M)\log\log M\to\infty$.

The analytic argument uses as an input the [finite polynomial comparison](../external_asymptotic_2026_12_04/dense-certificate.md) obtained from @begcdn's [half-sampling construction](https://github.com/begcdn/erdos-708/blob/bb2a4ae9851a5fb7dca7388cc872395f7dbbe42f/HalfSampleCertificate.lean). The faster transfer comes from two separate estimates. One makes the cost of replacing low prices proportional to the price cutoff. The other bounds the number of supported moduli using the elementary divisor identity for $\log n$. The earlier [quantitative bound](../external_asymptotic_2026_12_04/rate.md) used a uniform $L^1$ approximation of the weak prices and counted moduli by excluding a fixed set of primes.

## 1. Replace the weak field by two different constants

First use the following variance bound for first occurrences of a set $S$ of primes at most $\sqrt M$. Put $Y(v)=\sum_{p\in S}w_p1_{p\mid v}$, $m=\sum_{p\in S}w_p/p$, and suppose $w_p\le b\le1$. For either interval $H=I,J$,
$$
 \frac1M\sum_{v\in H}(Y(v)-m)^2\le bm+3b^2.
 \tag{2}
$$
Expand the square as a sum of products of centered indicators. A pair of distinct primes has product at most $M$, and each divisibility mean differs from its reciprocal by at most $1/M$. Thus the off-diagonal centered product has absolute mean at most $3/M$. On the diagonal the bound is $1/p+3/M$. Since $|S|^2\le M$, summing these errors yields (2).

If the reciprocal mean from all primes up to $\sqrt M$ is at least eight, apply (2) with $b=1$. Chebyshev gives that their load is below two on at most half the canonical rows, since $(m+3)/(m-2)^2\le1/2$ for $m\ge8$. The canonical sum of $\min(X,2)$ is at least $M$, while the target sum of $\min(X,1)$ is at most $M$. The full linear sum of $X$ on $I$ is at least the sum on $J$ by counting multiples of all prime powers. Subtracting the caps proves the comparison in this branch.

For the remaining branch let $Y$ denote the first-occurrence load from the weak primes $p\le\sqrt M$ with $w_p<b$, and let $m<8$ be its reciprocal mean. Delete higher weak powers and weak primes above $\sqrt M$. The source loss is at most $2bM$, by $\sum_{k\ge2}1/[k(k-1)]=1$ and the fact that a canonical integer has at most one prime factor exceeding $\sqrt M$. Their deletion lowers the target hinge. If $m<b$, discard $Y$ too, paying at most $mM$ on the source by the canonical multiple counts.

If $m\ge b$, take $r=\min(m/3,1/2)>0$. For every real $x$,
$$
 (x-r)_+\le \frac{x^2}{4r}.
$$
For $x\le r$ this is direct, while for $x>r$ it follows from $(x-2r)^2\ge0$. In the source hinge replace $Y$ by $m+r$ and on the target replace it by $m-r$. On the source the extra cost is at most $(Y-m-r)_+$. On the target it is at most $(m-Y-r)_+$. Their averages are each $O(b)$ by (2), since $r\ge m/16$ and $b\le m\le8$. In the discarded case use $m=r=0$ after recording its error.

The reason the two constants are permissible is the following pointwise inequality. For every common nonnegative background $s$ and nonnegative remaining load $W$ set $t=s+m-r$ and $d=(1-t)_+$. Then
$$
 h_2(s+m+r+W)\le (t-1)_+ + h_{2d}(W),\qquad
 h_1(s+m-r+W)=(t-1)_+ + h_d(W).
 \tag{3}
$$
If $t\ge1$, the first right-hand side is $t-1+W$, which bounds the left since $2r\le1$. If $t\le1$, it equals $(W-2+2t)_+$ and the claim follows from $t\ge2r$. The finite certificate compares $h_{2d}$ to $h_d$ without charging the difference between the two weak-price constants.

## 2. Count moduli by weighting each integer with its logarithm

The strong pool, with $w_p\ge b$, has reciprocal mass $K\le 8/b+2$. The first term controls primes at most $\sqrt M$ from the bound on their weighted mean. For larger primes the sets of canonical multiples are disjoint, and $\lfloor M/p\rfloor\ge M/(2p)$.

Let $P$ be any prime pool of reciprocal mass at most $K$ and let $f(n)$ be one if all prime divisors of $n$ belong to $P$, zero otherwise. This includes $f(1)=1$. Complete multiplicativity and $\log n=\sum_{d\mid n}\Lambda(d)$ give
$$
 \begin{aligned}
 \sum_{n\le M} f(n)\log n
 &=\sum_{a\le M}f(a)\sum_{d\le M/a} f(d)\Lambda(d)\\
 &\ll M\sum_{a\le M}\frac{f(a)}a
 \le M\prod_{p\in P}(1-1/p)^{-1}\ll M e^K .
 \end{aligned}
$$
The first bound uses Chebyshev's estimate for the von Mangoldt sum. The last uses $-\log(1-1/p)=1/p+O(1/p^2)$ uniformly. Above $\sqrt M$ the weight $\log n$ is at least $\tfrac12\log M$. Therefore the number of supported squarefree moduli at most $M$ is bounded by
$$
 N(P,M)\le \sqrt M + O(Me^K/\log M).
 \tag{4}
$$

## 3. Transfer the periodic certificate

Take $Z=\lceil1/b\rceil+1$. Truncate the strong valuations at small primes $p\le Z$ to levels $p^j\le Z^2$, and retain only the first occurrence at larger primes. The canonical loss from the small powers beyond this cutoff is at most $2M\pi(Z)/Z^2$. The larger repeats cost at most $M/Z$ by summing $1/[k(k-1)]$. The target deletions have the favourable sign. The small-prime background $s$ after truncation is periodic with period
$$
 Q=\prod_{p\le Z}p^{\lfloor2\log Z/\log p\rfloor},
 \qquad \log Q\le2\pi(Z)\log Z=O(Z).
$$
Its maximum is $O(Z)$, because the total number of retained powers is at most $2\pi(Z)\log Z/\log 2$ and $w_p\le1$.

In (3) the threshold $d$ and the term $(t-1)_+$ are periodic. The finite comparison uses a polynomial supported on products at most $M$ with coefficients of absolute value at most one. For each modulus $a$ the coefficient times its divisibility indicator has period $aQ$. Each incomplete period contains at most $Q$ multiples of $a$, giving discrepancy at most $2Q$ between the two intervals. The separate baseline $(t-1)_+$ contributes discrepancy $O(Q(Z+1))$. Consequently the transfer error, in addition to the $O(bM)$ already paid, is bounded by
$$
 O\bigl(Q(\sqrt M + M e^K/\log M + Z+1)\bigr).
$$
Choose $b=B/\log\log M$ for a sufficiently large absolute $B$. Then $Qe^K\le(\log M)^{1/2}$ for all sufficiently large $M$, and the displayed error is $O(M/\sqrt{\log M})$. This proves (1).

To pass to covers, apply (1) to an attaining dual vector and bound its source sum by $2n+\sum_J h_2(X)$. At a primal vertex there are at most $\pi(M)$ fractional positions. Rounding up adds $O(M/\log M)$ positions, which fits inside the error in (1).

[WeakPriceTransfer.lean](WeakPriceTransfer.lean) checks the first inequality of (3), the one-sided quadratic tail, and the rational variance budget $bm+3b^2\le64 b\min(m/3,1/2)$ when $0\le b\le m\le8$. The analytic estimates and the passage to the limit are proved in the text.
