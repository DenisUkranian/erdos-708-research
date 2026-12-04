# A quantitative error in the dense comparison

Write $\log_3 X=\log\log\log X$ for sufficiently large $X$ and $u_+=\max(u,0)$. The dense comparison of the external asymptotic proof gives the following explicit rate after choosing its cutoffs as functions of $X$. For arbitrary weights $0\le w_p\le1$, put $W(t)=\sum_{p\le X}w_pv_p(t)$. Uniformly in the weights and the nonnegative integer shift $s$,
$$
 \sum_{t=1}^{X}(W(t)-2)_+
 \le \sum_{t=s+1}^{s+X}(W(t)-1)_+
       +O\!\left(\frac{X}{\sqrt{\log_3 X}}\right).
 \tag{1}
$$
In particular, at density at least any fixed $\rho_0>0$ the product-cover cost is at most $2n+O_{\rho_0}(n/\sqrt{\log_3 n})$. All constants in (1) are absolute. This note derives an error rate for the dense comparison using the external row certificate.

## Reductions to bounded reciprocal mass and a periodic background

Fix $0<\eta\le1/2$. Run the weak-price reduction in [DenseComparison.lean](https://github.com/begcdn/erdos-708/blob/bb2a4ae9851a5fb7dca7388cc872395f7dbbe42f/DenseComparison.lean) with the threshold $b=(\eta/32)^2$. If the weighted reciprocal mass from primes at most $\sqrt X$ is at least eight, the large-mean lemma already gives the desired hinge comparison. Otherwise the weak-price replacement by a constant $\mu\in[0,8]$ incurs $O(\eta X)$. The external proof bounds the canonical loss from omitted powers and large weak prices by $2bX$. On each interval of length $X$ the remaining weak load deviates from its mean by at most $X\sqrt{8b+3b^2}$ in total absolute deviation. The strong pool has reciprocal mass at most
$$
 K=\frac8b+2=O(\eta^{-2}).
$$
The extra two covers primes above $\sqrt X$: their multiple sets on $[1,X]$ are disjoint, and each such prime $p\le X$ has at least $X/(2p)$ multiples there.

Now follow the [strong-price reduction](https://github.com/begcdn/erdos-708/blob/bb2a4ae9851a5fb7dca7388cc872395f7dbbe42f/DenseStrong.lean). Take $Y=\lceil1/\eta\rceil+1$ and $J=\lceil\log_2((Y+1)/\eta)\rceil+1$. Keep only the first occurrence of each strong prime above $Y$. At the smaller primes truncate the valuation at $J$. The total canonical load deleted is at most
$$
 \frac{X}{Y}+\frac{(Y+1)X}{2^J}=O(\eta X).
$$
The second term bounds the sum of the geometric tails over at most $Y+1$ small primes. Deleting the target load decreases its hinge, so this direction of comparison needs no bound on high powers in the translated interval. The constant $\mu$ and the retained small-prime prices give a nonnegative background bounded by $U=8+(Y+1)J$, with period $Q=(Y!)^J$. Hence
$$
 \log Q\le JY\log Y
    =O\!\left(\eta^{-1}\log^2(1/\eta)\right)=O(\eta^{-2}).
$$
Write $P$ for the remaining strong pool. Its reciprocal mass is still at most $K$.

## Counting the supported moduli and choosing the accuracy

For the remaining squarefree load and this periodic background, the [periodic row certificate](https://github.com/begcdn/erdos-708/blob/bb2a4ae9851a5fb7dca7388cc872395f7dbbe42f/HalfSampleFiniteBound.lean) bounds the hinge difference by at most $2Q$ per squarefree product $d\le X$ supported on $P$. The periodic background also contributes at most $2QU$ at the interval ends. These bounds follow by removing complete periods. A coefficient for modulus $d$ has absolute value at most one, vanishes away from multiples of $d$, and has period $dQ$, so a partial period contributes at most $Q$ in absolute value. [Transfer for fixed periods](https://github.com/begcdn/erdos-708/blob/bb2a4ae9851a5fb7dca7388cc872395f7dbbe42f/PeriodicDivisorTransfer.lean) · [Periodic background lemma](https://github.com/begcdn/erdos-708/blob/bb2a4ae9851a5fb7dca7388cc872395f7dbbe42f/DensePeriodic.lean)

Set $\delta=\eta/(2Q)$. To bound the number of moduli, let $S$ be the primes up to $R=\lceil\exp(\exp(C_0\eta^{-2}))\rceil$, where $C_0$ is an absolute constant chosen sufficiently large. Mertens' estimate gives
$$
 \sum_{p\in S}\frac1p=\log\log R+O(1)\ge K+\log(1/\delta).
$$
Let $D=\prod_{p\in S\setminus P}p$ and $B=\prod_{p\in S}p$. Every supported modulus is coprime to $D$. The missing reciprocal mass is at least $\log(1/\delta)$, so
$$
 \frac{\varphi(D)}{D}=\prod_{p\in S\setminus P}(1-1/p)
 \le\exp\!\left(-\sum_{p\in S\setminus P}1/p\right)\le\delta .
$$
Complete residue blocks modulo $D$ and the final partial block bound the number of supported moduli by $\delta X+B$. The background comparison therefore costs at most $\eta X+2Q(B+U)$. This is the finite omitted-prime argument of the external [modulus count](https://github.com/begcdn/erdos-708/blob/bb2a4ae9851a5fb7dca7388cc872395f7dbbe42f/DenseModuli.lean) with a quantified prime pack.

Since $B\le R^R$, we have
$$
 \log\log B\le \log R+\log\log R
       \le 2\exp(C_1\eta^{-2}),
 \qquad
 \log\log\log B=O(\eta^{-2})
$$
for an absolute constant $C_1$. Also $\log Q=O(\eta^{-2})$ and $U=O(\eta^{-1}\log(1/\eta))$. For a fixed sufficiently large absolute $A$ take $\eta=A/\sqrt{\log_3 X}$. For all sufficiently large $X$, this is at most $1/2$ and $C_1\eta^{-2}\le\tfrac12\log_3 X$. It follows that $\log\log B\le2\sqrt{\log\log X}$ and hence $\log B=o(\log X)$. Thus $2Q(B+U)=X^{o(1)}=o(\eta X)$. Adding the weak-price and valuation truncation errors proves (1).

For $n\ge\rho_0 X$, apply (1) to an attaining dual price vector and use $W(a)\le2+(W(a)-2)_+$ for each source integer. This bounds fractional covering by $2n+O(X/\sqrt{\log_3 X})$. Rounding at most $\pi(X)=O(X/\log X)$ fractional positions upward supplies an integral cover with the asserted rate. The result is uniform over all shifts.
