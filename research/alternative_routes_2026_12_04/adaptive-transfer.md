# An adaptive transfer bound for the dense interval comparison

Put $h_t(u)=(u-t)_+$ and $X_w(v)=\sum_{p\le M} w_p v_p(v)$ with $0\le w_p\le1$. For some absolute $c>0$, uniformly in the prices and the positive interval $I$ of length $M$, the following holds for all sufficiently large $M$:
$$
 \sum_{v=1}^{M}h_2(X_w(v))
 \le \sum_{v\in I}h_1(X_w(v))
      +O\!\left(M\exp\{-c\sqrt{\log\log M}\}\right). \tag{1}
$$
In particular, if $A\subseteq[2,M]$ has size $n\ge\rho_0 M$ with fixed $\rho_0>0$, then
$$
 \tau(A,I)\le 2n+O_{\rho_0}\!\left(n\exp\{-c\sqrt{\log\log n}\}\right).
$$
We use the [finite certificate derived from the construction by @begcdn](../external_asymptotic_2026_12_04/dense-certificate.md). The proof chooses the price cutoff according to the weak reciprocal mean. For each modulus it bounds the discrepancy by both the period and the number of multiples.

## 1. Selecting the price cutoff

Let $L=\log\log M$ and take
$$
 k=\left\lfloor\frac{\sqrt L}{4096}\right\rfloor,\quad
 Y=\left\lfloor(\log M)^{1/8}\right\rfloor,\quad
 R=M^{1/(4k)},\quad
 J=\left\lfloor\frac{\sqrt L}{64}\right\rfloor.
$$
We work for $M$ large enough that $k\ge1$ and $2\le Y<R\le\sqrt M$. Write $\nu=\sum_{p\le\sqrt M}w_p/p$. Expanding the centered second moment of $\sum_{p\le\sqrt M}w_p1_{p\mid v}$ over $[1,M]$ or $I$ bounds its average by $\nu+3$. For a pair of distinct primes the joint count differs from its reciprocal product by at most $1/M$, and the two first moment corrections add at most $2/M$. The diagonal terms contribute at most $\sum w_p^2/p+3\pi(\sqrt M)/M$. The total of these errors is at most $3\pi(\sqrt M)^2/M\le3$.

If $\nu\ge8$, Chebyshev's inequality bounds the fraction of canonical integers with this load below two by $(\nu+3)/(\nu-2)^2\le1/2$. The canonical mean of $\min(X_w,2)$ is at least one, and the target mean of $\min(X_w,1)$ is at most one. The linear sum of $X_w$ increases under translation because the count of multiples of each prime power does. Subtracting these caps proves the comparison in this case.

Henceforth $\nu<8$. Set $b_j=(128/L)2^{-j}$ for $0\le j\le J$. At stage $j$, the weak primes are the $Y<p\le R$ with $w_p<b_j$, and let $\mu_j$ be the sum of $w_p/p$ over them. Stop at the first $j$ with $\mu_j\ge\sqrt L\,b_j$. If there is no such stage, choose $j=J$. Let $b=b_j$ and $\mu=\mu_j<8$ for the chosen stage. The exterior support $P$ consists of the remaining primes $Y<p\le M$, namely those with $p>R$ or $w_p\ge b$.

Its reciprocal mass $K=\sum_{p\in P}1/p$ is bounded by $L/4$ for sufficiently large $M$. Indeed, at stage zero the exterior primes with $Y<p\le R$ have reciprocal mass at most $8/b_0=L/16$. Halving at a stage that has failed costs at most $\mu_j/b_{j+1}<2\sqrt L$ in reciprocal mass. There are at most $J$ such halvings, contributing at most $L/32$. The mass of all $R<p\le M$ is $O(1+\log k)$ by partial summation from the Chebyshev bound $\pi(x)\ll x/\log x$ and the relation $\log M/\log R=4k$.

## 2. Replacing the weak load by two nearby constants

Write $Z(v)=\sum_{p\text{ weak}} w_p1_{p\mid v}$. When $\mu<b$, use zero in place of $Z$ throughout. Its canonical average is at most $\mu$ by counting multiples, so this replacement costs at most $bM$ and dropping the weak load only helps the target comparison. This case can arise only when no stage meets the stopping criterion.

Otherwise put $\sigma=\min(\mu/3,1/2)$. Use $\mu+\sigma$ on the source and $\mu-\sigma$ on the target. The errors summed over the two intervals are bounded by the sums of $(|Z-\mu|-\sigma)_+$ on them. We now show that those errors are exponentially small on the scale $\sqrt L$.

If no stage meets the stopping criterion, $b=b_J$. The same centered second moment argument as above gives an average at most $b\mu+3b^2$ on either interval, since each price is at most $b$ and the count of weak primes is at most $\sqrt M$. From $\sigma\ge\mu/16$ and $\mu\ge b$ we get
$$
 \mathbb E\,(|Z-\mu|-\sigma)_+
 \le \frac{b\mu+3b^2}{\sigma}
 \ll b_J\ll \exp(-c_1\sqrt L).
$$
Here and below an expectation on an interval is the average over its $M$ positions.

If the stopping criterion is met, replace the indicators in $Z$ by independent Bernoulli variables of means $1/p$, and write $D$ for the centered sum. For $|t|b\le1$,
$$
 \log\mathbb E e^{tD}
 \le\sum_{p\text{ weak}}\frac{e^{tw_p}-1-tw_p}{p}
 \le b\mu t^2 .
$$
The first inequality uses $\log(1+x)\le x$ for $x>-1$. The second follows from the power series and $|tw_p|\le1$. Taking $t=\min(u/(2b\mu),1/(2b))$ for each of the two tails gives
$$
 \mathbb P(|D|\ge u)\le
 2\exp\left(-\min\{u^2/(4b\mu),u/(4b)\}\right).
$$
Integrating the tails gives
$$
 \mathbb E|D|^{2k}\le 2k!(4b\mu)^k+2(2k)!(4b)^{2k}. \tag{2}
$$

On either interval the corresponding centered moment of $Z$ differs from the independent moment $\mathbb E|D|^{2k}$ by at most $3^{2k}M^{-1/2}$. To see this, expand the $2k$th power over ordered prime tuples. Each power of a repeated centered indicator $1_{p\mid v}-1/p$ reduces to a linear polynomial in $1_{p\mid v}$ with sum of absolute coefficients at most three. Every monomial in distinct labels has mean differing from the reciprocal-product mean by at most $1/M$, from the multiple count. There are at most $R^{2k}=M^{1/2}$ tuples, and each product of prices is at most one.

Since $(u-\sigma)_+\le u^{2k}/\sigma^{2k-1}$ for $u\ge0$ and $\sigma\ge\mu/16$, the bounds $k!\le k^k$ and $(2k)!\le(2k)^{2k}$ give
$$
 \mathbb E (|Z-\mu|-\sigma)_+
 \le \frac{\mu}{8}\left[
       \left(\frac{1024kb}{\mu}\right)^k+
       \left(\frac{128kb}{\mu}\right)^{2k}\right]
      +\frac{3^{2k}M^{-1/2}}{\sigma^{2k-1}}.
$$
At a successful stage the two ratios in brackets are at most $1/4$ and $1/32$, respectively. Also $\mu\ge\sqrt L\,b_J$, so the last term is at most $M^{-1/2}\exp(O(L+\sqrt L\log L))$. Thus the total weak-load replacement cost is $O(M\exp(-c_2\sqrt L))$.

## 3. Applying the certificate after the replacement

For every prime $p\le Y$, keep the valuation levels $p^i\le Y^2$. Their weighted sum is a nonnegative core load $s(v)$ with period
$$
 Q=\prod_{p\le Y}p^{\lfloor 2\log Y/\log p\rfloor},
 \qquad \log Q\le 2\pi(Y)\log Y\ll Y.
$$
Also $\sup_v s(v)\ll Y$ by the Chebyshev bound. At all exterior primes keep just their first occurrences. The canonical cost of dropping exterior repeats is at most $M\sum_{p>Y}1/[p(p-1)]\ll M/Y$. For each core prime the first dropped level exceeds $Y^2$, so its dropped canonical sum is at most $2M/Y^2$. The total omitted canonical load is $O(M/Y)$, and the target hinge only decreases when these terms are discarded.

Let $W(v)=\sum_{p\in P}w_p1_{p\mid v}$. In the case of dropping the weak load entirely use $\mu=\sigma=0$ in what follows. Put $a=s+\mu-\sigma$ and $d=(1-a)_+$. The pointwise inequalities needed after the replacements are
$$
 h_2(s+\mu+\sigma+W)\le(a-1)_++h_{2d}(W),
 \qquad
 h_1(s+\mu-\sigma+W)=(a-1)_++h_d(W).
$$
If $a\ge1$, the first inequality follows from $2\sigma\le1$. If $a\le1$, it follows from $a\ge2\sigma$, since $s\ge0$ and $3\sigma\le\mu$. The second is the exact hinge decomposition. The linear-period term $(a-1)_+$ has discrepancy $O(QY)$ across the intervals.

For the exterior comparison apply $G_d$ from the finite certificate to costs $\log p/\log M$. Each canonical set of distinct prime divisors is feasible, and the upper bound for $G_d$ applies to arbitrary target sets. Each modulus $m$ supporting a monomial is a squarefree product of primes in $P$ with $m\le M$. Its coefficient at position $v$ has absolute value at most one and period $Q$. The signed contribution of that monomial differs across intervals by at most $2Q$, since it has period $mQ$ and at most $Q$ nonzero sites per partial period. Its discrepancy is also bounded by $2(M/m+1)$ by counting multiples of $m$ directly. We use the smaller bound at each modulus.

For $t\ge2$ the number $N(t)$ of possible supporting moduli at most $t$ obeys
$$
 N(t)\ll \sqrt t+\frac{t e^K}{\log t}. \tag{3}
$$
Let $f(u)$ be the completely multiplicative indicator that every prime factor of $u$ belongs to $P$. For $u>\sqrt t$, use $\log u>\tfrac12\log t$ and the identity
$$
 f(u)\log u=\sum_{ab=u} f(a)f(b)\Lambda(b).
$$
After summing and using $\sum_{b\le x}\Lambda(b)\ll x$, the right side is at most a constant times $t\sum_{a\le t}f(a)/a\ll t e^K$. The last bound uses the Euler product and $\sum_p p^{-2}<\infty$. This proves (3), including at most $\sqrt t$ smaller integers.

Take $T=M/Q$, so $T\ge\sqrt M$ for sufficiently large $M$. Summing the periodic bound at $m\le T$ costs at most $2QN(T)$. For $m>T$ use $2(M/m+1)\le 4M/m$ and partial summation of (3). The total discrepancy is
$$
 \ll \sqrt{MQ}+\frac{M e^K(1+\log Q)}{\log M}.
$$
In fact $\log t\ge\tfrac12\log M$ for $T\le t\le M$, and the integration of the $t$ term in (3) against $dt/t^2$ gives the factor $\log Q$. The square-root term costs $O(\sqrt{MQ})$. With $K\le L/4$ and $\log Q\ll Y\le e^{L/8}$, the second term is $O(M e^{-5L/8})$. All of these discrepancies and the omitted valuation cost are $O(M\exp(-c_3\sqrt L))$. This proves (1) by combining the source and target inequalities.

Finally the dual bound is at most $2n$ plus the error in (1). Rounding a fractional vertex adds at most $\pi(M)$ positions, which is absorbed by the displayed error at fixed positive density. The [elementary argument](quantitative-transfer.md) checks the shared scalar inequalities in Lean and gets a simpler rate using a second moment. The variable-order moment estimates and the adaptive choice are proved here in writing. The unrestricted asymptotic uses the separate vanishing-density result as in the [proof overview](../external_asymptotic_2026_12_04/).
