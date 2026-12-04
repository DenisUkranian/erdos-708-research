# A factorial-moment transfer for several light companions

Fix an integer $r\ge1$, let $H\to\infty$, and choose $Y=Y(H)\to\infty$. Take any light primes $\mathcal L\subseteq(Y,H^{1/(r+1)}]$ and spare primes $\mathcal Q\subseteq(\sqrt H,H]$. We may assign each light an independent retention probability $w_p\in[0,1]$ and each spare an independent retention probability $v_q\in[0,1]$. Put
$$
 \lambda=\sum_{p\in\mathcal L}\frac{w_p}{p},\qquad B=\sum_{q\in\mathcal Q}\frac{v_q}{q}.
$$
Assume $\lambda$ is bounded. Fix a modulus $D$ coprime to every listed prime, and fix a residue class modulo $D$. Let $S_r$ be the proportion of the canonical integers in the class that have a retained spare and at least $r$ retained lights. Let $T_r$ be the proportion of the integers in the same class in a shifted length-$H$ interval that have at least $r$ retained lights. Where retention is used, proportions are averaged over that randomness.

Let $f_r$ be the piecewise-linear interpolation on $[0,\infty)$ of the values $f_r(j)=1/\binom{r+j}{r}$ for integers $j\ge0$. Then, uniformly in the shift, residue, weights and prime families,
$$
 T_r-S_r\ \ge\
 \frac{\lambda^r}{r!}\bigl(f_r(\lambda)-B\bigr)-o(1).
 \tag{1}
$$
Consequently a sufficient condition for this transfer is $B\le f_r(\lambda)$. For $0\le\lambda\le1$ this is the explicit affine bound $B\le 1-r\lambda/(r+1)$. In particular, for every $r$ the condition $\lambda\le1/4$ guarantees surplus at least $(11/200)\lambda^r/r!-o(1)$, using $B\le\log2+o(1)<139/200+o(1)$. The result also works with $D=o(\log H)$.

## Proof

Write $K$ for the number of retained lights in a uniformly selected target row in the prescribed residue. For $k=r,r+1$ all $k$-fold light products are at most $H$. The Chinese remainder theorem gives intersection probability $1/\prod_{p\in S}p+O(D/H)$ for every such product. Its contribution to the factorial moment is multiplied by $\prod_{p\in S}w_p$. The sum of floor errors over all $k$-sets is $o(1)$ since
$$
 \frac{D}{H}\pi(H^{1/(r+1)})^k=O_r\left(\frac{D}{(\log H)^{r+1}}\right)
$$
for $k=r+1$, and the $k=r$ bound is smaller. Repeated primes in the expansion of $\lambda^k$ have total contribution $O_r(\lambda^{k-1}/Y)$ for $k\ge2$. Thus $F_k=\mathbb E\binom Kk=\lambda^k/k!+o(1)$ for both moments.

When $F_r>0$, give a row with $K=k$ the weight $\binom kr/F_r$ in a new probability law. Its mean excess above $r$ is
$$
 \mathbb E_* (K-r)=(r+1)F_{r+1}/F_r.
$$
The successive drops of $f_r$ at integer arguments are $f_r(j)-f_r(j+1)=r f_r(j)/(r+j+1)$. They decrease because both factors decrease. Hence the interpolation is convex. Jensen's inequality after the change of measure gives
$$
 T_r=F_r\mathbb E_*\frac1{\binom Kr}
 \ \ge\ F_r f_r\bigl((r+1)F_{r+1}/F_r\bigr).
$$
Where $\lambda$ is bounded away from zero this yields the asserted main term for $T_r$ by uniform moment estimates. Uniform absolute error also holds down to zero, as can be seen by taking a fixed lower bound on $\lambda$, applying the estimate there and then letting that lower bound decrease. On the remaining range the claimed main term for $T_r$ is small by $\lambda^r/r!$.

For the canonical event, use the union bound on suitable products $q\prod_{p\in S}p$ where $q\in\mathcal Q$, $S\subseteq\mathcal L$, $|S|=r$. Canonical products above $H$ cannot contribute. For the others the probability is at most the reciprocal product plus $O(D/H)$. Sum the errors first over $q$ at fixed $d=\prod_{p\in S}p$. There are none unless $H/d>\sqrt H$. Otherwise [the binomial counting bound](sparse-counting.md) gives $O(H/(d\log H))$ choices for $q$. The errors are therefore at most $O(D\lambda^r/(r!\log H))$. Summing reciprocal products with their retention weights and dropping the compatibility restriction gives $S_r\le B\lambda^r/r!+o(1)$. Combining the two bounds proves (1).

The inequality $\log2<139/200$ follows from $\log2\le2(1/3+1/81+1/1080)$, using a geometric bound on the tail of the series for $2\operatorname{arctanh}(1/3)$.

This extends the single-light comparison in the low-intensity range to a crossing that demands several marked companions, including within a fixed residue class. It does not allocate one joint target hinge across all possible companion thresholds, nor does it address the full intensity range of the unrestricted comparison.
