# The one-third threshold for an optimal dual vector

Let \(A\subseteq[2,M]\), \(n=|A|\), and let \(I\) be an interval of \(M\) positive integers. Put \(X_w(v)=\sum_{p\le M}w_pv_p(v)\) and
\[
 \Phi(w)=\sum_{a\in A}X_w(a)-\sum_{b\in I}(X_w(b)-1)_+,\qquad 0\le w_p\le1.
\]
Write \(\mathcal O=\max\Phi\).

**Theorem 1.** Take any optimal vector \(w\). Define
\[
 L(b)=\sum_{0<w_p\le1/3}w_p v_p(b),\qquad
 K(b)=\sum_{w_p>1/3}v_p(b).
\]
There is a vector \(v\) with all prices in \([0,1/2]\cup\{1\}\) satisfying the exact bound
\[
 0\le\Phi(w)-\Phi(v)
 \le \sum_{\substack{b\in I\\1\le K(b)\le2\\L(b)<2/3}} L(b).
 \tag{1}
\]
Consequently, uniformly over \(A\) and all shifts,
\[
 \mathcal O \le 2n+M\sum_{0<w_p\le1/3}\frac{w_p}{p-1}+o(M).
 \tag{2}
\]
In particular, if \(n\ge\rho M\) with \(\rho>0\), an excess of \(\delta n\) requires \(\sum_{0<w_p\le1/3}w_p/p\ge\delta\rho/2-o(1)\) **in every optimum**. An optimum with all positive prices strictly above \(1/3\) gives coefficient two. Active primes may lie anywhere and may include small primes and repeated occurrences.

**Theorem 2.** The background may have nonvanishing mass. Let \(w\) satisfy \(\Phi(w)\ge\mathcal O-\epsilon M\). For an arbitrary set of primes \(\mathcal B\) write
\[
 \mu=\sum_{p\in\mathcal B}w_p/p,\qquad Q=\sum_{p\in\mathcal B}w_p^2/p .
\]
If \(\mu\ge1\) then \(\mathcal O\le2n+O(M\sqrt Q+\epsilon M)+o(M)\). If \(d=1-\mu>0\), assume that every nonzero price on the remaining primes is at least \(d/3+\gamma\). For any fixed positive lower bounds on \(d,\gamma\) we have
\[
 \mathcal O\le 2n+O_{d,\gamma}\bigl(M(\sqrt Q+\epsilon)\bigr)+o(M).
 \tag{3}
\]
In particular, \(Q=o(1)\) and \(\epsilon=o(1)\) give the desired coefficient in this range. With \(\mathcal B=\{p:0<w_p\le a\}\) it suffices to have small \(Q\) and a fixed positive margin in \(\mu+3a>1\). The case \(d\to0\) with \(Q=o(1)\) follows by replacing the background by one at additional cost \(o(M)\).

## 1. Exact cost of a change of dual prices

The fractional covering program minimizes \(\sum_b z_b\) under \(z_b\in[0,1]\) and \(\sum_b z_b v_p(b)\ge\sum_{a\in A}v_p(a)\) for every \(p\le M\). The all-ones vector is feasible because \(I\) contains at least as many multiples of each prime power as \([1,M]\). Its dual maximum is \(\mathcal O\). Indeed, the dual prices are nonnegative, and reducing a price above one to one cannot lower the objective: the target penalty varies linearly on the full segment at every multiple of the prime, and available total valuation is at least the demand.

Let \(z\) be an optimal fractional cover. Define
\[
 s_p=\sum_{b\in I}z_bv_p(b)-\sum_{a\in A}v_p(a)\ge0,\qquad
 D(x,z)=(x-1)_+-z(x-1)\ge0.
\]
The exact gap for any \(v\ge0\) is
\[
 \mathcal O-\Phi(v)=\sum_{b\in I}D(X_v(b),z_b)+\sum_p v_p s_p .
 \tag{4}
\]
This follows by expanding \(\Phi(v)\) and interchanging the linear sums. At an optimal \(w\) both contributions vanish. Hence \(s_p=0\) when \(w_p>0\), \(z_b=0\) when \(X_w(b)<1\), and \(z_b=1\) when \(X_w(b)>1\). Ties \(X_w(b)=1\) allow arbitrary complementary row values. For a new price vector supported within the support of \(w\), the loss is precisely the first term of (4).

## 2. Proof of Theorem 1

Fix all prices at most \(1/3\). Send prices in \((1/3,2/3]\) to \(1/2\), and those above \(2/3\) to one. Count occurrences with multiplicity. For \(K=0\) the load is unchanged. For \(K\ge3\) both loads exceed one and \(D=0\). For \(K=2\), if one of the old prices exceeded \(2/3\), both loads exceed one. Otherwise the new load is \(1+L\) and \(D\le L\) always. If \(L\ge2/3\) the old load exceeds one, giving \(D=0\).

When \(K=1\) and the old price exceeds \(2/3\), the new load is \(1+L\), giving \(D\le L\) and zero cost for \(L\ge2/3\). A moderate price \(1/3<w\le2/3\) gives new load \(1/2+L\). If it is at least one then \(D\le L-1/2\le L\), and both loads exceed one for \(L\ge2/3\). If it is below one, positive cost is possible only at \(w+L\ge1\), giving \(L\ge1/3\) and \(D\le1/2-L\le L\). Equation (4) and the [local Lean inequalities](OptimalThird.lean) give (1). The cost is at most one per row even for very high prime powers.

For each prime discard its at most one target position divisible by the first power \(p^j>M\). The discarded rows number at most \(\pi(M)\) and cost \(O(\pi(M))\). On other rows sum the full light load over powers \(p^j\le M\). Each has at most \(M/p^j+1\) multiples. The number of prime powers \(\le M\) is \(o(M)\), since first powers number \(\pi(M)=o(M)\) and higher powers number at most \(\sqrt M\log_2 M\). The right-hand side of (1) is thus at most \(M\sum_{0<w_p\le1/3}w_p/(p-1)+o(M)\).

Apply the [hinge comparison for light and unit prices](FullMixedCore_RU.md) to \(v\). It gives \(\Phi(v)\le 2n+o(M)\) because \(X_v(a)-2\le(X_v(a)-2)_+\), proving (2). Passing to an integral cover costs at most \(\pi(M)=o(n)\) when \(n\ge\rho M\). A primal vertex has at most \(\pi(M)\) strictly fractional coordinates, and rounding them upward preserves feasibility. The claimed necessary condition follows from \(1/(p-1)\le2/p\).

## 3. Concentration of an arbitrary background

For (3) we may assume \(\sum w_p/p<1.263\). Otherwise the [large weighted-mass bound](MassThreshold_RU.md) gives \(\Phi(w)\le2n-M/4000+o(M)\), and the assertion for \(\mathcal O\) follows from the hypothesis on \(\epsilon\).

Let \(C(v)=\sum_{p\in\mathcal B}w_p v_p(v)\) and retain only prime powers up to \(M\) to obtain \(C^\flat\). This agrees with the full load on the canonical interval and differs at at most \(\pi(M)\) target rows. On either interval,
\[
 \frac1M\sum_v |C^\flat(v)-\mu|\le4\sqrt Q+o(1).
 \tag{5}
\]
To prove this, put \(Y(v)=\sum_{p\in\mathcal B,\,p\le\sqrt M}w_p\mathbf1_{p\mid v}\) and \(m_Y=\sum_{p\in\mathcal B,\,p\le\sqrt M}w_p/p\). Counting multiples of single primes and of pairs gives
\[
 \mathbb E(Y-m_Y)^2\le Q+o(1),
\]
because the errors \(\pi(\sqrt M)^2/M\) and \(\pi(\sqrt M)/M\) vanish and \(m_Y=O(1)\). For \(p>\sqrt M\), Cauchy–Schwarz and Mertens' estimate give \(m_>=\mu-m_Y\le\sqrt Q\sqrt{\log2+o(1)}\). The mean load from their first occurrences is at most \(m_>+o(1)\). Higher powers have total mean at most
\[
 \sum_{p\in\mathcal B}w_p/[p(p-1)]+o(1)
 \le\sqrt Q\left(\sum_{p\ge2}\frac1{p(p-1)^2}\right)^{1/2}+o(1)
 \le\sqrt Q+o(1).
\]
Adding gives (5). Replacing the background by the constant \(\mu\) in both hinges costs at most \(8M\sqrt Q+o(M)\), since truncating the target background first can only reduce the penalty. For \(\mu\ge1\) the target hinge is \(\mu-1\) plus the residual linear load. The source hinge is at most this same constant plus the source residual linear load, which the target total dominates by counting multiples. For \(d\to0\), additionally replace \(\mu\) by one at cost \(O(dM)\).

## 4. Stable rounding above the effective one-third threshold

Let \(d=1-\mu>0\) and \(a=d/3+\gamma\). Keep the background prices and residual zeros fixed. Replace positive residual prices by
\[
 v_p=
 \begin{cases}
   d/2,& w_p\le2d/3,\\
   d,& 2d/3<w_p<d,\\
   w_p,& w_p\ge d.
 \end{cases}
 \tag{6}
\]
All coordinates satisfy \(v_p\le3w_p/2\). Denote the actual row loads by \(x=X_v(b)\) and \(y=X_w(b)\), put \(e=C(b)-\mu\) for the background deviation, and set \(\eta=\frac12\min(d/3,\gamma)\).

For \(|e|<\eta\) distinguish the number of positive residual occurrences, counted with multiplicity.

- If there are none, or just one of unchanged price, then \(x=y\).
- Two moderate occurrences, or just one rounded to \(d\), give \(x=1+e\) and \(D(x,z_b)\le |e|\).
- One moderate occurrence gives \(x<1\) and \(y\le1-\eta\).
- For at least three occurrences, or two with one old weight above \(2d/3\), we have \(x>1\) and \(y\ge1+\eta\). A triple has old weight at least \(d+3\gamma\) and the indicated pair has old weight exceeding \(d+\gamma\). Their new weights sum to at least \(3d/2\).

Here a moderate price satisfies \(w_p\le2d/3\). In the third case \(D(x,z_b)=z_b(1-x)\le D(y,z_b)/\eta\). In the fourth, \(x\le3y/2\) gives
\[
 D(x,z_b)=(1-z_b)(x-1)
 \le\left(\tfrac32+\frac{1}{2\eta}\right)D(y,z_b).
\]
On all other rows the universal bound is \(D(x,z_b)\le1+\frac32 D(y,z_b)\). When \(x\le1\), one suffices. For \(x\ge1,y\le1\) we have \(x\le1.5\), and for \(x\ge1,y\ge1\) we use \(x-1\le1.5(y-1)+.5\).

Thus outside the exceptional rows carrying high background prime powers,
\[
 D(x,z_b)\le C_\eta D(y,z_b)+|e|+\mathbf1_{\{|e|\ge\eta\}},
 \qquad C_\eta=\max(1/\eta,3/2+1/(2\eta)).
 \tag{7}
\]
On exceptional positions apply the universal bound separately. Equations (4), (5) and (7), together with \(v_p\le3w_p/2\), give
\[
 \mathcal O-\Phi(v)
 \le (C_\eta+3/2)\epsilon M
      +4(1+1/\eta)M\sqrt Q+o(M).
 \tag{8}
\]

It remains to bound \(\Phi(v)\). Replace the background by its constant at cost \(8M\sqrt Q+o(M)\). Write the remaining load as \(\widetilde X=dZ+R\), where \(Z\) uses \(\min(v_p/d,1)\) and \(R\) uses \((v_p-d)_+\). If \(R>0\) then \(Z\ge1\). Hence
\[
 (\widetilde X-d)_+=R+d(Z-1)_+,\qquad
 (\widetilde X-(1+d))_+\le R+d(Z-2)_+ .
\]
Counting multiples pays for the linear part \(R\). The normalized prices in (6) belong to \(\{0,1/2,1\}\), so their hinge comparison already holds. This yields \(\Phi(v)\le2n+8M\sqrt Q+o(M)\). Adding (8) proves (3).

This effective one-third test uses either optimality or a controlled dual gap. A possible counterexample must satisfy stronger conditions than mixing prices on either side of \(1/2\). A substantial mass of prices up to \(1/3\) remains necessary. For backgrounds lacking concentration or abundant triple ties the argument alone leaves coefficient two open.

## 5. A necessary second moment for prices at most one third

**Corollary.** If a sequence of exact dual optima satisfies
\[
 Q_{1/3}=\sum_{0<w_p\le1/3}w_p^2/p=o(1),
\]
then \(\mathcal O\le2n+o(M)\). Positive prices above \(1/3\) may approach \(1/3\) from above. The reciprocal mass of prices up to one third may have a positive limit.

Take \(\mathcal B=\{p:0<w_p\le1/3\}\) and \(\mu=\sum_{p\in\mathcal B}w_p/p\). Fix \(0<\theta<1/2\). When \(\mu\le\theta\), Theorem 1 bounds the excess by \(2\theta M+o(M)\). At \(\mu\ge1-\theta\) the background estimate bounds it by \((\theta+8\sqrt {Q_{1/3}})M+o(M)\), raising the constant to one only when \(\mu<1\). In the remaining range \(d,\mu\ge\theta\), every positive residual price is strictly greater than \(1/3=d/3+\mu/3\). Use \(\gamma=\mu/3\) and \(\eta=\frac12\min(d/3,\gamma)\ge\theta/6\) in (8). In all cases,
\[
 \frac{\mathcal O-2n}{M}
 \le 2\theta+\left(12+\frac{24}{\theta}\right)\sqrt{Q_{1/3}}+o_\theta(1).
 \tag{9}
\]
Take \(M\to\infty\) and then \(\theta\to0\).

In particular, suppose \(n/M\ge\rho>0\) and \(\tau(A,I)\ge(2+\delta)n\) along a sequence with fixed positive \(\rho,\delta\), and put \(g=\delta\rho\le1\). LP rounding gives \((\mathcal O-2n)/M\ge g-o(1)\). Inserting \(\theta=g/4\) into (9) gives
\[
 \liminf_{M\to\infty}\sum_{0<w_p\le1/3}\frac{w_p^2}{p}
 \ \ge\ \frac{g^4}{46656}.
 \tag{10}
\]
Every such optimum satisfies \(\sum_p w_p/p<1.263\) for large \(M\). Prices below any \(\alpha>0\) therefore contribute at most \(1.263\alpha\) to (10). Choose a sufficiently small fixed \(\alpha=\alpha(g)>0\). Even after dropping prices below \(\alpha\) a positive reciprocal mass in \([\alpha,1/3]\) is necessary, so arbitrarily small prices alone cannot account for this obstruction.
