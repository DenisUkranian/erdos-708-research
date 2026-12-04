# A growing core for mixtures of light and unit prices

**Theorem.** Let \(y\to\infty\) and \(\log y=o(\log M)\). Give the primes \(p\le y\) arbitrary prices in \([0,1]\). For exterior primes \(p>y\) write
\[
 m=\sum_{p>y}w_p/p,\qquad D(m)=\min(1,\sqrt{1+2m}-1).
\]
If all positive exterior prices lie in \((0,D(m)/2]\cup\{1\}\), then for \(X(v)=\sum_pw_pv_p(v)\) and each fixed \(t_0\ge0\),
\[
 \sum_{v\le M}(t_0+X(v)-2)_+
 \le \sum_{b\in I}(t_0+X(b)-1)_+ + o(M)
 \tag{1}
\]
uniformly over intervals \(I\) of \(M\) positive integers, prices and \(t_0\). Alternatively, for some \(0<\beta\le1/2\) we allow the exterior range
\[
 \{0\}\cup[\beta,D(m)/2]\cup[1-\beta/400,1].
\]
For example, when \(m\ge1.12\) arbitrary light prices up to \(0.4\) may be combined with unit prices.

## A filter depending on the core

Suppose \(b(v)\in[0,1]\) depends only on the valuation profile of the primes \(\le y\) and let \(\mu_b\) be its model mean under independent geometric valuations. Use the [small-profile law](ReciprocalMass.md) on long windows. For fixed degree \(k\), admissible monomials in \(k\) distinct exterior divisors multiplied by \(b(v)\) transfer with factor \(\mu_b\) and total error \(o(M)\) if their absolute coefficients are bounded by a constant times the product of their label weights and the weighted mass is bounded. For products up to \(M^{1-\xi}\) divide by the product, preserving the small profile. In the normalization by \(M\) the error per monomial is \(o(1)\) times its reciprocal weight. In the remaining band fix all factors except the largest. Its logarithmic exponent is at least \((1-\xi)/k\) and ranges over an interval of width at most \(\xi\). Its reciprocal mass is \(O_k(\xi)+o(1)\) by Mertens. Sum over the remaining labels with their weights, then take \(\xi\to0\). The same argument transfers the constant monomial. For full profiles first truncate the valuations at a fixed level \(J\). On a window of length \(H\gg M^\eta\) the mismatch probability is at most \(\sum_{p}p^{-J-1}+\pi(y)/H\). Finally take \(J\to\infty\).

The [main mixed-price proof](UnitMixedBudget_RU.md) also holds with the multiplier \(b(v)\) on both sides. Transfer the light prefix by the [filtered two-spare-prime argument](MixedPairCredit_RU.md). The heavy increment monomials transfer as above, and the numerical budget acquires the common factor \(\mu_b\ge0\). The normalized weighted mass may vary for each fixed support of bounded weighted mass: at mass \(\ge u=3-\sqrt3\) use the quadratic estimate in the [growing-core proof](SubpowerCore_RU.md) with the same transfer of monomials through degree two. Otherwise, even after raising the heavy prices to one the total mass is below \(1.27\). For near-unit heavy prices satisfying \(\epsilon\le\beta/400\) this follows from \(\epsilon\le1/800\) and \(u/(1-1/800)<1.27\). The target cost of changing the heavy prices is still at most \(0.01(b_H+c)\). Discard the heavy primes \(q>M^{1-\eta}\) with error \(O(\eta M)\) and \(\eta\to0\) as in the main argument. In the large-mass case the weighted support bound is needed only for the full linear terms. The auxiliary thinning uses prices with total mass exactly \(u\).

## The cap on a nearly saturated profile

Let \(W(v)=\sum_{p>y}w_p\mathbf1_{p\mid v}\). For every \(0\le d\le1\) set \(a(d)=\max(1-d,(2-d)/3)\). For integers \(k\ge0\) we have
\[
 \min(k,1+d)\ge k-a(d)\binom k2 .
\tag{2}
\]
It suffices to check the vertices \(d=0,1/2,1\), since both sides are affine between vertices at fixed \(k\). The case \(k=0,1\) gives equality. For \(k\ge2\), clearing denominators gives the three integer inequalities in the Lean file.

If \(m\ge d+d^2/2\), lower the auxiliary weights to mass \(m_0=d+d^2/2\) and independently thin the labels with these probabilities. Concavity of the cap and (2) give a conditional canonical mean for \(b(v)\min(W(v),1+d)\) of at least
\[
 \mu_b(m_0-a(d)m_0^2/2)-o(1)\ \ge\ \mu_b d-o(1),
\]
The scalar bounds follow from \(a(d)(1+d/2)^2\le1\). Their common denominator was checked in Lean. Indeed \((1-d)(1+d/2)^2=1-3d^2/4-d^3/4\le1\) and \((2-d)(1+d/2)^2=2+d-d^2/2-d^3/4\le3\). The mean target cap \(b(v)\min(W(v),d)\) is at most \(\mu_b d+o(1)\), and the means of the linear terms \(bW\) agree up to \(o(1)\). This proves the comparison at thresholds \(1+d\) and \(d\) on these filtered profiles.

## The remaining profiles and restoration of the core

When \(m\ge3-\sqrt3\) the unfiltered canonical cap \(\min(W,2)\) already has mean \(\ge1-o(1)\). Adding the nonnegative core load can only increase it. The target cap is always \(\le1\), and the total target linear load dominates the canonical total by counting multiples. Assume now \(m<3-\sqrt3\). Dropping repeated exterior occurrences costs \(o(M)\) on the source and only reduces the target penalty.

Denote the small-core price including \(t_0\) by \(T(v)\). Separate \((T-1)_+\) as in the [growing-core proof](SubpowerCore_RU.md). Its target mean dominates the source mean up to \(o(1)\) because \(T-\min(T,1)\) is the difference between a linear load and a bounded profile function. The remaining thresholds are \(1+d,d\) with \(d=1-\min(T,1)\). Choose a grid of mesh \(1/J\) for \(d\) and use cell indicators \(b(v)\). Replacing \(d\) by a neighboring grid point changes the sum of the errors of both hinges by at most \(2M/J\).

At each fixed grid point with \(d\le D(m)\) we have \(m\ge d+d^2/2\) and apply (2). Otherwise \(d>D(m)\). Normalize by putting \(u_p=\min(w_p/d,1)\), \(Z=\sum_{p>y}u_p\mathbf1_{p\mid v}\) and \(R=\sum_{p>y}(w_p-d)_+\mathbf1_{p\mid v}\). Then
\[
 (W-d)_+=R+d(Z-1)_+,\qquad
 (W-1-d)_+\le R+d(Z-2)_+.
\]
The normalized light price remains \(\le1/2\) since \(w_p\le D(m)/2<d/2\). Any positive lower bound \(\beta\) persists, and the normalized heavy prices are at least their original values. The normalized weighted mass is bounded for each fixed \(J\) since \(d>0\) on the grid, so \(\sum u_p/p\le Jm\). Apply the filtered version of the main mixed comparison to \(Z\) and transfer the linear term \(R\). Sum over cells and then take \(J\to\infty\). This gives (1).

Lean checks the three vertices in (2), both scalar coefficient bounds and the upper mass bound for heavy prices close to one. The written argument uses the small-profile law and the filtered comparison for light prices.
