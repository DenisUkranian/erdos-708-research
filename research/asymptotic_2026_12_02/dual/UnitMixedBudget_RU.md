# Erdős 708. Light prices together with unit and near-unit prices

Let \(J=[1,M]\cap\mathbb Z\), let \(I\) be any interval of \(M\) positive integers, let \(y\to\infty\) and put \(X(v)=\sum_{y<p\le M}w_pv_p(v)\). Assume \(0\le w_p\le1\). Call positive prices at most \(1/2\) light and all other positive prices heavy.

**Theorem.** If all heavy prices equal one, then for arbitrary light prices, support and reciprocal mass,
\[
 \sum_{v\in J}(X(v)-2)_+\le\sum_{v\in I}(X(v)-1)_++o(M).
 \tag{1}
\]
The same conclusion holds uniformly for every \(0<\beta\le1/2\) and prices in
\[
 \{0\}\cup[\beta,1/2]\cup[1-\beta/100,1].
 \tag{2}
\]
Here \(\beta\) may depend on \(M\). At \(n/M\ge c_0>0\) these vectors cannot violate the bound \(2n+o(n)\).

## 1. Hinge increments

On the source, replacing exterior valuations by indicators of distinct divisors costs \(o(M)\) since \(\sum_{p>y}1/[p(p-1)]=o(1)\). On the target this replacement only decreases the hinge. In what follows count distinct divisors. For \(m=\sum_p w_p/p\ge1.263\) apply the [large-mass bound](MassThreshold_RU.md), whose proof uses only first occurrences. Suppose \(m<1.263\). Set
\[
 \lambda=\sum_{p\ \mathrm{light}}w_p/p,\qquad h=\sum_{q\ \mathrm{heavy}}1/q,\qquad
 U=1.27,\quad e=0.35,\quad d=0.8,\quad \kappa=0.01.
\]
Then \(\lambda+h\le m/(1-1/200)<U\). In the unit-price case \(\lambda+h=m\).

Add all light labels first. Their contribution is covered by the [two-spare-prime theorem](https://github.com/DenisUkranian/erdos-708-research/blob/main/research/uniform_three_2026_11_26/TWO_SPARES.md) at maximum price \(1/2\). For indicators the passage from caps to hinges uses the difference of the linear means, \(O(\pi(M)/M)\). Then add heavy labels in increasing order. The estimates below concern successive increments of the same hinge.

For heavy \(q\) set \(H=M/q\), \(z=\sum_{r<q,\,r\text{ heavy}}1/r\). On the conditional interval of multiples of \(q\) call predecessors \(p\le\sqrt H\) cheap and all \(p\le H\) compatible. No canonical row can contain two labels \(p>\sqrt H\). Let \(c\) and \(l\) denote the reciprocal masses of cheap and all compatible light predecessors respectively, with weights \(w_p\). Let \(b_H\) be the unweighted reciprocal mass of cheap heavy predecessors. Mertens gives \(l\le\min(\lambda,c+e)\) since the mass of light primes in \((\sqrt H,H]\) is at most \((\log2)/2+o(1)<e\). For uniformity temporarily discard \(q>M^{1-\eta}\) with \(\eta>0\) fixed. Their total source contribution is \(O(\eta M)+o(M)\) and their target increments are nonnegative. Earlier increments remain unchanged. Below, $h$ denotes the reciprocal mass of the retained heavy primes, so $\lambda+h\le U$ still holds. Finally send \(\eta\) to zero.

On a canonical row, increasing all heavy prices to one gives an upper bound for the increment because \(\min(w,(L+w-2)_+)\) is nondecreasing in \(L,w\). If there are \(K\) heavy predecessors and light load \(V\), then
\[
 \Delta_J\le \binom K2+KV+\frac23\sum_{p<r\ {\rm present\ light}}w_pw_r.
 \tag{3}
\]
At \(K\ge2\) the first term suffices, and at \(K=1\) the term \(V\) suffices. At \(K=0\) compare \((V-1)_+\) with the pair term. Independently round each light price to \(1/2\) with probability \(2w_p\) and otherwise to zero. Use convexity on the left and preservation of the pair expectation on the right. With \(k\) retained labels this reduces to \(6(k-2)_+\le k(k-1)\), verified in Lean.

## 2. Target reserve

On the target use only the cheap predecessors \(C\). Let \(V_C\) be their load with heavy prices temporarily increased to one. The threshold-one increment when adding heavy price \(w\) to old load \(V\ge0\) equals \((\min(V,1)-(1-w))_+\). If there is a cheap heavy label, the true increment is at least \(1-2\varepsilon\), where \(\varepsilon=\beta/100\) in (2) and \(\varepsilon=0\) for unit prices. If there is none, the loss relative to \(\min(V_C,1)\) is at most \(\varepsilon\) and it vanishes when no cheap light label is present. Thus to pass to \(\min(V_C,1)\) it suffices to charge \(2\varepsilon\) per cheap heavy and \(\varepsilon\) per cheap light label. In reciprocal mean the cost is at most \(\kappa(b_H+c)\) since \(2\varepsilon\le\kappa\) and \(\varepsilon\le\kappa w_p\) on the light labels.

Independently retain each present cheap predecessor with probability equal to its temporary weight. Let \(N\) be the number retained, and \(N_E\) the number of retained light predecessors with \(p\le H^{1/4}\). Concavity gives \(\min(V_C,1)\ge\Pr(N>0)\). Pointwise,
\[
 \mathbf1_{N>0}\ge N-\binom N2+\binom{N_E}3-\binom{N_E}4.
 \tag{4}
\]
Indeed, \(\mathbf1_{n>0}-n+\binom n2\) is nondecreasing in integral \(n\ge0\). At \(n=N_E\) apply the four-term Bonferroni inequality. All monomials in (4) are compatible with \(q\) since cheap pairs and quadruples from \(E\) have product at most \(H\).

Let \(s_0\) be the weighted mass of \(E\). By Mertens \(s_0\ge(c-e)_+\). The two extra moments in (4) give \(s_0^3/6-s_0^4/24-o(1)\) in reciprocal mean, with diagonal error \(o(1)\). This polynomial is nondecreasing on \([0,U]\), giving reserve at least
\[
 R(c)=\alpha(c-d)_+,\qquad
 \alpha=(7/10)^2/2-(7/10)^3/6.
\]
For \(c>d\) use the tangent to \(x^3/6-x^4/24\) at \(7/10\) for \(x=c-e\). The tangent lies below the function on \([0,U-e]\) and is positive at \(x=d-e\), as verified in Lean.

Sum (3) over compatible pairs of predecessors, omitting pairs of two noncheap predecessors. Heavy pairs contribute at most \(b_H(z-b_H/2)\), mixed pairs \(b_Hl+c(z-b_H)\) and light pairs \(2c(l-c/2)/3\). The target linear and pair terms contribute at least \(b_H+c-(b_H+c)^2/2\). Therefore in reciprocal mean the source increment minus the target increment, divided by \(1/q\), is at most
\[
 b_H(z+l-1+\kappa)+c(z+2l/3+c/6-1+\kappa)-R(c).
 \tag{5}
\]

On the actual intervals the total error in (3)–(4) after summing over \(q\) is \(o(M)\). After multiplication by the indicator of \(q\mid v\), a monomial involves at most five labels, has modulus \(f\le M\), and has coefficient bounded by a constant times the product of temporary prices. The largest heavy label in the monomial uniquely recovers \(q\). For \(f\le\sqrt M\) the error is \(O(\sqrt M)\). For \(\sqrt M<f\le M\) single out the largest prime \(p\ge M^{1/10}\). For a fixed product \(f'\) of the others, Chebyshev's bound gives \(O(M/(f'\log M))\) candidates for \(p\). The remaining weighted reciprocal moment is bounded in total because \(\lambda+h\le U\). This gives \(o(M)\). The same count applies to the linear charge whose moduli are \(qp\le M\) and whose coefficients are bounded by \(\kappa\) on heavy labels or by \(\kappa w_p\) on light labels. The uniform diagonal errors of the reserve are summed with weights \(1/q\).

## 3. Budget over all heavy labels

Replace \(l\) by \(l(c)=\min(\lambda,c+e)\) in (5) since their coefficients are nonnegative. Use the cumulative heavy reciprocal mass \(z\in[0,h]\) as coordinate, with increments \(1/q\le1/y=o(1)\). Treat \(c\) and \(r=b_H/z\) as step functions and replace the right-hand sides by integrals with error \(o(1)\). At zero set \(r=1\) since \(b_H=0\). Both functions are nonincreasing. For \(c\) this follows from the decreasing threshold \(\sqrt{M/q}\). For \(r\), up to \(q\le M^{1/3}\) all heavy predecessors are cheap, so \(r=1\). Subsequently \(\sqrt{M/q}<q\) decreases, so \(b_H\) is nonincreasing while \(z\) is increasing.

By the layer-cake representation \(r\) is a mixture of prefix indicators \(\mathbf1_{z<s}\). It suffices to prove, for each \(0\le s\le h\),
\[
 \int_0^h \{\mathbf1_{z<s}z(z+l(c)-1+\kappa)+cz+K(c)\}\,dz\le0,
 \quad K(c)=c(2l(c)/3+c/6-1+\kappa)-R(c).
 \tag{6}
\]
The integrand is convex in \(c\) between successive sorted knots \(0,(\lambda-e)_+,\min(d,\lambda),\lambda\), where \(l,R\) are affine, \(l\) is nondecreasing and the coefficient \(c^2\) is nonnegative. Bound the function of \(c\) by its linear interpolation between knots. For consecutive distinct knots \(c_{i-1},c_i\), the coefficient of the difference in their values equals \((c(z)-c_{i-1})/(c_i-c_{i-1})\) clipped to \([0,1]\). The coefficients are nonincreasing in \(z\) and \(i\). A second layer-cake representation with a shared parameter replaces them by indicators of nested prefixes \([0,t_i)\).

The contribution of each \(t_i\) integrates up to \(t_i\) the difference between integrand values at knots \(c_i,c_{i-1}\). On \([0,s]\) and \([s,h]\) this difference is affine and nondecreasing in \(z\) because \(c_i\ge c_{i-1}\) and \(l(c_i)\ge l(c_{i-1})\). Hence the contribution is convex in \(t_i\) on each interval. Fix the side of \(s\) containing each ordered \(t_i\) and maximize the convex sum over a product of ordered simplices. At their vertices every \(t_i\in\{0,s,h\}\), by decomposing the ordered vector using adjacent differences and its endpoints. Thus it suffices to take \(c=a\) on \([0,s]\) and \(c=b\) on \((s,h]\) with knots \(a\ge b\). Then the left-hand side of (6) is
\[
 F=bh^2/2+K(b)h+(K(a)-K(b))s
      +(l(a)-1+\kappa+a-b)s^2/2+s^3/3.
 \tag{7}
\]
For fixed \(s\) this is convex in \(h\in[s,U-\lambda]\). At the left endpoint \(h=s\) the value is independent of \(b\) and agrees with that at \(h=U-\lambda,b=0\). Thus it suffices to consider \(h=U-\lambda\).

## 4. Exact verification and conclusion

If \(h>0\), in the coordinate \(t=s/h\) the cubic Bernstein coefficients of \(F/h\) are
\[
 C,\quad C+E/3,\quad C+2E/3+D/6,\quad C+E+D/2+h^2/3,
\]
where \(C=K(b)+bh/2\), \(E=K(a)-K(b)\), \(D=(l(a)-1+\kappa+a-b)h\). For \(h=0\) we have \(F=0\). Split the range \(\lambda\) at \(0,e,d,d+e,U\). The knot order is fixed on each interval and the four expressions above are quadratic polynomials in \(\lambda\) for each pair of knots \(a,b\). The quadratic Bernstein coefficients of \(Q\) on \([L,V]\) are \(Q(L),\,2Q((L+V)/2)-(Q(L)+Q(V))/2,\,Q(V)\). Lean checks that every rational coefficient is nonpositive. The Bernstein basis is nonnegative on \([0,1]\), so (7) is nonpositive for every admissible parameter.

The total residual after summing the heavy increments is therefore at most \(O(\eta M)+o(M)\). The light prefix was covered above. Sending \(\eta\to0\) gives (1).

Lean 4.30 checks 480 rational signs, the light-pair inequality, the lower tangent bound and the constants. Python gives an independent exact recomputation. The arithmetic reduction, comparison of the light prefix and limit arguments are proved above.
