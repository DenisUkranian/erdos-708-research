# Erdős–Surányi problem 708. Mixed exterior prices and compatible triples

Let \(a=121/200\), \(y\to\infty\), \(y=M^{o(1)}\), \(0\le t_0\le1\), \(0\le w_p\le1\) and \(X(n)=\sum_{p\le M}w_p v_p(n)\). For \(p>y\) split the positive prices into light prices \(0<w_\ell\le1/2\) and heavy prices \(a\le w_h\le1\) with respective supports \(L,H\). Put
\[
\eta=\min\left(1,\sum_{\substack{h\in H\\h\le M^{1/3}}}\frac{w_h}{h}\right),\qquad
P=\sum_{\substack{h\in H,\ \ell\in L\\h\ell\le M}}\frac{w_hw_\ell}{h\ell}.
\]
Let \(T_{i,j}\) be the sum of \(\prod_{p\in E}(w_p/p)\) over all sets \(E\) of \(i\) distinct heavy primes and \(j\) distinct light primes with \(\prod_{p\in E}p\le M\). Put
\[
T=T_{2,1}+\min(T_{1,2},4T_{1,3}).
\]

**Theorem.** With arbitrary prices at primes up to \(y\), the following condition suffices:
\[
T+(1-a\eta/2)P\le a\eta^3/4000+o(1).
\]
Then for each interval \(I\) of \(M\) consecutive positive integers, uniformly in the prices and the shift,
\[
\sum_{n=1}^M(t_0+X(n)-2)_+
\le
\sum_{n\in I}(t_0+X(n)-1)_++o(M).
\]
If \(t_0=0\) and prices up to \(y\) vanish, the weaker condition \(T\le\eta^2/2000+o(1)\) suffices. It counts compatible triples. The contribution of triples with two light primes may instead be bounded using compatible quadruples. At fixed \(t_0\) and zero prices up to \(y\), an intermediate sufficient condition is \(T+t_0P\le(1-t_0)\eta^2/2000+o(1)\).

## Pointwise interaction cost

For nonnegative loads \(h,\ell\), put
\[
D_c(h,\ell)=(h+\ell-c)_+-(h-c)_+-(\ell-c)_+.
\]
For \(0\le d\le1\) we have
\[
D_{1+d}(h,\ell)\le
(1-d)h\ell+\ell(h-1)_++h(\ell-1)_+.
\tag{1}
\]
The right-hand side is nonnegative. If \(h,\ell\le1\), its difference from \(h+\ell-1-d\) is
\((1-h)(1-\ell)+d(1-h\ell)\ge0\). If \(h,\ell\ge1\), the same difference is \((1-d)(h+\ell-2)+(3-d)(h-1)(\ell-1)\ge0\). Suppose \(h\ge1\), \(0\le\ell\le1\). When \(h\ge1+d\) we have \(D_{1+d}\le\ell\), and the right-hand side is at least \(\ell\) by \((2-d)h\ge(2-d)(1+d)\ge2\). When \(h\le1+d\) the difference from \(h+\ell-1-d\) is affine in \(\ell\), with nonnegative endpoint values \(1+d-h\) and \((1-d)(h-1)\). The case \(\ell\ge1\), \(h\le1\) follows by symmetry.

For loads \(h,\ell\) obtained by summing the prices of present labels, the two-term Bonferroni bound gives \((h-1)_+\le\sum_{i<j\text{ heavy}}w_iw_j\) and the corresponding bound for \(\ell\). Indeed, select the present labels independently with probabilities equal to their prices. The sum of the probabilities minus their pairwise products is at most the union probability, which is at most one. Thus (1) gives the following canonical majorant:
\[
 D_{1+d}(h,\ell)
 \le (1-d)\sum_{\substack{i\in H,\ j\in L\\ij\le M}} w_iw_j y_{ij}
    +\sum_{\substack{|E|=3,\ E\cap H\ne\varnothing,\ E\cap L\ne\varnothing\\\prod E\le M}}
           \left(\prod_{p\in E} w_p\right)y_E.
\tag{2}
\]
Here \(y_E\) indicates divisibility by the product \(E\). Another majorant results from independently retaining each present light label with probability \(2w_p\). The number \(K\) retained has mean \(2\ell\). Convexity and \((K-2)_+\le\binom K3\) for integers \(K\) give
\[
(\ell-1)_+\le \tfrac12\mathbb E(K-2)_+
\le 4\!\sum_{i<j<k\text{ light}} w_iw_jw_k y_{ijk}.
\]
Thus in (2) one may replace triples with one heavy and two light labels by quadruples with one heavy and three light labels, with coefficient \(4\). Use whichever majorant has the smaller reciprocal moment. At \(d=1\), this replacement reflects the fact that one heavy and two light labels together have price at most \(2\). Omitted sets cannot occur on a canonical row. On the target we always have \(D_d(h,\ell)\ge0\).

## Margin from the heavy prices

Put \(u=3-\sqrt3\). If total weighted exterior mass is at least \(u\), a quadratic majorant for the canonical hinge already proves the result, as in the [proof for exterior prices from 121/200](SplitTriangle_RU.md). Henceforth the mass is below \(u\), so the unweighted reciprocal mass of the heavy support is at most \(u/a\).

Temporarily replace exterior valuations by first-occurrence indicators and truncate small-prime valuations. If \(y\to\infty\), the canonical exterior loss is \(o(M)\). Denote the truncated small-profile load, including \(t_0\), by \(S\) and put \(d=1-\min(S,1)\). The term \((S-1)_+\) transfers separately by the [transfer lemma](ReciprocalMass.md). On the remaining profile the thresholds are \(1+d\) and \(d\). Below, \(s\) denotes the normalized early heavy mass, the reciprocal mass of prices \(\min(w_h/d,1)\) up to \(M^{1/3}\) when \(d>0\).

If \(d\le a\eta/2\), use the full load linearly and pay for the target cap \(d\) by the presence of an early heavy label. Choose an early subset of unweighted reciprocal mass \(\eta+o(1)\). It exists since the full unweighted mass is at least \(\eta\) and the largest step is \(1/h=o(1)\). By Bonferroni, \(\mathcal R\) of the polynomial lower bound for the presence of a label (singletons minus pairs) is at least \(\eta-\eta^2/2-o(1)\ge\eta/2-o(1)\). In the presence of such a label the canonical cap of the full load is at least \(a\). Multiplication by \(a\) covers \(d\) in reciprocal mean. The target cap is always at most \(d\).

Likewise, if \(d>0\) and the total reciprocal mass of the normalized heavy prices is at least \(u\), the canonical cap of the full load is at least \(d\) times the cap of the normalized heavy load at threshold \(2\). Indeed, the original heavy prices are at least \(d\min(w_h/d,1)\) and \(1+d\ge2d\). The quadratic estimate for the normalized cap gives reciprocal mean \(\ge d-o(1)\). In both cases the remaining prices enter only the linear term.

On other profiles apply the [normalized heavy-price certificate](SplitTriangle_RU.md). Its margin is at least \(\min(s,1)^2/2000-o(1)\). For \(s\ge31/100\), all grid comparisons in the proof give margin \(1/2000-o(1)\). For \(s\le31/100\) the late contributions are nonpositive, and the early reserve satisfies
\[
g(s^2/2-C_0s^3/3)\ge s^2/2000
\]
by exact coefficient comparison. Since \(s\) is at least the original early heavy mass, rescaling gives margin \(d\eta^2/2000-o(1)\). The rescaling adds the same linear polynomial to both hinges and increases the relative source threshold, as in the same proof. For positive \(d\) on the remaining profiles, \(d>a\eta/2\), hence the margin is \(\ge a\eta^3/4000-o(1)\).

The earlier certificate permits the exterior cutoff \(\max(y,\log M)\) so that the largest increment of reciprocal mass tends to zero. For the heavy-price certificate any exterior cutoff \(y\to\infty\) suffices, giving uniform Riemann sums and negligible contributions from squares. Thus the original cutoff \(y\) can be kept when \(y\to\infty\).

## Combining the comparisons on each profile and restoring valuations

Consider \(y\to\infty\). On the first two types of profile the cap of the full load is already covered. On the other profiles use the light comparison with an arbitrary small-profile filter from the [two-spare-prime argument](MixedPairCredit_RU.md). Its prices are at most \(1/2\) because normalization was confined to the proof of the heavy margin. Add the light and heavy hinges on the target and add (2) on the source.

The conditional reciprocal moments of the two terms in (2) without the factor \(1-d\) are \(P,T\). Their transfer with a bounded small-profile multiplier follows from the weighted [polynomial transfer lemma](ReciprocalMass.md). The sum of absolute reciprocal coefficients is bounded by the corresponding power of the total weighted mass, of degree two to four. For products \((M^{1-\delta},M]\) in the boundary band, fix all primes except the largest. The largest logarithmic exponent is in a band of width \(\delta\) and is at least \((1-\delta)/4\). Mertens' estimate bounds its reciprocal mass by \(O(\delta)+o_\delta(1)\), and the other primes have bounded total weighted mass. Off the boundary band, apply the small-profile law on the long quotient interval. Summation with the filter for the remaining profiles preserves both their margin and their cost.

Thus on the remaining profiles the total cost is at most \(T+(1-a\eta/2)P+o(1)\). If the small-prime load vanishes and \(t_0=0\), then \(d=1\) and the cost is \(T+o(1)\). For fixed \(t_0\) with the same zero small-prime load, the cost is \(T+t_0P+o(1)\). In each case the stated margin pays for the interaction. Finally remove the small-valuation truncation and restore the exterior valuations as in the transfer lemma.

## A local obstruction to a fixed-prime comparison

A uniform comparison at a single fixed prime does not follow solely from factorization of the moments of compatible monomials, even when total mass is below \(3-\sqrt3\). Take a finite model with 574 cheap labels of cost \(1/3000\) and 693 expensive labels of cost \(3/4\), each of mass \(r=1/1000\). On both sides the cheap labels are independent of one another and of the expensive labels. On the source the expensive labels are mutually exclusive and each is present with probability \(r\). On the target all expensive labels are present together with probability \(r\). Any set of cheap labels together with at most one expensive label is compatible. Both sides therefore have the required factored moments.

If \(N\) counts the labels present, the local comparison \(\mathbb E_{\mathrm{source}}(N-1)_+\le\Pr_{\mathrm{target}}(N>0)\) would require the two sides' probabilities of \(\Pr(N>0)\) to sum to at least \(1267r\). In fact,
\[
 [1-(1-693r)(1-r)^{574}]+[1-(1-r)^{575}]<1267r<3-\sqrt3.
\]
This example establishes an obstruction within the finite moment model. The arithmetic question remains open. The exact computation, inequality (1), its finite-list forms for triples and quadruples, and the reserve constant are checked in [Lean](TripleInteraction.lean).
