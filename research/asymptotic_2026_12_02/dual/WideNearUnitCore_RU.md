# A wider range of heavy prices with an arbitrary small-prime core

**Theorem.** Let \(y=M^{o(1)}\) and \(0\le w_p\le1\) for primes \(p\le M\). Prices on primes \(p\le y\) may be arbitrary. For some \(0<\beta\le 1/2\), assume every positive price on a prime \(p>y\) belongs to
\[
 [\beta,1/2]\ \cup\ [a,1],\qquad
 a=\frac{20(1-\beta)}{20-17\beta}.
 \tag{1}
\]
Put \(X(v)=\sum_{p\le M}w_pv_p(v)\). For any \(t_0\ge0\) and any interval \(I\) of \(M\) consecutive positive integers, uniformly,
\[
 \sum_{v=1}^M(t_0+X(v)-2)_+\le
 \sum_{v\in I}(t_0+X(v)-1)_++o(M).
 \tag{2}
\]
The parameter \(\beta=\beta(M)\) need have no fixed positive lower bound. For \(\beta=1/3\), arbitrary light prices \([1/3,1/2]\) can be combined with arbitrary heavy prices \([40/43,1]\). At \(\beta=0\) use the previously established limiting case with all heavy prices equal to one.

## Removing the core and two mass thresholds

Increase \(y\) to \(\max(y,\log M)\). Replace exterior valuations by the indicators \(Y_p=\mathbf1_{p\mid v}\). This costs at most \(M\sum_{p>y}1/[p(p-1)]=o(M)\) on the source and decreases the target hinge. Denote the exterior load by \(W=\sum_{p>y}w_pY_p\) and its weighted reciprocal mass by \(m=\sum_{p>y}w_p/p\).

If \(m\ge1263/1000\), the [large-mass theorem](MassThreshold_RU.md) gives \(\mathbb E_{[1,M]}\min(W,2)\ge1-o(1)\) already for indicators. Adding the core and \(t_0\) preserves the cap comparison, and counting multiples gives a target linear mean at least as large as the canonical mean. Henceforth assume \(m<1263/1000\).

For the core \(T=t_0+\sum_{p\le y}w_pv_p(v)\) take out the common term \((T-1)_+\). This gives equality for the target hinge and an upper bound for the source hinge. Its target sum dominates its canonical sum up to transfer error since \((T-1)_+=T-\min(T,1)\), the linear sum of \(T\) cannot decrease and the bounded function \(\min(T,1)\) transfers by the small-profile law. The remaining exterior hinges have thresholds \(1+d,d\) with \(d=1-\min(T,1)\). Round \(d\) to a fixed grid \(0,1/J,\ldots,1\) at cost at most \(2M/J\) by the Lipschitz bound. For each grid value \(d\) multiply the exterior hinges by the indicator \(b(v)\) of the corresponding small-profile cell and compare. Then send \(J\) to infinity.

Use [transfer of compatible monomials with a small profile](SubpowerCore_RU.md) in the version for bounded *weighted* mass, as in [the mixed-core proof](FullMixedCore_RU.md). Let \(\mu_b\) be the model mean of \(b\) for independent geometric small-prime valuations. Consider bounded-degree polynomials in exterior indicators with moduli \(d_E\le H\). On any interval of length \(H\ge M^\eta\), multiplying by \(b\) gives mean equal to \(\mu_b\) times the reciprocal mean with error \(o(1)\), provided each coefficient is bounded by a constant times the product of the label weights and the total weighted mass is bounded. For monomials \(d_E\le H^{1-\theta}\) this is the profile law on the quotient interval. The remaining moduli have total weighted reciprocal moment \(O(\theta)+o(1)\) by applying Mertens to the largest-prime band. Dividing by exterior factors preserves the small-prime profile.

For \(d=0\) linear transfer suffices. For \(d>0\) set \(u_p=\min(w_p/d,1)\), \(Z=\sum u_pY_p\) and \(R=\sum(w_p-d)_+Y_p\). By \(W=dZ+R\) and \(R>0\Rightarrow Z\ge1\),
\[
 (W-d)_+=R+d(Z-1)_+,\qquad
 (W-1-d)_+\le R+d(Z-1-1/d)_+ .
 \tag{3}
\]
If \(d\le1/2\), the threshold is \(1+1/d\ge3\) and the two-spare-prime comparison with maximum normalized price one suffices. The filter \(b\) is preserved throughout that argument. Where necessary use an auxiliary cutoff \(M^{1/j}\), transfer bounded enlarged-core functions on long intervals, and observe that in each class of rough composites the smooth part determines the profile. The weighted linear term transfers by compatible monomials. See the full mixed-core proof for the construction.

Henceforth assume \(1/2<d\le1\). It suffices to consider
\[
 m<d+d^2/2,\qquad
 \sum_{p>y}u_p/p<3-\sqrt3<U:=317/250.
 \tag{4}
\]
Indeed the first excluded range uses the [cap at threshold \(1+d\)](MixedCoreCap_RU.md) with the filter \(b\). For the second, use (3) and the canonical estimate \(\min(Z,2)\) from two moments after independent thinning with lowered prices of total mass \(3-\sqrt3\). Monomial transfer preserves it with multiplier \(\mu_b\). The normalized weights have bounded weighted mass \(\le m/d\).

## One heavy label and two pair polynomials

Order the light labels first and then the heavy ones in increasing order of their primes. The filtered two-spare-prime argument covers the light prefix at raw prices at most \(1/2\) with thresholds \(d,1+d\). For a heavy label \(q\) of raw price \(w\) added to the preceding load \(V\) the individual increments are
\[
 \Delta_I=\min(w,(V+w-d)_+),\qquad
 \Delta_J=\min(w,(V+w-1-d)_+).
\]
Subtract the common term \((w-d)_+\), transferred on single-prime multiples with the filter, and divide by \(\min(w,d)=d u_q\). The canonical increment is at most \(\min(1,(V-1)_+/d)\). On the target the normalized increment equals \((\min(V/d,1)-(1-u_q))_+/u_q\). Both scalar bounds are checked in Lean.

Write \(L'\) for the total normalized price of the light labels present, and \(P_{LL},P_{HL},P_{HH}\) for the respective polynomials on pairs of two light, one light and one heavy, or two heavy labels, using normalized weights. Pointwise,
\[
 \frac{(\Delta_J-(w-d)_+)_+}{d u_q}
 \le P_{HH}+P_{HL}+\alpha_S P_{LL},
 \qquad \alpha_S=2d/3.
 \tag{5}
\]
With no heavy predecessor this follows from \((V-1)_+\le(2/3)\sum_{i<j}w_iw_jY_iY_j\) for raw light prices. To see the latter inequality, independently round each price to \(0\) and \(1/2\), leaving \(6(k-2)_+\le k(k-1)\) to check. With three or more heavy predecessors their normalized prices are at least \(a_0=20/23\) and \(P_{HH}\ge3a_0^2>1\).

With two heavy source predecessors of normalized prices \(u,v\), the case \(u=v=1\) is covered by their pair. If one price normalizes to one, then \((w_1+w_2-1)/d\le\min(u,v)=uv\). If both are below one, then \((w_1+w_2-1)/d\le u+v-1\le uv\). On adding \(L'\) use \((u+v)L'\ge L'\) to obtain (5). For one heavy predecessor of normalized price \(u=1\) compare the source with \(L'=P_{HL}\). If \(u<1\), we have \((u+L'-1/d)_+\le uL'\) up to \(L'\le1\). Otherwise the excess over \(uL'\) is at most \((1-u)(L'-1)\), which is covered by
\[
 (1-u)(L'-1)\le\frac{d(L')^2-L'/2}{3}
 \le\frac{2d}{3}P_{LL}.
]
The first inequality follows after substituting \(L'=1+x\) from nonnegativity of the three coefficients, using \(d\ge1/2\) and \(u\ge5/6\). The second uses \(\sum u_i^2\le L'/(2d)\) on the light labels. This proves (5).

On the target keep only cheap predecessors \(p\le\sqrt H\), \(H=M/q\) with normalized prices. Let \(H_C,L_C\) denote their heavy and light weights. By independent mean-preserving rounding of heavy prices to \(0,1\) and light prices to \(0,1/(2d)\), we obtain
\[
 \min(H_C+L_C,1)\ge H_C+L_C-P_{HH}-P_{HL}-\alpha_TP_{LL},
 \tag{6}
\]
where the polynomials now run over cheap labels and
\[
 \alpha_T=\begin{cases}4d(1-d),&d\le3/4,\\
                 (2d/3)(3-2d),&d\ge3/4.
                \end{cases}
\]
It suffices to upper-bound the threshold-one hinge after rounding. If the number of retained heavy labels is \(k\ge1\), then \(k+L_C-1\le\binom k2+kL_C\). With no heavy labels and \(n\) retained light labels we require \((n/(2d)-1)_+\le\alpha_T\binom n2/(4d^2)\). After multiplication the difference in the lower range \(d\) equals \((n-2)((1-d)n-d)\), and in the upper range it equals \((n-3)((3-2d)n-4d)\). The endpoint cases \(n=0,1,2,3\) are checked separately. By convexity of the hinge and independence of rounding we obtain (6).

Passing from (6) to the normalized increment costs at most \(\kappa_H H_C+\kappa_L L_C\). For \(d\le a\) every heavy price normalizes to one and both constants vanish. For \(d>a\) we may take
\[
 \kappa_H=((d-a)/a)^2,\qquad
 \kappa_L=((d-a)/a)(d-\beta)/\beta .
 \tag{7}
\]
Indeed, for \(x=\min(H_C+L_C,1)\) the loss relative to \(x\) is at most \((1/u_q-1)(1-x)\), and vanishes if no predecessors occur. With a cheap heavy label, \(H_C,x\ge a/d\), so \(1-x\le(d/a-1) H_C\). With a light label but no heavy one, \(L_C\ge\beta/d\) and \(1-x\le(d/\beta-1)L_C\). In both cases \(1/u_q-1\le d/a-1\). By (1), \(\kappa_L\le3/20\) and \(\kappa_H\le9/400\).

## Summation and the scalar budget

Let \(\lambda,h\) be the total normalized reciprocal masses of the light and heavy labels. Late heavy anchors \(q>M^{1-\eta}\) may be discarded on the source with error \(O(\eta)+o(1)\). Below \(h\) counts only the retained anchors. Put \(z=\sum_{p<q,\,\mathrm{heavy}}u_p/p\) and let \(b_H\) be the mass of cheap heavy predecessors, \(c\) the mass of cheap light labels and \(l\) the mass of compatible light labels \(p\le H\). By Mertens' estimate,
\[
 l\le\ell(c)+o(1),\qquad
 \ell(c)=\min(\lambda,c+e),\qquad e=B/d,quad B=347/1000.
\]
For the three canonical pair polynomials in (5), omit pairs of noncheap labels, as these cannot coexist. The reciprocal upper bounds are \(b_H(z-b_H/2)\), \(b_H l+c(z-b_H)\) and \(\alpha_S c(l-c/2)\) respectively. In (6) all pairs are compatible. Subtract its lower bound to bound the normalized increment difference by
\[
 b_H(z+\ell(c)-1+\kappa_H)+c z+
 c[\alpha_S\ell(c)+(\alpha_T-\alpha_S)c/2-1+\kappa_L].
 \tag{8}
\]
All monomials transfer with the common multiplier \(\mu_b\) on the intervals \(H\ge M^\eta\), and the errors are summable with weights \(d u_q/q\) of bounded reciprocal mass. Diagonals contribute \(o(1)\) since \(p>y\to\infty\).

We have \(\alpha_T\ge\alpha_S\) and \(c\le\ell(c)\). Completing the square gives \((\alpha_T+\alpha_S)/2\le A\), where \(A=2/3\) for \(d\ge3/4\) and \(A=49/72\) otherwise. In (8) replace the last term by \(K(c)=c[A\ell(c)-1+\kappa_L]\). The [layer-cake reduction](UnitMixedBudget_RU.md) now simplifies. Both \(c\) and the ratio \(b_H/z\) are nonincreasing in the heavy primes \(q\) in numerical order. The former follows from the threshold \(\sqrt{M/q}\). The latter equals one up to \(q\le M^{1/3}\), after which the numerator is nonincreasing and the denominator increases. The cumulative coordinate \(z\) has increment \(u_q/q=o(1)\). Integrating the layers of the ratio thus reduces the problem to replacing \(b_H\) by \(z\mathbf1_{z<s}\) with a single \(s\in[0,h]\).

For \(c\) majorize the piecewise convex integrand by linear interpolation between the knots \(0,(\lambda-e)_+,\lambda\). The interpolation coefficients are nested layers decreasing in \(z\). On replacing each layer by a prefix \([0,t_i)\), its contribution integrates up to \(t_i\) the difference between the integrand values at adjacent knots. This difference is nondecreasing in \(z\) on either side of \(s\), since both knot differences and \(\ell\) are nonnegative. The contribution is convex in \(t_i\) on each of these intervals. On each simplex of ordered \(t_i\) with fixed positions relative to \(s\), the maximum occurs at a vertex. Thus \(t_i\in\{0,s,h\}\) suffices: take \(c=x\) before \(s\) and \(c=v\) after \(s\), with knots \(x\ge v\). The resulting integral bound applies for either sign of the integrand.

The integral equals
\[
 vh^2/2+K(v)h+(K(x)-K(v))s+
                (\ell(x)-1+\kappa_H+x-v)s^2/2+s^3/3.
 \tag{9}
\]
If \(h=0\) it is zero. Otherwise, in the coordinate \(s/h\), the cubic Bernstein coefficients of (9) divided by \(h\) are
\[
 C,\quad C+E/3,\quad C+2E/3+D/6,\quad C+E+D/2+h^2/3,
\]
where \(C=K(v)+vh/2\), \(E=K(x)-K(v)\), \(D=(\ell(x)-1+\kappa_H+x-v)h\). At nonzero knots \(\ell=\lambda\), and at every knot \(K(c)=c k\), \(k=A\lambda-1+\kappa_L\). From \(\lambda+h\le U\), \(A\ge1/2\) and \(AU-1+\kappa_L\le0\) we have \(k+h/2\le0\), so \(C,E\le0\). The third coefficient is one third of the fourth plus \(2C/3+E/3-h^2/9\). Thus the fourth suffices, and simplifies to
\[
 Q=x(k+h/2)+h[(\ell(x)-1+\kappa_H)/2+h/3].
 \tag{10}
\]

### Threshold \(d\ge3/4\)

Here \(A=2/3\). Convexity of (10) in \(h\) reduces the sign to \(h=0\) and \(h=U-\lambda\). The first endpoint is immediate. At the second, when \(x=0\) the bracket in (10) is maximized at \(\lambda=e\). A sufficient condition is \(2U/3+e/3+\kappa_H\le1\). It holds on the three ranges \([3/4,4/5]\), \([4/5,9/10]\) and \([9/10,1]\). The respective upper bounds for \(e\) are \(B/(3/4)\), \(B/(4/5)\) and \(B/(9/10)\), and those for \(\kappa_H\) are \(0\), \(49/40000\) and \(9/400\), by (7) and \(a\ge20/23\).

If \(x>0\) and \(\lambda\le e\) the same bracket is nonpositive. If \(\lambda\ge e\), then \(x\ge\lambda-e\) and by \(k+h/2\le0\) it suffices to substitute \(x=\lambda-e\), giving
\[
 (\lambda-e)(\lambda/6+U/2-1+\kappa_L)
 +(U-\lambda)(\lambda/6+U/3-1/2+\kappa_H/2).
]
The quadratic terms cancel. At \(\lambda=e\) the sign follows from the previous condition, and at \(\lambda=U\) from \(2U/3-1+\kappa_L\le0\), so the sign holds throughout.

### Threshold \(1/2<d<3/4\)

Here \(\kappa_H=\kappa_L=0\), \(A=49/72\) and all heavy prices normalize to one. By (4) and the raw heavy prices \(\ge a_0\),
\[
 h\le r(D_0-\lambda),\qquad r=d/a_0,\qquad D_0=1+d/2.
 \tag{11}
\]
At \(x=0\) the bracket in (10) is nonpositive since \(r(D_0-\lambda)\le \frac32(1-\min(\lambda,e))\). It suffices to check \(\lambda=e\). Before this point the left-hand side decreases more slowly than the right-hand side. Afterwards the right-hand side is constant and the left-hand side decreases. Multiplying the check by \(a_0 d\), it suffices to show
\[
 d^2+d^3/2-Bd-3a_0(d-B)/2\le0.
\]
This cubic is convex on \([1/2,3/4]\) and negative at both endpoints. At \(x>0,\lambda\le e\) the same bracket covers (10). The remaining case is \(\lambda\ge e,x\ge\lambda-e\). Substitute \(x=\lambda-e\) in the upper bound to obtain
\[
 (\lambda-e)(A\lambda-1)+(\lambda-(e+1)/2)h+h^2/3.
 \tag{12}
\]
For fixed \(\lambda\) this is convex in \(h\), so it suffices to check \(h=0\) and the endpoint from (11). At the first endpoint (12) is nonpositive. At the second the coefficient of \(\lambda^2\) is \(A-r+r^2/3\ge A-69/80+(69/80)^2/3>0\), reducing the check to the endpoints of \([e,\min(U,D_0)]\). At \(\lambda=e\) the sign was proved above. If \(D_0\le U\), then at \(\lambda=D_0\) we have \(h=0\). Otherwise \(\lambda=U\) gives \(h\le h_0=93/1000\) in (11), and (12) is at most the negative rational constant
\[
 (U-2B)(AU-1)+(U-1/2)h_0+h_0^2/3<0.
\]
This establishes the sign of (10).

All Bernstein coefficients are nonpositive, so (9) and the summed budget are nonpositive. Taking \(\eta\to0\), summing the finite core grid and then taking \(J\to\infty\) proves (2).

WideNearUnitCore.lean checks the scalar increments, pair bounds, algebra in the two ranges of \(d\), cancellation of the higher-degree terms, the bounds on the cubic and the exact rational constants. The arithmetic part uses the existing profile transfer, two-spare-prime argument and Mertens estimates. The case of unrestricted mixed prices remains open.

## Coupled rounding for smaller heavy prices

Suppose \(w_p=0\) for \(p\le y\), \(y\to\infty\) and \(t_0=0\). Assume the largest heavy price is \(b>1/2\), and put \(\theta=2b-1\). Then (2) holds on the two bands
\[
 \left[\frac12-\frac{\theta}{6},\frac12\right]
 \quad\cup\quad
 \left[\frac12+\frac{37}{86}\theta,b\right]
 \tag{13}
\]
with arbitrary support. For example, when \(b=17/20\) the light prices may start at \(23/60\) and the heavy prices at \(689/860\). If all heavy prices equal a common \(b\in(1/2,1]\), it suffices that the light prices lie between \((2-b)/3\) and \(1/2\).

Again start by replacing exterior valuations with first occurrences. For each active label write
\[
 w_p=(1-\theta)/2+\theta u_p.
\]
From (13) we obtain \(u_p\in[1/3,1/2]\) for light labels and \(u_p\in[40/43,1]\) for heavy labels. The first branch assigns every active label price \(1/2\), so the two-spare-prime argument applies. The theorem above with \(\beta=1/3\) covers the second branch.

On each target row the threshold-one positive part is affine along the segment joining the two branches. With zero or one label both loads are at most one. With two labels the first branch has load exactly one. In the second branch the load is at most one for two light labels and at least one when a heavy label occurs, since \(40/43+1/3>1\). With three or more labels both loads are at least one. Hence the target hinge equals the weighted mean of the two branch hinges. For the source hinge apply convexity. Add the two comparisons and restore valuations to complete the proof for (13). Lean checks the price decomposition and the pair bound.
