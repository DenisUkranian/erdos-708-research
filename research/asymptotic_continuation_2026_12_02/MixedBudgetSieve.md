# A polynomial certificate for mixed prices with few light labels at the budget boundary

Let \(P\) be a finite label set with costs \(0<x_i\le1\), prices \(0\le w_i\le1\), and \(0<d\le1\). Write \(x(S)=\sum_{i\in S}x_i\), \(Y(S)=\sum_{i\in S}w_i\). Omit zero-price labels, order the rest by descending cost, and call a nonempty set \(S\) a boundary set if
\[
 x(S)\le1<x(S)+\min_{i\in S}x_i .
\]
Call a positive-price label light if \(w_i<d\). Assume that every boundary set has at most three light labels, and that every boundary set \(S\) with exactly three light labels and no other labels has \(Y(S)\ge2d\). In particular these hypotheses hold if all light labels have cost greater than \(1/3\).

**Theorem.** There is a multilinear polynomial \(Q\) supported on subsets of cost at most one, with coefficients at degree \(j\) bounded in absolute value by \(2^jd\), such that
\[
 Q(B)\le(d-Y(B))_+ \quad\text{for every }B,\qquad
 Q(B)\ge(d+1-Y(B))_+-1 \quad\text{if }x(B)\le1.
\]
Consequently, for any probability law \(\mu\) supported on masks of cost at most one and any probability law \(\nu\) matching all their feasible subset inclusion moments,
\[
 \mathbb E_\mu(Y-d-1)_+\le\mathbb E_\nu(Y-d)_+.
\]
The laws need not factorize.

## The stopping construction

Put \(f(v)=(d-v)_+\), and for a finite \(S\) let \(\Delta_S\) denote the product of differences \(\Delta_{w_i}f(v)=f(v+w_i)-f(v)\). If \(R\) is a set of labels later in the fixed order than the last label of \(S\), telescoping gives
\[
 \Delta_S f(Y(R))=\Delta_S f(0)+
 \sum_{i\in R}\Delta_{S\cup\{i\}}f(Y(R_{>i})).
\]
Here \(R_{>i}\) lists the labels occurring later than \(i\). Apply the identity first at \(S=\varnothing\), \(R=B\). At the first boundary node along each branch, replace its entire value by \(\inf_{v\ge0}\Delta_S f(v)\) and stop. The resulting function \(Q(B)\) is a polynomial in the inclusion indicators: an ordinary node \(S\) contributes \(\Delta_S f(0)\,1_{S\subseteq B}\), and a stopped node contributes \((\inf_{v\ge0}\Delta_S f(v))\,1_{S\subseteq B}\). A set \(S\) belongs to the polynomial precisely when none of its proper initial segments is stopped. The empty node always expands, and every descendant of a nonempty ordinary node is feasible for one further step, because the next cost is at most the last cost. Thus all monomials are feasible. The bound on coefficients follows by expanding the finite difference into its \(2^{|S|}\) terms, each bounded by \(d\) at nonnegative inputs. Every stopped replacement is a lower bound, so \(Q(B)\le f(Y(B))\) for every \(B\).

If \(B\) is feasible and contains a boundary set \(S\), any element of \(B\) earlier than the last element of \(S\) must belong to \(S\): otherwise its cost is at least the last cost, implying \(x(B)\ge x(S)+\min_{i\in S}x_i>1\). Every boundary node that occurs during the evaluation at \(B\) is therefore an initial segment of \(B\), so at most one first boundary node occurs. If it occurs, with \(V=Y(B\setminus S)\), the exact deficit of \(Q\) relative to \(f(Y(B))\) is the single quantity
\[
 E=\Delta_S f(V)-\inf_{v\ge0}\Delta_S f(v).
\]
We check \(E\le \min((Y(B)-d)_+,1)\). This is the difference between \(f(Y(B))\) and \((d+1-Y(B))_+-1\).

## Scalar bounds at the stopped node

A label \(w_i\ge d\) deletes \(f\) upon being added at any nonnegative argument. If the stopped set has \(h\) such labels and light set \(L\), then
\(\Delta_S f(v)=(-1)^h\Delta_L f(v)\).

- If \(L\) is empty and \(h\ge2\), the oscillation in \(v\) is at most \(d\le\min((Y(B)-d)_+,1)\). If \(h=1\), the defect is \(d-f(V)=\min(V,d)\), and \(Y(B)\ge d+V\).
- A first difference \(\Delta_a f\) is nondecreasing and lies in \([-a,0]\). When \(h=0\) and \(L=\{a\}\), its defect is at most \(\min(a,(V+a-d)_+)\). This follows from \(\Delta_a f(0)=-a\) for a light label and the explicit formula \(\Delta_a f(V)=-\min(a,(d-V)_+)\).
- A second difference satisfies \(0\le\Delta_a\Delta_b f(V)\le\min(a,b,(V+a+b-d)_+)\). Its infimum is zero. This follows by applying the preceding first-difference formula at \(V+b\) and \(V\), or by splitting the intervals at the breakpoints. Thus \(h=0\) and two light labels also satisfy the required defect bound. When \(h\ge1\) and there are one or two light labels, the signed difference has oscillation at most the smallest light price, bounded by \(Y(B)-d\) and by one.
- For three light prices \(0<a\le b\le c<d\), the third difference has oscillation at most \(\min(2a,d)\). The first bound follows by differencing a second difference taking values in \([0,a]\). For the second bound it suffices to handle \(a>d/2\). Then every pair already saturates the hinge deficit, and with \(z=(d-v)_+\) the third difference is \((z-a)_++(z-b)_++(z-c)_+-z\). Its minimum on \([0,d]\) is \(-a\) and its maximum is \(\max(0,2d-a-b-c)\). The range width is at most \(d\), since \(b+c>d\). If \(h\ge1\), we have \(Y(B)-d\ge a+b+c\ge2a\), and the oscillation is also at most one. If \(h=0\), the boundary hypothesis gives \(Y(B)-d\ge d\).

This proves both polynomial signs. The means of \(Q\) agree by the moment assumption and the means of \(Y\) agree by the singleton moments. Using \((Y-t)_+=Y-t+(t-Y)_+\) proves the hinge comparison.

The combinatorial stopping argument is modeled for the empty indicator by the general-list induction in UnitBudgetSieve.lean. MixedBudgetSieve.lean checks the scalar inequalities for integer parameters and arbitrary scaling of the gap, hence rational instances. The written proof applies to real prices.

## Arithmetic application

Take \(x_p=\log p/\log M\), and use only first prime occurrences outside a fixed small-prime profile or an existing growing-core transfer. For each fixed profile the residual threshold is \(d\in[0,1]\). If every nonzero external price below one is on a prime \(p>M^{1/3}\), then a feasible mask has at most two external prices below \(d\). The theorem applies for every such profile and every target mask.

For low total weighted external reciprocal mass the full external reciprocal mass is bounded uniformly: unit prices contribute their weighted mass, and the nonunit primes contribute at most \(\log 3+o(1)\). Consequently the existing bounded-coefficient compatible-monomial transfer applies, with coefficient base two, and canonical errors from external prime powers vanish for a growing cutoff. For large weighted mass, the existing quadratic cap certificate suffices. This provides the coefficient-two comparison for these price vectors and arbitrary shifts. It does not prove the unrestricted comparison.
