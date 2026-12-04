# Mixed prices of one third and from 299/300 to one

**Theorem.** Let \(y=y(M)\to\infty\), let \(P\subseteq[y,M]\) be a set of primes and suppose that for each \(p\in P\) the price \(w_p\) equals \(1/3\) or belongs to \([299/300,1]\). Put \(X(v)=\sum_{p\in P}w_pv_p(v)\). Then uniformly for every interval \(I\) of \(M\) consecutive positive integers,
\[
 \sum_{v=1}^M(X(v)-2)_+\le\sum_{v\in I}(X(v)-1)_++o(M).
 \tag{1}
\]
In particular these mixed dual prices cannot witness failure of coefficient two when \(|A|\asymp M\). Heavy prices may be chosen independently throughout the stated interval.

Replacing exterior valuations by first-occurrence indicators on the source costs \(o(M)\) since the loss is at most \(M\sum_{p\ge y}1/[p(p-1)]\). Restoring valuations only increases the target hinge. We therefore count distinct labels. Write \(m=\sum_{p\in P}w_p/p\). For \(m\ge1263/1000\) the [large-mass canonical-cap estimate](MassThreshold_RU.md) gives \(\mathbb E_{[1,M]}\min(X,2)\ge1+1/4000-o(1)\) already on the indicators. Their linear sums on the two windows differ by \(o(M)\), and the target cap at one is at most one, proving (1). Assume \(m<1263/1000\) and put \(L=3789/1000\), so \(\sum_{p\in P}1/p<L\).

## Triple scale and baseline transfer

Call labels with prices \(w_q\ge299/300\) expensive, and for each set \(e_q=3w_q-1\in[199/100,2]\). Three times the distinct-label load of a row equals \(N+\sum_{q\mid v,\ q\text{ expensive}}e_q\), where \(N\) counts present labels. The baseline hinges \((N-6)_+\) on the source and \((N-3)_+\) on the target compare by the [spare-prime method](https://github.com/DenisUkranian/erdos-708-research/blob/main/research/uniform_three_2026_11_26/TWO_SPARES.md).

For an explicit form valid for arbitrary \(y\to\infty\) order the labels by prime size. For a present anchor \(q\) the baseline source requires six earlier primes and the target three. On the source fix the three smallest earlier labels \(p_1<p_2<p_3\) and put \(r=p_3\) and \(d=qp_1p_2p_3\). From the quotient by \(d\) extract its full \(r\)-smooth part \(v\), leaving a composite number with prime factors \(>r\). With \(d,v\) fixed compare the count of such composites up to \(H'=M/(dv)\) with the number of all \(r\)-rough integers in the target quotient window of length \(H'\). The error \(o(H'/\log r)\) is uniform in \(H'\ge r^2\) and \(r\to\infty\) as in the [comparison for prices one half and one](RootedMixedFull_RU.md). For bounded \(\log H'/\log r\) use the lower linear sieve and Buchstab's function; for unbounded parameters use the fundamental lemma. Target classes for fixed \(q\) are disjoint, since the first three earlier labels and the smooth part can be recovered from a target row. The full sum of \(1/v\) over smooth parts is \(\ll\log r\) by Mertens' theorem, and the sum of \(1/d\) over quadruples is \(\le L^4/24\). Hence the total error is \(o(M)\).

## Allocation of the additional contribution

Let \(K\) count expensive labels in a row and let \(E=\sum e_q\) be their additional weight. The new target contribution \((N+E-3)_+-(N-3)_+\) dominates the sum over expensive \(q\) of the functions
\[
 g_{e_q}(N-1),\qquad g_e(0)=0,\qquad g_e(1)=e-1,\qquad g_e(j)=e\  (j\ge2).
 \tag{2}
\]
For \(N\ge3\) the target contribution equals \(E\). For \(N=2\) and \(K\ge1\) it equals \((E-1)_+\ge E-K\). For \(N\le1\) the required sum is zero.

For the source increment \((N+E-6)_+-(N-6)_+\) we obtain the following upper allocation over expensive \(q\):
\[
 f_{e_q}(N,K)=\left(e_q-\frac{(6-N)_+}{K}\right)_+.
 \tag{3}
\]
Indeed the increment vanishes for \(K=0\). For \(K\ge1\) it equals \((E-(6-N)_+)_+\) and the positive part of a sum is bounded by the sum of its positive parts.

Fix an expensive label \(q\) and divide its multiples by \(q\), obtaining windows of length \(H=M/q\). Let \(Z\) count the other labels up to \(\sqrt H\), \(s\) be their reciprocal mass, and \(J\) the number of expensive ones present among them. On the canonical interval let \(Y\in\{0,1\}\) count the other present labels above \(\sqrt H\) and \(V\le Y\) the expensive ones among them. In (3) we then have \(N=Z+Y+1\) and \(K=1+J+V\). Write \(C=Y+2(J+V)\). A nonzero source increment for \(q\) requires at least two other labels, hence \(H\ge y^2\). Otherwise nonnegativity on the target already gives the comparison. On both windows,
\[
 \mathbb E Z=s+o(1),\qquad \mathbb E\binom Z2=s^2/2+o(1)
 \tag{4}
\]
uniformly: all small pair products are at most \(H\), the error \(O(\pi(\sqrt H)^2/H)\) vanishes and the diagonal mass is \(\sum_{p\ge y}p^{-2}=o(1)\). Counting canonical multiples yields \(\mathbb E\binom Z3\le s^3/6\). Also \(\mathbb E Y\le\log2+o(1)<694/1000\) for large \(H\) by Mertens' theorem, since \(Y\) can use only \(\sqrt H<p\le H\). The termwise counts of canonical multiples give \(\mathbb E[Z+Y+(199/100)(J+V)]\) at most \(3m\). Thus (4) gives the coupled estimate
\[
 \mathbb E C\le \frac{200}{199}(L-s)-\frac1{199}\mathbb E Y+o(1).
 \tag{5}
\]

## Small reciprocal mass of small labels

Put \(z=Z\), \(n=z+Y+1\), \(k=1+J+V\) and \(e=e_q\). We have the pointwise comparisons
\[
\begin{split}
 f_e(n,k)&\le (e-1)z-(e-3/2)\binom z2+\tfrac3{10}\binom z3,\\
 g_e(z)&\ge(e-1)z-\tfrac{3e-4}{6}\binom z2 .
\end{split}
 \tag{6}
\]
For \(z\le5\) in the first inequality and \(z\le7\) in the second, check the finite ranges \(Y\in\{0,1\}\), \(0\le J\le z\) and \(0\le V\le Y\) at the two endpoints of \(e\in[199/100,2]\). This suffices because in the first inequality the left side is convex in \(e\) and the right side affine, and both sides of the second are affine. For \(z\ge5\) the first right side is minimized in \(e\) at \(e=2\) (the coefficient of \(e\) is \(z-\binom z2\le0\)); there it is at least two and increases by Pascal's identity. In the second inequality the right side decreases beyond \(z\ge7\) by the difference \(e-1-(3e-4)z/6<0\), while the left side is constant.

The number of other target labels is at least \(Z\), and \(g_e\) is nondecreasing. Thus (4) and (6) give a target advantage of at least
\[
 \frac{s^2}{60}(15e-25-3s)-o(1)\ge-o(1)\qquad(0\le s\le161/100).
 \tag{7}
\]
The final sign follows from \(15(199/100)-25-3(161/100)=1/50\).

## Remaining masses

For \(e\le2\) and \(a\ge0\) we have \((e-a)_+\le(e/2)(2-a)_+\). Thus on the source \(f_e\le(e/2)f_2\). On the target,
\[
 g_e(z)=(e/2)\min(2,z)-(1-e/2)\mathbf1_{z=1}.
\]
By (4) and the pointwise quadratic minorants \(\min(2,z)\ge z-\binom z2/3\) and \(\min(2,z)\ge 4z/5-\binom z2/5\) we obtain \(\mathbb E_I\min(2,Z)\ge T(s)-o(1)\), where
\[
 T(s)=\max\{s-s^2/6,4s/5-s^2/10\}.
\]
For the minorants check \(z\le7\), after which the right sides decrease. For the singleton term \(\Pr_I(Z=1)\le\rho(s)+o(1)\), with \(\rho=1\) for \(s<2\), \(\rho=2/3\) for \(2\le s<3\) and \(\rho=3/7\) for \(s\ge3\). Indeed the variance of \(Z\) given by (4) is \(s+o(1)\). The one-sided Chebyshev inequality for \(s\ge2\) bounds the probability of \(Z\le1\) by \(s/(s+(s-1)^2)+o(1)\), which decreases in \(s\ge2\). Divide both means in the comparison by \(e/2\) to obtain the target lower bound \(T(s)-\rho(s)/199-o(1)\).

For the canonical function \(f_2\) use the three pointwise majorants
\[
 f_2(n,k)\le \min\left\{
 \frac{3\binom z2+2Y+2C}{11},
 \frac{\binom z2+3Y+C}{5},
 \frac{\binom z2+4C}{5}
 \right\}.
 \tag{8}
\]
For \(z<5\) finite tables check them. For \(z\ge5\) all the right sides are at least two. Put \(B=694/1000\) and \(A_s=\frac{200}{199}(L-s)\). By (4), (5) and (8) the source upper bound is \(\min(S_1,S_2,S_3)+o(1)\), where
\[
 S_1=3s^2/22+\tfrac2{11}(A_s+\tfrac{198}{199}B),\quad
 S_2=s^2/10+\tfrac15(A_s+\tfrac{596}{199}B),\quad
 S_3=s^2/10+\tfrac45 A_s.
\]
After (5) the coefficient of \(\mathbb E Y\) in the inequality for \(S_3\) is negative, so here we used nonnegativity of \(Y\).

Throughout \(161/100\le s\le L\) Lean verifies
\[
 T(s)-\rho(s)/199 > \min(S_1(s),S_2(s),S_3(s))+1/2000.
 \tag{9}
\]
On 2179 cells of width \(1/1000\) use the left endpoint for positive linear terms in \(T\) and for \(A_s\) in the upper bound \(S_i\). Use the right endpoint for each quadratic term. The value of \(\rho\) on the left gives its cellwise maximum. The integer certificate therefore proves (9) throughout each cell. Independent exact rational calculation gives a minimum cell margin of \(4432007/6965000000\), exceeding \(1/2000\).

Thus each fixed additional label \(q\) satisfies the comparison with error \(o(H)\) by (7) and (9). The error is uniform on windows with \(H\ge y^2\), and summing over \(q\) costs \(o(M)\) since \(\sum_{q\in P}1/q<L\). The baseline comparison and restoration of full valuations give (1).

`MixedThirdNearUnit.lean` checks the finite cases of (6) and (8), the target minorants, the 2179 rational rows, the sign in (7) and \(\log 2<694/1000\) using an exponential polynomial. The written proof uses Mertens' theorem and the linear sieve.
