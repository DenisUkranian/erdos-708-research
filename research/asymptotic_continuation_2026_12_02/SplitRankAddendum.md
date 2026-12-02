# A rank strip and arbitrary prices above the cubic scale

This extends the rank-permutation certificate to an interval of prime exponents with fixed reciprocal rank, plus all larger primes above the cubic scale. It permits one partially admissible residual rank for each larger prime.

## 1. The scalar budget geometry

Fix an integer \(r\ge39\). Partition the labels into \(C\sqcup H\), with additive costs
\[
 \frac1{r+1}<x_i\le\frac1r\quad(i\in C),
 \qquad \frac13<x_h\le1\quad(h\in H).
\]
Allowed masks have total cost at most one. For arbitrary prices in \([0,1]\), there is an allowed-monomial polynomial \(G\) such that
\[
 0\le G(B),\quad G(B)\ge (W(B)-2)_+\quad\text{on allowed masks},
 \qquad G(B)\le(W(B)-1)_+\quad\text{on every mask}.
\]
No spacing or residual rank assumption is imposed among the costs of the large labels.

## 2. Two omitted prefix steps at one less degree

In Theorem 1 of RankPermutationHinge.md, replace the horizon \(r\) by \(R\) and require degree at most \(R-1\), still with a specified error on masks of size at most \(R\). For prefix size \(s\), use the interpolant to \(\phi_s\) at nodes \(s+1,\ldots,R\) if \(R-s\) is even and at nodes \(s+2,\ldots,R\) if \(R-s\) is odd. Empty interpolation lists mean the zero polynomial. In both cases the number of nodes is even, so the same consecutive-pair argument bounds the interpolant above by \(\phi_s\) on integers \(N\ge s\). Substituting in (1) gives a polynomial lower bound for any inclusion-monotone \(f\) with zero empty value, now of degree at most \(R-1\).

On a mask \(D\) of size \(N\le R\), let \(C_k(D)\) be the average of \(c_f(S)\) over its \(k\)-element subsets, so that \(C_N(D)=c_f(D)\). For \(2\le N\le R\) and \(R\ge2\), the error is exactly
\[
 a_N C_N(D)+b_N C_{N-1}(D),
 \qquad
 (a_N,b_N)=
 \begin{cases}
 \bigl(N/R,\ N(N-1)/(R(R-1))\bigr),&R-N\text{ even},\\
 \bigl(N(2R-N-1)/(R(R-1)),\ 0\bigr),&R-N\text{ odd}.
 \end{cases}
\]
For \(N=1\) the same top coefficient holds when \(R\ge2\), without a previous-rank term. For \(R=1\) use the zero polynomial. All coefficients belong to \([0,1]\), and \(a_N+b_N\le2N/R\). These inequalities follow directly by \(1\le N\le R\); in the odd case \(N\le R-1\), with \(N(2R-N-1)\le R(R-1)\). In particular the polynomial is nonnegative for \(N\le R\). The loss is at most \(f(D)-\mathbb E f(D')\), with \(D'\) obtained by deleting two uniformly chosen distinct members if \(N\ge2\), or all members if \(N=1\). When \(f\) is one-Lipschitz in the additive cheap load, the loss is also at most \(2W(D)/R\), since each average last increment is bounded by the mean cheap price \(W(D)/N\).

Here is the exact error calculation. The case of omitting only \(s\) was computed in Theorem 1. When omitting \(s,s+1\), put \(d=R-s-1\), the even number of interpolation nodes. At \(N=s+1\), the divided difference from consecutive nodes and the beta integral give absolute error \(s/((R-1)R)\), to divide by \(\phi_s(s+1)=1/(s+1)\). At \(N=s\), initially interpolate the function \(t^n\) at nodes \(2,\ldots,d+1\) and evaluate it at \(n=0\). Its Newton sum is \(t^2\sum_{j=0}^{d-1}(j+1)(1-t)^j\), since \(\binom{-2}{j}=(-1)^j(j+1)\). Its error from one is \((1-t)^d(1+dt)\), also valid for \(d=0\). Integrating against \(s(1-t)^{s-1}dt\) gives \(s(2R-s-1)/(R(R-1))\). This uses only finite sums.

## 3. The baseline is exact at cheap rank two

Take \(f_0(D)=(W(D)-1)_+\) and apply Theorem 1 to the cheap class. If \(r\) is odd, its polynomial is already exact at \(N=2\). If \(r\) is even, alter only the prefix-size \(s=2\) interpolation: instead of omitting \(2\) from the list \(2,\ldots,r\), omit \(m=r-2\). Both remaining consecutive blocks have even length, and the same sign argument applies. At \(N=m\), the relative interpolation loss for prefix size \(s=2\) is \(2/r\). More generally, if the even-node list is obtained by omitting admissible \(m\) from \(s,\ldots,r\), the relative loss at \(m\) is
\[
 \frac{s}{r}\frac{\binom r s}{\binom r m}.
\]
Indeed the divided difference over all consecutive nodes gives absolute value \((s/r)(m-s)!(r-m)!/(r-s)!\), using Theorem 1's finite difference. Divide by \(\phi_s(m)\). At \(m=r-2\) the other possible loss is the standard top term of size at most \(m/r\); the sum is at most one. At all other cheap ranks the previous bound remains. Denote the adjusted baseline by \(G_0\). It is pointwise bounded above by \(f_0\), pays the pure cheap source hinge, and for every cheap set that can occur with an exception its loss is at most \(W(D)/r\) and zero at \(N=2\). Indeed any such set has \(N<2(r+1)/3<r-2\), by the costs.

## 4. Gluing the large labels

For \(h\in H\), put \(R_h=\lfloor r(1-x_h)\rfloor+1\). Every actual cheap rank with \(h\) is at most \(R_h\) since \(1-x_h\le1\) implies \(\lfloor(r+1)(1-x_h)\rfloor\le R_h\). Conversely every subset of at most \(R_h-1\) cheap labels is compatible with \(h\) since \(R_h-1\le r(1-x_h)\) and each cheap cost is at most \(1/r\).

Use the polynomial of §2 with horizon \(R_h\) on the marginal
\[
 f_h(D)=(W(D)+w_h-1)_+-(W(D)-1)_+.
\]
For \(R_h=0\) take \(G_h=0\). Thus all monomials of \(y_hG_h\) are allowed. Set \(G=G_0+\sum_h y_hG_h\). The target proof is unchanged from Corollary 3 in RankPermutationHinge.md, by convexity of the hinge.

For an allowed source, at most two exceptions occur. Without exceptions the adjusted baseline suffices. For exactly one exception, write \(N=|D|\), \(W=W(D)\), where \(D\) is the cheap subset. When \(W<1\) the baseline loss vanishes and the marginal loss is at most \(w_h\le1\). For \(N\le2\) the baseline is exact and again the marginal loss is at most \(w_h\). For \(N\ge3\), \(W\ge1\), let \(V\) denote the cheap load after two uniformly random deletions. The marginal loss is at most \(\mathbb E(1-V)_+\), because \(f_h(W)=w_h\) when \(W\ge1\) and \(w_h-f_h(V)\le(1-V)_+\). Meanwhile
\[
 \mathbb E\min(1,V)\ge \frac{\mathbb E V}{N-2}
 =\frac{W}{N}\ge \frac{W}{r},
\]
since \(0\le V\le N-2\). This pays the baseline loss, so the joint loss is at most one.

For two exceptions \(h,j\), their individual costs are below \(2/3\), so \(R_h,R_j>r/3\). If \(W<1\) and the source excess is positive, \(f_0+f_h+f_j\) has reserve \(W\) beyond the source hinge, as in §3 of RankPermutationHinge.md. The loss is at most \(2W(1/R_h+1/R_j)\le12W/r\le W\). For \(1\le W\le3\) the baseline plus the two true marginals equals the target hinge on that source. The loss is at most
\[
 W\left(\frac1r+\frac2{R_h}+\frac2{R_j}\right)\le \frac{39}{r}\le1.
\]
For \(W\ge3\), deleting two cheap labels leaves load at least one. Both marginals have zero loss and the baseline loss is at most \(W/r\le1\).

Every individual polynomial on the allowed source has nonnegative value (including at the changed baseline rank, where all relative error factors stay in \([0,1]\)), so all the hinge lower bounds follow. This proves the claimed comparison. The normalization to \(0\le d\le1\) and arithmetic transfer with \(O_c(M/\log M)\) are the same as for RankPermutationHinge.md. For example it covers arbitrary prices on active primes \(M^{1/(r+1)}<p\le M^{1/r}\) together with arbitrary prices on active primes \(p>M^{1/3}\). It leaves arbitrary prices across two or more lower exponent strips open.
