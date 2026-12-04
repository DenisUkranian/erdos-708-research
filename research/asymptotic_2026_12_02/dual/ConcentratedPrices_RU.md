# Adding prices with small second moment

Let \(y=y(M)\to\infty\), \(\log y=o(\log M)\) and \(J=[1,M]\cap\mathbf Z\), and let \(I\) be any interval of \(M\) positive integers. Suppose prices \(w_p\in[0,1]\) are given for all primes \(p\le M\), with \(X(v)=\sum_{p\le M}w_pv_p(v)\). Partition the exterior primes into a chosen class \(L\subseteq(y,M]\) and its complement \(Q\). Define
\[
 \mu=\sum_{p\in L}\frac{w_p}{p},\qquad
 V=\sum_{p\in L}\frac{w_p^2}{p},\qquad
 d=(1-t_0-\mu)_+,
\]
where \(t_0\in[0,1]\) is a common constant. Set \(a_*=511/1026\) and
\[
 B_-(d)=\sum_{\substack{p\in Q\\0<w_p<a_*d}}\frac{\min(w_p,a_*d-w_p)}p,
 \qquad
 B_+=\sum_{p\in Q}\frac{(w_p-1/2)_+}p .
\]

**Theorem.** Uniformly over these data,
\[
 \sum_{v\in J}(t_0+X(v)-2)_+-\sum_{v\in I}(t_0+X(v)-1)_+
 \le M\left(4\sqrt V+\min\{B_-(d),B_+\}\right)+o(M).
 \tag{1}
\]
In particular \(V=o(1)\) and \(w_p\in\{0\}\cup[a_*d,1]\) for \(p\in Q\) give the asymptotic comparison with vanishing error. The lower threshold \(a_*d\) can be strictly smaller than \(1/2\) when \(\mu\) is positive. If \(t_0+\mu\ge1\) the remaining prices are arbitrary. Condition \(V=o(1)\) allows a nonzero limiting \(\mu\), for example if the maximum price in \(L\) tends to zero while \(\mu\) remains bounded. Prices on all primes up to \(y\) are arbitrary.

## Concentration of the class \(L\)

Write \(Y_p(v)\) for the divisibility indicator of \(p\). Replace exterior valuations by these indicators. The canonical loss is at most
\[
 M\sum_{p>y}\frac1{p(p-1)}=o(M),
\]
and the original target penalty dominates the indicator penalty. Both the two-spare-prime and growing-core proofs work with these indicators.

Split \(L\) into \(L_s\) with \(p\le\sqrt M\) and \(L_l\) with \(p>\sqrt M\). Use the corresponding subscripts for \(\mu_s,\mu_l,V_s,V_l\). Set \(S=\sum_{p\in L_s} w_pY_p\) and \(T=\sum_{p\in L_l}w_pY_p\). Averaging on either window \(K\) gives
\[
 \mathbb E_K(S-\mu_s)^2
 =\sum_{p\in L_s}w_p^2(1/p-1/p^2)+o(1)\le V_s+o(1).
 \tag{2}
\]
Indeed for \(p\ne q\) the mean of \(Y_pY_q\) equals \(1/(pq)+O(1/M)\) and the first-moment error is also \(O(1/M)\). After expanding the centered expression the error is at most
\[
 O\left(\frac{\pi(\sqrt M)^2+\mu_s\pi(\sqrt M)}M\right)=o(1).
\]
Here \(\mu_s\le\sum_{p\le\sqrt M}1/p=O(\log\log M)\), while \(\pi(\sqrt M)=O(\sqrt M/\log M)\). Cauchy–Schwarz gives \(\mathbb E_K|S-\mu_s|\le\sqrt{V_s}+o(1)\).

For \(T\) use nonnegativity and the first moment to obtain \(\mathbb E_K|T-\mu_l|\le 2\mu_l+o(1)\). By Cauchy–Schwarz,
\[
 \mu_l^2\le V_l\sum_{\sqrt M<p\le M}\frac1p\le\tfrac34 V_l
\]
for sufficiently large \(M\), since the last sum is \(\log2+o(1)\) and \(\log2<3/4\). Applying Cauchy–Schwarz again gives
\[
 \mathbb E_K|S+T-\mu|\le\sqrt{V_s}+2\mu_l+o(1)
 \le2\sqrt{V_s+V_l}+o(1).
 \tag{3}
\]
The more precise cost over the two windows is \(2\sqrt{V_s}+4\mu_l+o(1)\). For \(\lambda=\max_{p\in L}w_p\) it can also be bounded in terms of \(2\sqrt{\lambda\mu_s}+4\lambda\log 2+o(1)\) because \(\mu_l\le\lambda(\log2+o(1))\) and \(V_s\le\lambda\mu_s\).

Since the positive part is 1-Lipschitz, we may replace the load \(S+T\) by the same constant \(\mu\) on both windows at cost \(4M\sqrt V+o(M)\).

## Comparing the remaining load

Let \(W(v)\) be the load of the remaining labels \(Q\) and the small core, counting distinct exterior primes. If \(t_0+\mu\ge1\) the target hinge is the linear function \(t_0+\mu+W-1\), which majorizes the canonical hinge. Counting multiples of each prime or prime power shows that the linear target sum dominates its canonical counterpart.

Suppose \(d=1-t_0-\mu>0\). After the first replacement compare \((W-1-d)_+\) on \(J\) with \((W-d)_+\) on \(I\). If every positive price on \(Q\) is at least \(a_*d\), put \(u_p=\min(w_p/d,1)\) for every remaining prime including the core. Let \(U\) be the resulting load and \(R\) the load of the excess prices \((w_p-d)_+\). Then \(W=dU+R\). If \(R(v)>0\), at least one label contributes a normalized unit and hence \(U(v)\ge1\). Therefore
\[
 (W-d)_+=R+d(U-1)_+,qquad
 (W-1-d)_+\le R+d(U-2)_+.
\]
The inequality follows from \(d\le1\) and 1-Lipschitz continuity. Counting multiples transfers the linear sum \(R\). For \(U\) apply the [growing-core comparison for exterior prices from \(a_*\)](BelowHalfWide_RU.md), since all normalized exterior prices belong to \(\{0\}\cup[a_*,1]\).

In the general case round the exterior prices \(0<w_p<a_*d\) to the nearest point of \(0,a_*d\). By monotonicity and 1-Lipschitz continuity charge a downward change to the source hinge and an upward change to the target hinge. On either interval the number of multiples of \(p\) is at most \(M/p+1\), giving total cost \(MB_-(d)+o(M)\). Alternatively lower all exterior prices above \(1/2\) to \(1/2\) and apply the [two-spare-prime comparison](https://github.com/DenisUkranian/erdos-708-research/blob/main/research/uniform_three_2026_11_26/TWO_SPARES.md) with common constant \(t_0+\mu\) at cost \(MB_++o(M)\). If the constant is already at least one the earlier linear argument suffices. The aggregate endpoint error is \(O(\pi(M))=o(M)\). This proves (1).

For the dual objective \(\Phi_A(w)=\sum_{a\in A}X(a)-\sum_{b\in I}(X(b)-1)_+\) with \(t_0=0\) we obtain the upper bound \(2|A|\) plus the right side of (1). We may choose \(L\) freely and optimize over low-price bands. For example, an extremal dual vector violating coefficient two at \(|A|\asymp M\) cannot consist of vanishingly small prices and one interval \([a_*(1-\mu)_+,1]\).

## Exact reduction of the intermediate range to finitely many prices

Suppose exterior loads count distinct primes and all positive prices belong to \([a,1]\) for fixed \(1/3\le a<1/2\). With no additional constant it suffices to compare hinges for prices in \(\{a,1/2,1-a,1\}\). Zero prices stay outside the support.

Partition the price box by the hyperplanes \(w_p+w_q=1\). The whole target penalty is affine on each resulting polytope. With at most one label it vanishes. With two labels its sign is fixed by the corresponding wall. With at least three labels every sum is at least one. The source hinge is convex, so the maximum of source minus target on a polytope occurs at a vertex.

At a vertex join labels satisfying \(w_p+w_q=1\). The prices alternate along each path as \(x,1-x\). On a component containing an odd cycle all prices equal \(1/2\). On a bipartite component meeting no active box boundary we could increase the prices on one side and decrease those on the other, or do the reverse. These perturbations preserve all active equalities. Inactive constraints have positive slack and remain satisfied for sufficiently small steps in both directions. This contradicts extremality. Each remaining component thus has a coordinate \(a\) or \(1\). Starting at \(a\) propagates \(a,1-a\). A coordinate equal to one has no neighbor since its neighbor would have price zero. This gives the finite set. The argument also applies at each fixed exterior threshold after truncation and normalization of the small profile. The arithmetic comparison for the resulting finite set remains open.

## Verification

`ConcentratedPrices.lean` checks the inductive finite Cauchy–Schwarz bound, the rational combination of the two terms of budget (3), the two pointwise hinge-change inequalities, the linear case \(t_0+\mu\ge1\), the rational certificate for \(\log2<3/4\) and the local complement equations on graph edges. `GrowingCore.lean` verifies normalization and separation of the linear excess. The written argument supplies the Mertens, growing-core and two-spare-prime inputs and the vertex argument.
