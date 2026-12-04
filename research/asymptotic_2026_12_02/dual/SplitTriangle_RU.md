# Erdős–Surányi problem 708: exterior prices from 121/200

**Theorem.** Put \(a=121/200\). Let \(y=M^{o(1)}\) and take \(0\le w_p\le1\) on primes \(p\le M\). For \(p>y\) let positive \(w_p\) lie in \([a,1]\). For \(X(b)=\sum_{p\le M}w_p v_p(b)\), any interval \(I\) of \(M\) consecutive positive integers, and \(0\le t_0\le1\),
\[
\sum_{b=1}^{M}(t_0+X(b)-2)_+
 \le \sum_{b\in I}(t_0+X(b)-1)_+ + o(M).
\]
uniformly over prices, shifts and \(t_0\). At \(t_0=0\) this bounds the dual objective by \(2|A|+o(M)\) in the stated price band. The previous lower endpoint of that band was \(16/25\).

Use the admissible monomials and the transfer lemma from the [previous proof](ProductHinge_RU.md). Put \(x_p=\log p/\log M\), \(r_p=1/p\) and \(\mathcal R(y_E)=\prod_{p\in E}r_p\) for \(\sum_{p\in E}x_p\le1\). For exterior prices write \(W(B)=\sum_{p\in B}w_p\) and \(m=\sum_p w_pr_p\), omitting zero-price labels. First prove the core-free comparison. For \(m\ge3-\sqrt3\) the earlier quadratic argument applies. Thus assume \(m<3-\sqrt3<U=317/250\) and increase the exterior cutoff to \(\max(y,\log M)\).

## Coefficients for the two types of pairs

Let \(q\) be the next label in increasing prime order, put \(w=w_q\) and consider its predecessors \(p<q\) compatible with \(q\). Split them into \(C=\{p:2x_p+x_q\le1\}\) and the remainder \(D\). An admissible mask containing \(q\) has at most one member of \(D\). Define
\[
u_p=1-\frac{1-w_p}{w},\qquad
v=2-\frac1a,\qquad g=\frac va,\qquad
\alpha=\frac{57}{50},\qquad \beta=\frac{1387}{1000}.
\]
Then \(v\le u_p\le w_p\) and \(u_p\ge g w_p\), by \(w,w_p\in[a,1]\) and monotonicity of \(1-(1-w_p)/w\) in \(w\), together with \(u_p/w_p\ge (1/a)+(1-1/a)/w_p\ge g\).

For a predecessor pair admissible with \(q\) assign the coefficient
\[
K_{pj} =
\begin{cases}
\alpha (u_p w_j+u_j w_p)/2, & p,j\in C,\\
\beta u_p w_j, & p\in C,\ j\in D.
\end{cases}
\]
In the second formula the cheap label is specified explicitly, so permuting the pair gives the same coefficient. The source hinge increment \((W-2)_+\) is majorized by \(V_q=w\sum K_{pj} y_{qpj}\). With at most one predecessor it vanishes. With two it is at most \(w(u_p+u_j-1)_+\le w u_pu_j\le wK_{pj}\). With at least four there are six pairs with coefficients \(K_{pj}\ge\alpha av\) and \(6\alpha av\ge1\).

It remains to treat exactly three predecessors of prices \(x,y,z\), \(S=x+y+z\). The true increment is \(\min(w,(S+w-2)_+)\). If one predecessor is expensive, denote its price by \(z\). Then \(wK\) sums to
\[
 N=\alpha\left(xy-\frac{(1-w)(x+y)}2\right)
    +\beta\left((x+y)z-2(1-w)z\right).
\]
Expand \(x=a+r_x,y=a+r_y,z=a+r_z\) and \(r_i\ge0\) and discard nonnegative products \(r_i r_j\) to get
\[
N\ge b+\ell_1(r_x+r_y)+\ell_2r_z,
\quad
 b=(\alpha+2\beta)a(a+w-1),\
 \ell_1=\alpha(a-(1-w)/2)+\beta a,\
 \ell_2=2\beta(a+w-1).
\]
For three cheap predecessors the sum of \(wK\) is \(\alpha[xy+xz+yz-(1-w)S]\). The same expansion bounds it below by \(b+\ell(S-3a)\) with \(b=3\alpha a(a+w-1)\) and \(\ell=\alpha(2a+w-1)\).

For each resulting pair \((b,\ell)\) it suffices to check \(b,\ell\ge0\), \(b\ge3a+w-2\) and \(b+\ell(2-3a)\ge w\). They are affine in \(w\), so the endpoints \(a,1\), checked in Lean, suffice. For \(S\le2\) linear interpolation between \(S=3a\) and \(S=2\) gives \(b+\ell(S-3a)\ge S+w-2\), and nonnegativity covers the zero threshold. For \(S\ge2\) the lower bound is at least \(w\) by monotonicity. Use the smaller of the two slopes in the mixed case. This proves the source majorization pointwise.

On the target retain the previous minorant
\[
H_q=w y_q\left(\sum_{p\in C}u_p y_p-\sum_{\substack{p<j\\p,j\in C}}u_pu_j y_{pj}\right).
\]
When at most one predecessor in \(C\) occurs, use monotonicity of the increment. With at least two, the threshold-\(1\) increment is \(w\) and the bracket is at most \(1\) by Bonferroni for the union of independent events of probabilities \(u_p\).

## Integration of the reciprocal moments

Write
\[
 B_q=\sum_C u_pr_p,\quad P_q=\sum_C w_pr_p,\quad
 T_q=\sum_{C\cup D}w_pr_p,\quad z_q=\sum_{p<q}w_pr_p,\quad
 C_0=\frac{\alpha+1}{2},\quad d=\beta-C_0>0.
\]
Adding the diagonals and using \(u_pu_j\le(u_pw_j+u_jw_p)/2\) gives
\[
 \frac{\mathcal R(V_q-H_q)}{w r_q}
 \le B_q[C_0P_q+\beta(T_q-P_q)-1].
 \tag{1}
\]
For \(q\le M^{1/3}\) we have \(T_q=P_q=z_q\) and \(g z_q\le B_q\le z_q\). Put \(s=\sum_{q\le M^{1/3}}w_qr_q\). Bounding the positive and negative parts in (1) separately gives total early \(q\) contribution at most \(-R(s)+o(1)\), where
\[
 z_0=\min(s,1/C_0),\quad
 R(s)=g(z_0^2/2-C_0z_0^3/3)
       -C_0(s^3-z_0^3)/3+(s^2-z_0^2)/2.
\]
The function \(R\) increases up to \(1/C_0\) and then decreases. Its minimum on an interval is attained at an endpoint.

At \(q>M^{1/3}\) cheap predecessors cost at most \(1/3\), giving \(B_q\le P_q\le s\). All compatible predecessors cost at most \(1/2\). By Mertens and the strict bound \(\log(3/2)<\ell\) the sum over intermediate primes is at most \(\ell=811/2000\) for sufficiently large \(M\). Hence
\[
 T_q\le\min(z_q,s+\ell),\qquad
 \frac{\mathcal R(V_q-H_q)}{w r_q}
 \le B_q(\beta\min(z_q,s+\ell)-1)-dB_q^2.
 \tag{2}
\]
If \(s\le31/100\) then \(\beta(s+\ell)<1\). Late contributions are nonpositive by (2), and early contributions by (1). Now assume \(s\ge31/100\). For \(b\ge0\) define
\[
 F_b(z)=\max_{0\le u\le b}\{u(\beta z-1)-du^2\}
       =\frac{(\beta z-1)_+^2-(\beta z-1-2db)_+^2}{4d}.
\]
The function \(F_b(z)\) is nondecreasing in \(b\) and \(z\). Its antiderivative is
\[
 J_b(z)=\frac{(\beta z-1)_+^3-(\beta z-1-2db)_+^3}{12d\beta}.
\]
Divide \([31/100,U]\) into \(100\) equal intervals. For \(s\in[L,H]\) in one such interval put \(t=\min(U,H+\ell)\). The positive late contribution is at most
\[
 \int_L^{U} F_H(\min(z,t))\,dz+o(1)
 =J_H(t)-J_H(L)+(U-t)F_H(t)+o(1).
\]
Integration is uniform: the nodes \(z_q\) partition \([0,m]\) with steps \(w_qr_q=o(1)\), and the functions are uniformly Lipschitz on the fixed bounded rectangle. In all one hundred cases this explicit rational upper bound is below \(\min(R(L),R(H))-1/2000\), by theorem interval_margin in the [Lean check](SplitTriangle.lean). Consequently \(\mathcal R(V-H)\le o(1)\) as required.

## Small primes and the shift

The final transfer follows the [proof for the previous band](ProductHinge_RU.md). For \(m<U\) the exterior reciprocal mass is at most \(U/a\). Only admissible monomials of degree at most three and bounded coefficients are needed. Apply the cited transfer lemma after truncating small-core valuations and replacing exterior valuations by indicators. On small-core profile \(\sigma=\min(S,1)<1\) normalize \(w'_p=\min(w_p/(1-\sigma),1)\) and retain zero prices. Positive \(w'_p\) are again at least \(a\). The additive linear term has the same reciprocal mean on both sides and the normalized source threshold is at least \(2\). At \(\sigma=1\) a linear polynomial already gives both bounds. Remove the truncation to prove the theorem.

Lean 4.30.0 checks the two triangle inequalities, the endpoint values and the rational comparison on each of \(100\) intervals. The analytic proof uses Mertens' theorem, uniform integration and the cited transfer lemma.

**Convexity corollary.** For \(t_0=0\) the same conclusion holds for positive prices in \([A,B]\subseteq[1/2,1]\) if \(A\ge(79+42B)/200\). With common support interpolate between a constant price \(1/2\) and prices in \([121/200,1]\) with coefficient \(2B-1\). Apply source convexity and target affinity on each mask. For example, this covers \([0.553,0.75]\).
