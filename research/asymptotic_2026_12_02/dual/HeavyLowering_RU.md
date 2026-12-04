# A single minorant for lowering fractional heavy prices

Let \(y=y(M)\to\infty\), \(w_p\in[0,1]\) and \(w_p=0\) for \(p\le y\). Write \(H=\{p:w_p>1/2\}\), \(L=\{p:0<w_p\le1/2\}\) and \(F=\{h\in H:w_h<1\}\). For \(h\in F\) put \(e_h=w_h-1/2\) and \(\delta_h=1-w_h\), and for each \(j\in H\) put \(\delta_j=1-w_j\). Let \(m_H=\sum_Hw_h/h\), \(m_L=\sum_Lw_p/p\), \(m=m_H+m_L\) and \(K=\sum_H1/h\).

For \(h\in F\) call labels \(p\ne h\) individually cheap if \(hp^2\le M\). Assign them prices
\[
 u_{h,p}=\begin{cases}
 1,&p\in H,\\
 (w_p-\delta_h)_+/e_h,&p\in L.
 \end{cases}
\]
Define \(B_h=\sum_{p:\,hp^2\le M,\ p\ne h}u_{h,p}/p\), omitting zero-price labels. Also put
\[
C_h=\sum_{\substack{\{j,k\}\subseteq H\setminus\{h\}\\hjk\le M}}\frac1{jk},\qquad
D_h=\sum_{\substack{j\in H\setminus\{h\}\\hj\le M}}
 \frac1{j(1/2+\delta_j)}
       \sum_{\substack{p\in L\\hjp\le M}}\frac{w_p}{p},
\qquad
E_h=\sum_{\substack{\{p,q,r\}\subseteq L\\hpqr\le M}}
       \frac{w_pw_qw_r}{pqr}.
\]

**Theorem.** If
\[
 \sum_{h\in F}\frac{e_h}{h}\left(B_h-\frac{B_h^2}2-C_h-D_h-8E_h\right)\ge-o(1),
 \tag{1}
\]
then for \(X_w(v)=\sum_{p\le M}w_pv_p(v)\) and every positive interval \(I\) of length \(M\), uniformly,
\[
 \sum_{v=1}^M (X_w(v)-2)_+
 \le \sum_{v\in I}(X_w(v)-1)_++o(M).
 \tag{2}
\]
Heavy and light prices may take arbitrary values and locations satisfying (1). The condition uses compatibility of monomials and restricts the class of price vectors.

In particular it suffices that \(m<1/3\) and
\[
 (1-3m)\sum_{h\in F}\frac{e_h B_h}{h}
 \ge
 (m^2+4m^3/3)\sum_{h\in F}\frac{e_h}{h}-o(1).
 \tag{3}
\]
For \(m\le1/6\) the condition \(\sum_{h\in F} e_h B_h/h\ge (m/2)\sum_{h\in F}e_h/h-o(1)\) suffices. The margin from other labels can then pay for labels without cheap predecessors. This does not bound the unweighted reciprocal mass of \(L\).

## A base vector and a common target increment

Replace exterior valuations by first-occurrence indicators \(y_p\). The canonical error is at most \(M\sum_{p>y}1/[p(p-1)]=o(M)\) and restoring target valuations can only increase the hinge. For \(m\ge3-\sqrt3\) the [quadratic canonical cap bound](ProductHinge_RU.md) gives (2). Hence assume \(m<3-\sqrt3\), in particular \(K\le 2m\).

Lower every price in \(F\) to \(1/2\), keeping other prices fixed. The resulting base vector \(v\) has prices in \([0,1/2]\cup\{1\}\) and satisfies (2) by the [comparison for unit and arbitrary light prices](FullMixedCore_RU.md). Restore \(w_h\) in a common order \(h\in F\). Let \(Z\) be the current load from the other labels on a row with \(y_h=1\). The target hinge increment is
\[
 (Z+w_h-1)_+-(Z+1/2-1)_+
 =\min(e_h,(Z-\delta_h)_+).
 \tag{4}
\]
If another heavy label occurs then \(Z\ge1/2\), and the increment is \(e_h\). Otherwise \(Z\) is the sum of light prices, and \(\sum (w_p-\delta_h)_+\le (Z-\delta_h)_+\) for any cheap light labels present: with \(k\ge1\) positive terms the left side subtracts \(k\delta_h\).

For cheap light labels \(0\le u_{h,p}\le2w_p\le1\). Thus the increment (4), multiplied by \(y_h\), is at least
\[
 e_h y_h
 \left[\sum_{p\ {\rm cheap}}u_{h,p}y_p-
       \sum_{\{p,q\}\ {\rm cheap}}u_{h,p}u_{h,q}y_{pq}\right].
 \tag{5}
\]
In the presence of a cheap heavy label the bracket is at most one by Bonferroni. Otherwise (4) is at least \(e_h\min(1,\sum_pu_{h,p}y_p)\), which also bounds the bracket above. All monomials are admissible since cheap \(p,q\) satisfy \(hpq\le M\).

Add (5) over the same price-restoration steps to get a single lower polynomial for the target hinge difference. Each monomial coefficient is bounded by a constant times \(e_h\) for its anchor label and \(1\) or \(2w_p\) for each other heavy or light label. Its total reciprocal norm is bounded because \(K,m_L=O(1)\). Boundary moduli \((M^{1-\varepsilon},M]\) have small total weight: fixing the other factors restricts the largest prime to an exponent band of width \(\varepsilon\) above \((1-\varepsilon)/3\), with reciprocal mass \(O(\varepsilon)+o_\varepsilon(1)\) by Mertens. Other moduli have relative counting error \(O(M^{-\varepsilon})\). Therefore, after dividing by \(M\), (5) contributes at least \((e_h/h)(B_h-B_h^2/2)\) in mean with a total error \(o(1)\) over \(h\).

## Source cost

In step \(h\) the true source hinge increment is at most
\[
 y_h\min(e_h,(X_w-2)_+).
 \tag{6}
\]
by monotonicity of the load along the path and the hinge's Lipschitz constant one. Let \(V\) be the total light price on the row.

If at least two other heavy labels occur with \(h\), the canonical row count divided by \(M\) is at most \(C_h/h\) by summing compatible triples. Also \(C_h\le B_h K\) since at least one of \(j,k\) is cheap in every admissible triple \(h,j,k\).

If \(j\) is the only other heavy label, then
\[
 \min(e_h,(V-\delta_h-\delta_j)_+)
 \le \frac{e_h V}{1/2+\delta_j}.
 \tag{7}
\]
For \(d,e,x\ge0\) check \((d+e)\min(e,(x-d)_+)\le ex\) on the intervals \(x\le d\), \(d\le x\le d+e\) and \(x\ge d+e\). Here \(d=\delta_h+\delta_j\) and \(d+e_h=1/2+\delta_j\). Summing (7) over canonical multiples of admissible triples \(hjp\) bounds the mean by \(e_h D_h/h\).

If \(h\) is the only heavy label, (6) is at most \(2e_h(V-1)_+\). For \(V\le1\) it vanishes. For \(V>1\) use the same scalar estimate with \(x=V-1\), \(d=\delta_h\) and \(d+e_h=1/2\). The light prices satisfy
\[
 (V-1)_+\le4\sum_{\{p,q,r\}\subseteq L}w_pw_qw_r y_{pqr}.
 \tag{8}
\]
Independently retain each light label present with probability \(2w_p\). For the number retained \(N\) we have \(2V=\mathbb E N\) and the integer inequality \((N-2)_+\le\binom N3\). Convexity gives (8). This case costs the source at most \(8e_hE_h/h\).

Comparing all steps using (1) and the base comparison proves (2). For (3) use \(B_h\le K+2m_L\le2m\), \(C_h\le B_h K\), \(D_h\le2K m_L\) and \(8E_h\le(4/3)m_L^3\). Then
\[
 B_h-B_h^2/2-C_h\ge B_h(1-3m),\qquad
 2K m_L+(4/3)m_L^3\le m^2+(4/3)m^3,
\]
where \(2K m_L\le4m_Hm_L\le m^2\). When \(m\le1/6\) we have \((m/2)(1-3m)\ge m^2+(4/3)m^3\), proving the last assertion.

## Exact rounding for optimal prices

Here retain all valuations and drop the assumption \(w_p=0\) on small primes. Let \(w\) maximize
\[
 \Phi(w)=\sum_{a\in A}X_w(a)-\sum_{b\in I}(X_w(b)-1)_+
\]
on the cube. Feasibility of the full cover and the usual clipping of dual prices at one give LP duality. Complementary slackness supplies an optimal fractional cover \(u_b\in[0,1]\) with \(u_b=1\) for \(X_w(b)>1\), \(u_b=0\) for \(X_w(b)<1\), and \(\sum_A v_p(a)=\sum_Iu_bv_p(b)\) for coordinates \(0<w_p<1\). Consequently, for each \(v\) agreeing with \(w\) on its boundary coordinates,
\[
 \Phi(w)-\Phi(v)=\sum_{b\in I}
 \big[(X_v(b)-1)_+-u_b(X_v(b)-1)\big].
 \tag{9}
\]

Keep all light and unit prices, and replace every \(h\in F\) by \(1/2\) or \(1\). A nonzero contribution in (9) requires exactly one heavy occurrence, namely \(v_h(b)=1\) with all other heavy valuations zero. Let \(J_h\subseteq I\) be those rows and put \(V(b)=\sum_Lw_pv_p(b)\). Independently for each \(h\) choose the smaller of the exact rounding costs
\[
 A_h=\sum_{b\in J_h}(1-u_b)V(b),\qquad
 Z_h=\sum_{b\in J_h}u_b(1/2-V(b))_+.
 \tag{10}
\]
The first choice rounds to one and the second to one half. In the second formula \(V(b)\ge1/2\) gives \(X_w>1\) and \(u_b=1\). For \(V(b)<1/2\) it follows directly from (9). Thus there is a vector in \([0,1/2]\cup\{1\}\) with exact loss \(\sum_{h\in F}\min(A_h,Z_h)\).

For \(s_h=\sum_{b\in J_h}u_b\) and \(n_h=|J_h|>0\) we also have
\[
 \min(A_h,Z_h)\le\frac{s_h(n_h-s_h)}{2n_h}.
\]
Indeed \(A_h\le\delta_h(n_h-s_h)\) and \(Z_h\le e_hs_h\) since \(u_b<1\) implies \(V(b)\le\delta_h\) and \(u_b>0\) implies \(V(b)\ge\delta_h\). Average these two bounds with weights \(s_h/n_h\) and \(1-s_h/n_h\) and use \(\delta_h+e_h=1/2\). For \(n_h=0\) the cost is zero. In particular, if the total cost in (10) over \(h\in F\) is \(o(M)\), then \(\Phi(w)\le2|A|+o(M)\) for arbitrary prime locations and masses.

[HeavyLowering.lean](HeavyLowering.lean) checks (4), (6), (7), (10) and the rational estimate (3) with Lean 4.30. [TripleInteraction.lean](TripleInteraction.lean) also checks (8). The written proof supplies the analytic limits and the LP argument.
