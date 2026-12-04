# Exterior prices from \(2199/4400\) with an arbitrary small core

**Theorem.** Let \(y=M^{o(1)}\), with \(0\le w_p\le1\) on primes \(p\le M\), and assume every nonzero price on \(p>y\) is at least \(2199/4400=1/2-1/4400\). Put \(X(v)=\sum_{p\le M}w_pv_p(v)\). For every interval \(I\) of \(M\) consecutive positive integers and every \(t_0\in[0,1]\) we have uniformly
\[
 \sum_{1\le v\le M}(t_0+X(v)-2)_+\le
 \sum_{v\in I}(t_0+X(v)-1)_++o(M).
 \tag{1}
\]
The prices may lie on both sides of \(1/2\), exterior primes may be placed arbitrarily, and prices on \(p\le y\) may be arbitrary. For the dual problem at \(|A|\asymp M\), this transfer rules out these price vectors as violations of the coefficient-two bound.

Write
\[
 \eta=1/4400,\quad a=1/2-\eta,\quad
 \sigma_0=99/500,\quad K_0=223/250,\quad L=127/50,\quad m_0=253/200.
\]
Use the [comparison for prices from \(1/2\) without a power cutoff](RootedMixedFull_RU.md) and [its growing-core version](SubpowerCore_RU.md). In particular, suppose \(b(v)\in[0,1]\) depends only on the profile \((v_p(v))_{p\le y}\) and \(\beta\) is its mean in the model of independent geometric valuations. The section on small profiles and admissible monomials gives the following fact. On a window of real length \(H\ge M^\theta\) for fixed \(\theta>0\), consider a polynomial of fixed degree in the exterior indicators with uniformly bounded coefficients and moduli \(d\le H\). Its average after multiplication by \(b\) equals \(\beta\) times its reciprocal mean, with error \(o(1)\), provided the exterior support has bounded reciprocal mass. We apply this on the canonical and shifted windows, also after division by an exterior prime \(q\), since this division preserves profile \(b\).

## Large weighted mass and normalization

The [Dickman argument for large mass](MassThreshold_RU.md) applies with \(t=m_0=1.265\). Its grid lower bound \(\rho(71/20)\ge3/250\) together with \(e^{m_0}<71/20\) gives
\[
 \frac1M\sum_{1\le v\le M}\min(X(v),2)
 \ge m_0-(1-3/250)m_0^2/6-o(1) > 1+3/2500-o(1)
\]
for \(\sum_{p\le M}w_p/p\ge m_0\). This proves (1) in this case: adding \(t_0\) only increases the canonical cap, the target cap at one is at most one, and counting multiples shows that the linear sum of target valuations dominates its canonical counterpart. Henceforth \(\sum w_p/p<m_0\).

Replace \(y\) by \(\max(y,\log M)\) to ensure \(y\to\infty\). Use first occurrences for exterior valuations. The canonical loss is at most \(M\sum_{p>y}1/(p(p-1))=o(M)\), and this replacement decreases the target penalty. Let \(P\) be the positive exterior support, \(Y_p=\mathbf1_{p\mid v}\) and \(W=\sum_{p\in P}w_pY_p\). Then \(K=\sum_{p\in P}1/p<m_0/a<L\).

To separate the core write \(T=t_0+\sum_{p\le y}w_pv_p(v)\) and \(t=\min(T,1)\). The target hinge equals \((T-1)_++(t+W-1)_+\) and the source hinge is at most \((T-1)_++(t+W-2)_+\). The common first term transfers by counting multiples and using the profile law on \(t\), since \((T-1)_+=T-t\). Round \(t\) on a fixed grid of mesh \(1/J\) at cost \(2M/J\), treat each grid value using its class indicator \(b\), then let \(J\) tend to infinity.

On a fixed class set \(d=1-t\). For \(d=0\), linear transfer of the exterior indicators suffices. Otherwise put \(u_p=\min(w_p/d,1)\), \(U=\sum_{p\in P}u_pY_p\) and \(R=\sum_{p\in P}(w_p-d)_+Y_p\). Then \(W=dU+R\), and \(R>0\) implies \(U\ge1\). Hence
\[
 (W-d)_+=R+d(U-1)_+,
 \qquad (W-1-d)_+\le R+d(U-2)_+.
 \tag{2}
\]
The common linear term \(bR\) transfers by the profile lemma. For \(d\le1-2\eta\) the normalized prices are all at least \(1/2\) and the earlier weighted comparison suffices. Assume \(1-2\eta<d\le1\), so \(u_p\in[a,1]\). It remains to compare \(b(U-2)_+\) with \(b(U-1)_+\).

## When the mass up to \(M^{1/4}\) reaches \(\sigma_0\)

Assume \(\sigma=\sum_{p\in P,\,p\le M^{1/4}}1/p\ge\sigma_0\). Replace \(u_p\) by \(u'_p=\max(u_p,1/2)\), preserving the support. Each price changes by at most \(\eta\), and
\[
 m'=\sum_{p\in P}u'_p/p\le (m_0+\eta L)/(1-2\eta)<1.267<3-\sqrt3.
 \tag{3}
\]
Indeed \(u'_p\le(w_p+\eta)/d\). Independently round \(u'_p\) to \(1/2,1\) preserving the mean. The rounded reciprocal mass has mean \(m'\) and variance \(\le\sum_{p>y}p^{-2}=o(1)\). By (3) the probability that it reaches \(3-\sqrt3\) is \(o(1)\). These outcomes cost \(o(1)\) in the averaged comparison since the normalized canonical hinge sum is at most \(K<L\).

For every other outcome the two-price proof yields a strict weighted margin. If there is no expensive additional label, baseline anchors with \(q\le M^{1/4}\) until accumulated mass \(\sigma_0\) give a margin \(\beta R_0(\sigma_0)M\) before division of the doubled hinge by two, where
\[
 R_0(s)=s^3/6-s^4/12-s^5/120.
\]
This is the early-anchor integral in that proof. The other anchors compare with error \(o(M)\). If an expensive additional label exists, then \(\sigma>3/5\) for large \(M\), and the corresponding margin is at least \(\beta [R_0(3/5)-(L-13/10)/56]M\). The exact check gives
\[
 \eta L<R_0(\sigma_0)/2<
 [R_0(3/5)-(L-13/10)/56]/2 .
\]
After division by two both cases retain a margin \(\beta R_0(\sigma_0)M/2-o(M)\). Averaging rounded outcomes preserves it because the target hinge is affine on the possible loads of a row and the source hinge is convex. Replacing \(u'\) by \(u\) does not increase the source hinge. The target loses at most \(\sum_{p\in P}(u'_p-u_p)Y_p\). By the profile lemma the weighted average of this sum is at most \(\beta\eta L+o(1)\), which the margin covers.

## When the mass up to \(M^{1/4}\) is small

Assume \(\sigma<\sigma_0\). Mertens' formula and the strict inequality \(\log2<347/500\) give
\[
 \sum_{p\in P,\,p\le\sqrt M}1/p \le \sigma+\log2+o(1)<K_0.
 \tag{4}
\]
Write \(e_p=(u_p-1/2-\eta)_+\) and \(u_p=1/2+z_p+e_p\), where \(-\eta\le z_p\le\eta\) and \(e_p>0\) implies \(z_p=\eta\). On a row with \(N\) active exterior labels write \(E=\sum_{p}e_pY_p\). Pointwise,
\[
\begin{aligned}
 (U-1)_+&\ge(1/2-3\eta)(N-2)_++E\mathbf1_{N\ge2},\
 (U-2)_+&\le(1/2+\eta)(N-4)_++
       4\eta\mathbf1_{N\ge4}
        +E\bigl(\mathbf1_{N\ge4}+r\mathbf1_{N=3}\bigr),
        \qquad r=(3/2-3\eta)^{-1}.
\end{aligned}
\tag{5}
\]
For the first line with \(N\ge3\) the sum of negative corrections is bounded below by \(-\eta N\), and \(N\le3(N-2)\). If \(N=2\) and \(E>0\), some correction \(z_p\) equals \(\eta\), so their sum is nonnegative. For the second line in the case \(N\ge4\) use \(\sum z_pY_p\le\eta N\). When \(N=3\) we have \(0\le E\le3/2-3\eta\), and \((E-1/2+3\eta)_+\le rE\) follows from the chord bound for a convex function. The cases \(N\le2\) on the source and \(N\le1\) on the target are immediate.

### Additional contributions \(E\)

For each \(q\) with \(e_q>0\) divide the multiples by \(q\) and put \(H=M/q\). Let \(N'\) count other labels and \(Z\) those among them up to \(\sqrt H\). Let \(s\) be their reciprocal mass, with \(s<K_0\) by (4). Compare the target proportion \(N'>0\) with the source \(\mathbf1_{N'\ge3}+r\mathbf1_{N'=2}\) after normalizing by \(H\), with filter \(b\). Initially restrict to \(q\le M^{1-\theta}\). On the source \(N'\le Z+1\) and \(\Pr(N'=2)\le \mathbb E Z\). As in the earlier two-price proof, for \(r=2/3\) two-term Bonferroni and the canonical quartic majorant give a gap of at least
\[
 \beta\,s(1-s-s^3/24)/3-o(1).
\]
After dropping quadruples impossible on the canonical interval, all monomials have modulus \(\le H\), so profile transfer applies. Increasing the coefficient from \(2/3\) to \(r\) costs at most \(\beta(r-2/3)s+o(1)\). Since \((1-K_0-K_0^3/24)/3>r-2/3\) this suffices. Sum over \(q\) with weight \(e_q H/M=e_q/q\). By Mertens' theorem the discarded large \(q>M^{1-\theta}\) cost \(O(\theta M)+o(M)\) on the source. After \(\theta\to0\) the additional terms of (5) compare with error \(o(M)\).

### Baseline terms and the comparison of edges with adjacent pairs

For each fixed \(q\) count only predecessors \(p<q\). In the quotient window of length \(H=M/q\) let \(T_q\) be the normalized weighted target count of quotients having at least two predecessors. Write \(S_{3,q},S_{4,q}\) for the normalized weighted canonical counts having at least three and at least four predecessors, respectively. Put \(P_q=\{p\in P:p<q,\ p\le H\}\). On the canonical side no predecessor lies outside \(P_q\); on the target they can be ignored. Each \(p\in P_q\) is at most \(\sqrt M\) because either \(q\le\sqrt M\) or \(H<\sqrt M\). Hence \(\sum_{p\in P_q}1/p<K_0\).

For \(S_{4,q}\) put \(C=\{p\in P_q:p\le H^{1/3}\}\) and \(A_C=\sum_{p<r\in C}1/(pr)\). The two smallest predecessors in every source quadruple belong to \(C\), since the product of three primes above \(H^{1/3}\) exceeds \(H\). Summing over these two and bounding the sums over the other two gives \(S_{4,q}\le\beta A_C K_0^2/2+o(1)\). On a target row containing \(Z_C\) labels from \(C\) use \(\mathbf1_{Z_C\ge2}\ge\binom{Z_C}2-2\binom{Z_C}3\). All triple moduli from \(C\) are admissible and their reciprocal mass is at most \(K_0 A_C/3\). We get
\[
 S_{4,q}\le \frac{K_0^2}{2(1-2K_0/3)} T_q+o(1).
 \tag{6}
\]

For \(S_{3,q}\) use the graph on \(P_q\) in which \(p<j\) are adjacent when \(pj^2\le H\). Put \(A_E=\sum_{\{p,j\}\text{ an edge}}1/(pj)\). The two smaller primes in each canonical triple \(p<j<k\) form an edge since \(pj^2\le pjk\le H\). Hence \(S_{3,q}\le\beta K_0 A_E+o(1)\).

Consider the graph induced by the labels present on a target row. If an edge is present, the smallest present label \(p_0\) is adjacent to the larger endpoint of every edge. To prove \(\mathbf1_{\text{an edge occurs}}\ge E_v-W_v\), where \(E_v\) counts edges and \(W_v\) counts unordered pairs of adjacent edges, choose a reference edge through \(p_0\). Pair every edge avoiding \(p_0\) with the edge joining its larger endpoint to \(p_0\), and every other edge through \(p_0\) with the reference edge. The pairs are distinct, so \(W_v\ge E_v-1\). The product of the three primes of an adjacent edge pair does not exceed \(H\): its largest prime \(s\) belongs to an edge \(rs\) satisfying \(rs^2\le H\) and the remaining prime is at most \(s\). The total reciprocal mass of adjacent pairs is at most \(K_0 A_E\). For each edge \(\{p,j\}\) sum the mass of possible third primes at each endpoint, bounded by \(2K_0\), and divide by two. Hence \(T_q\ge \beta(1-K_0)A_E-o(1)\), giving
\[
 S_{3,q}\le\frac{K_0}{1-K_0}T_q+o(1).
 \tag{7}
\]
The polynomial transfers in (6) and (7) have degree at most four. Restrict source polynomials to admissible moduli, since the others have no source multiples. Coefficients are uniformly bounded by the number of choices for a distinguished pair within the monomial. On each triple monomial the coefficient for adjacent pairs is at most three.

Expand the baseline target hinge \((N-2)_+\) in increasing order of the labels \(q\). Each \(q\) contributes the event of having two predecessors, counted by \(T_q\). Similarly \((N-4)_+\) expands into events \(S_{4,q}\), and the sum of \(S_{3,q}\) majorizes \(\mathbf1_{N\ge4}\le(N-3)_+\). Exact rational arithmetic gives
\[
 (1/2+\eta)\frac{K_0^2}{2(1-2K_0/3)}
 +4\eta\frac{K_0}{1-K_0}
 <1/2-3\eta.
\]
This covers the baseline terms of (5) by (6)–(7). As before, for fixed \(\theta>0\) restrict to \(q\le M^{1-\theta}\) and sum the uniform errors \(o(1)\) with weights \(1/q\). The remaining \(q\) have total normalized canonical cost \(O(\theta)+o(1)\). Sending \(\theta\) to zero proves the weighted transfer.

Summing (2) over core classes and then taking \(J\to\infty\) proves (1).

## Verification

`BelowHalf.lean` checks the numerical inequalities, the two principal local estimates of (5), the chord inequality and admissibility of the adjacent-edge moduli. `GrowingCore.lean` checks truncation and scaling in (2). `MassThreshold.lean` checks the rational Dickman bound at \(71/20\). The sieve results, Mertens' theorem, small-profile transfer and the sum decompositions are proved or referenced in the text. The comparison for all exterior prices in \([0,1]\) remains open.
