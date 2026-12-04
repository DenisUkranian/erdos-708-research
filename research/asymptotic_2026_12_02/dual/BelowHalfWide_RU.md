# Exterior prices from \(511/1026\) with an arbitrary small core

**Theorem.** Let \(y=M^{o(1)}\), with \(0\le w_p\le1\) on primes \(p\le M\), and assume every nonzero price on \(p>y\) is at least \(511/1026=1/2-1/513\). Put \(X(v)=\sum_{p\le M}w_pv_p(v)\). For every interval \(I\) of \(M\) consecutive positive integers and every \(t_0\in[0,1]\) we have uniformly
\[
 \sum_{1\le v\le M}(t_0+X(v)-2)_+\le
 \sum_{v\in I}(t_0+X(v)-1)_++o(M).
 \tag{1}
\]
The prices may lie on both sides of \(1/2\), exterior primes may be placed arbitrarily, and prices on \(p\le y\) may be arbitrary. For the dual problem at \(|A|\asymp M\), this transfer rules out these price vectors as violations of the coefficient-two bound.

Write
\[
 \eta=1/513,\quad a=1/2-\eta,\quad
 \sigma_0=43/100,\quad K_0=281/250,\quad L=127/50,\quad m_0=1263/1000.
\]
Use the [comparison for prices from \(1/2\) without a power cutoff](RootedMixedFull_RU.md) and [its growing-core version](SubpowerCore_RU.md). In particular, suppose \(b(v)\in[0,1]\) depends only on the profile \((v_p(v))_{p\le y}\) and \(\beta\) is its mean in the model of independent geometric valuations. The section on small profiles and admissible monomials gives the following fact. On a window of real length \(H\ge M^\theta\) for fixed \(\theta>0\), consider a polynomial of fixed degree in the exterior indicators with uniformly bounded coefficients and moduli \(d\le H\). Its average after multiplication by \(b\) equals \(\beta\) times its reciprocal mean, with error \(o(1)\), provided the exterior support has bounded reciprocal mass. We apply this on the canonical and shifted windows, also after division by an exterior prime \(q\), since this division preserves profile \(b\).

## Large weighted mass and normalization

The [Dickman argument for large mass](MassThreshold_RU.md) applies with \(t=m_0=1.263\). Its grid lower bound \(\rho(71/20)\ge3/250\) together with \(e^{m_0}<71/20\) gives
\[
 \frac1M\sum_{1\le v\le M}\min(X(v),2)
 \ge m_0-(1-3/250)m_0^2/6-o(1) > 1+1/4000-o(1)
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
 m'=\sum_{p\in P}u'_p/p\le m_0/(1-2\eta)<1.267945<3-\sqrt3.
 \tag{3}
\]
Indeed for \(d\ge1-2\eta\) both \(u_p\) and \(1/2\) are at most \(w_p/(1-2\eta)\). Round \(u'_p\) independently to \(1/2,1\) with its mean preserved. The reciprocal weighted mass of the rounded vector has mean \(m'\) and variance \(\le\sum_{p>y}p^{-2}=o(1)\). By (3) it reaches \(3-\sqrt3\) with probability \(o(1)\). These outcomes contribute \(o(1)\) to the average comparison since the normalized canonical hinge sum is at most \(K<L\).

For every other outcome the two-price proof yields a strict weighted margin. If there is no expensive additional label, baseline anchors with \(q\le M^{1/4}\) until accumulated mass \(\sigma_0\) give a margin \(\beta R_0(\sigma_0)M\) before division of the doubled hinge by two, where
\[
 R_0(s)=s^3/6-s^4/12-s^5/120.
\]
This is exactly the early-anchor integral from that proof. All other anchors compare with error \(o(M)\). If an expensive additional label exists, its local mass \(s\) exceeds \(13/10\) and \(\sigma>3/5\) for large \(M\). On \(13/10<s\le3/2\) its individual cost is at most \(1/160\) by the bound \(1/G_0(s)-\max(F_4,F_2,F_L)<1/160\) checked on one hundred cells with the previous functions. If all expensive labels lie in this interval, the total additional cost is at most \(\beta(L-13/10)M/160\). Apply the early margin \(\beta R_0(3/5)M\) using \(\sigma>3/5\). If an expensive label has \(s>3/2\), Mertens' estimate gives \(\sigma>3/2-\log2-o(1)>4/5\) and the weighted reciprocal mass identity bounds the mass of unit labels by \(L-3/2\). The original coarse grid bounds the cost by \(\beta(L-3/2)M/56\) and the early margin becomes \(\beta R_0(4/5)M\). The early margin formula remains valid up to \(4/5\) because all anchors counted satisfy \(q\le M^{1/4}\) and their pointwise margin as a function of \(s\) has the same bound.

The verified inequalities are
\[
 \eta L<R_0(\sigma_0)/2<
 \min\left\{[R_0(3/5)-(L-13/10)/160]/2,
              [R_0(4/5)-(L-3/2)/56]/2\right\}.
\]
After division by two all cases retain a margin \(\beta R_0(\sigma_0)M/2-o(M)\). Averaging the rounded vectors preserves it because the target hinge is affine on the possible loads in each row and the source hinge is convex. Replacing \(u'\) by \(u\) cannot increase the source hinge. The target loses at most \(\sum_{p\in P}(u'_p-u_p)Y_p\), whose weighted average is at most \(\beta\eta L+o(1)\) by the profile lemma. The margin covers this loss.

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

For each \(q\) with \(e_q>0\) divide multiples by \(q\) and put \(H=M/q\). Let \(N'\) count the other labels and \(Z\) those among them up to \(\sqrt H\). Let \(s\) be the reciprocal mass of the latter, with \(s<K_0\) by (4). Compare the target proportion \(N'>0\) with the canonical \(\mathbf1_{N'\ge3}+r\mathbf1_{N'=2}\) normalized by \(H\) and weighted by \(b\). For now take \(q\le M^{1-\theta}\). On the source \(N'\le Z+1\) and \(\Pr(N'=2)\le \mathbb E Z\). For \(s\le19/20\) use Bonferroni and the canonical quartic majorant. At \(r=2/3\) the gap is at least
\[
 \beta\,s(1-s-s^3/24)/3-o(1).
\]
Increasing the coefficient from \(2/3\) to \(r\) costs at most \(\beta(r-2/3)s+o(1)\). Since \((1-19/20-(19/20)^3/24)/3>r-2/3\) the gap covers the cost.

For \(19/20\le s\le K_0<1.13\) use the previous Selberg square and the canonical polynomials \(F_4,F_2,F_L\) for coefficient \(2/3\). The geometric lower-bound parameters \(G_0(s)\) apply throughout because \(s\ge19/20>\log2\). The refined check on 360 cells gives
\[
 \max(F_4(s),F_2(s),F_L(s))-1/G_0(s)>7/2000 .
\]
The margin multiplied by \(\beta\) covers the additional cost \(\beta(r-2/3)s+o(1)\) since \((r-2/3)K_0<7/2000\). The growing-core proof gives the profile versions of the square and polynomial estimates. Sum over \(q\) with weight \(e_q H/M=e_q/q\). By Mertens' theorem the discarded large \(q>M^{1-\theta}\) cost \(O(\theta M)+o(M)\) on the source. After \(\theta\to0\) the additional terms of (5) compare with error \(o(M)\).

### Baseline terms and the comparison of edges with adjacent pairs

For each fixed \(q\) count only predecessors \(p<q\). In the quotient window of length \(H=M/q\) let \(T_q\) be the normalized weighted target count of quotients having at least two predecessors. Write \(S_{3,q},S_{4,q}\) for the normalized weighted canonical counts having at least three and at least four predecessors, respectively. Put \(P_q=\{p\in P:p<q,\ p\le H\}\). On the canonical side no predecessor lies outside \(P_q\); on the target they can be ignored. Each \(p\in P_q\) is at most \(\sqrt M\) because either \(q\le\sqrt M\) or \(H<\sqrt M\). Hence \(\sum_{p\in P_q}1/p<K_0\).

For \(S_{4,q}\) take \(C=\{p\in P_q:p\le H^{1/3}\}\) and \(A_C=\sum_{p<r\in C}1/(pr)\). The set \(C\) lies below \(M^{1/4}\): when \(q\le M^{1/4}\) this follows from the ordering, and otherwise \(H^{1/3}<M^{1/4}\). Its reciprocal mass is thus at most \(\sigma_0\). In each canonical quadruple of predecessors the two smallest belong to \(C\), since three primes above \(H^{1/3}\) would already exceed \(H\) in product. Summing over these two and bounding the sums over the remaining two gives \(S_{4,q}\le\beta A_C K_0^2/2+o(1)\). On a target row with \(Z_C\) labels from \(C\) use \(\mathbf1_{Z_C\ge2}\ge\binom{Z_C}2-2\binom{Z_C}3\). All triple moduli from \(C\) are admissible and their reciprocal mass is at most \(\sigma_0A_C/3\). This gives
\[
 T_q\ge\beta(1-2\sigma_0/3)A_C-o(1),\qquad
 S_{4,q}\le \frac{K_0^2}{2(1-2\sigma_0/3)}T_q+o(1).
 \tag{6}
\]

For \(S_{3,q}\) set \(D=P_q\setminus C\) and join \(p\in C\) to \(j\in D\) when \(pj^2\le H\). Put \(A_E=\sum_{pj\text{ an edge}}1/(pj)\). Charge each canonical triple containing at least two primes in \(C\) to such a pair. Every other canonical triple contains exactly one prime \(p\in C\) because three primes from \(D\) are impossible. That prime and the smaller of the two primes from \(D\) form an edge. Thus \(S_{3,q}\le\beta K_0(A_C+A_E)+o(1)\).

On a target row use the bipartite graph of present labels. If an edge occurs, the smallest present label \(p_0\) from \(C\) is joined to every edge endpoint in \(D\). Choose a reference edge through \(p_0\). Pair every edge avoiding \(p_0\) with the edge joining its endpoint in \(D\) to \(p_0\). Pair each other edge through \(p_0\) with the reference edge. These pairs are distinct, so the number of adjacent pairs \(W_v\) is at least the number of edges \(E_v\) minus one. Thus \(\mathbf1_{\text{an edge occurs}}\ge E_v-W_v\). For each adjacent pair the product of its three primes is at most \(H\): the largest prime \(s\) belongs to an edge \(rs\) with \(rs^2\le H\), and the remaining prime is at most \(s\). The total reciprocal mass of adjacent pairs is at most \(K_0 A_E/2\). An edge endpoint in \(C\) can be extended by a prime in \(D\), and an endpoint in \(D\) by one in \(C\); the total mass of the two lists is at most \(K_0\). Dividing by two removes double counting. Hence \(T_q\ge \beta(1-K_0/2)A_E-o(1)\). Combining this with (6) gives
\[
 S_{3,q}\le K_0\left(\frac1{1-2\sigma_0/3}+\frac1{1-K_0/2}\right)T_q+o(1).
 \tag{7}
\]
The polynomial transfers in (6) and (7) have degree at most four. Restrict canonical polynomials to admissible moduli because no other multiples occur. The number of possible distinguished pairs within a monomial bounds its coefficient. On a triple monomial the coefficient of adjacent pairs is at most three.

Expand the baseline target hinge \((N-2)_+\) in increasing order of the labels \(q\). Each \(q\) contributes the event of having two predecessors, counted by \(T_q\). Similarly \((N-4)_+\) expands into events \(S_{4,q}\), and the sum of \(S_{3,q}\) majorizes \(\mathbf1_{N\ge4}\le(N-3)_+\). Exact rational arithmetic gives
\[
 (1/2+\eta)\frac{K_0^2}{2(1-2\sigma_0/3)}
 +4\eta K_0\left(\frac1{1-2\sigma_0/3}+\frac1{1-K_0/2}\right)
 <1/2-3\eta.
\]
This covers the baseline terms of (5) by (6)–(7). As before, for fixed \(\theta>0\) restrict to \(q\le M^{1-\theta}\) and sum the uniform errors \(o(1)\) with weights \(1/q\). The remaining \(q\) have total normalized canonical cost \(O(\theta)+o(1)\). Sending \(\theta\) to zero proves the weighted transfer.

Summing (2) over core classes and then taking \(J\to\infty\) proves (1).

## Verification

`BelowHalfWide.lean` checks the numerical inequalities, two extra grids for the Selberg estimates, both principal local bounds in (5), the chord bound, and admissibility of moduli of adjacent edges. `GrowingCore.lean` checks truncation and scaling in (2). `MassThreshold.lean` verifies the rational Dickman bound at \(71/20\). The sieve estimates, Mertens' theorem, small-profile transfers and sum decompositions are proved or referenced in the written argument. The comparison for all exterior prices in \([0,1]\) remains open.
