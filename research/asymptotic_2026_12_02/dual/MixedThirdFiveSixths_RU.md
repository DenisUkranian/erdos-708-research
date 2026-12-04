# Mixed prices at one third and between five sixths and one

**Theorem.** Let \(y=y(M)\to\infty\), let \(P\subseteq[y,M]\) be a set of primes, and suppose for each \(p\in P\) its price \(w_p\) is either \(1/3\) or belongs to \([5/6,1]\). Put \(X(v)=\sum_{p\in P}w_pv_p(v)\). Then on every interval \(I\) of \(M\) consecutive positive integers, uniformly,
\[
 \sum_{v=1}^M(X(v)-2)_+\le\sum_{v\in I}(X(v)-1)_++o(M).
 \tag{1}
\]
These mixed dual prices cannot witness failure of coefficient two for \(|A|\asymp M\). The heavy prices may vary independently in the stated interval.

Replacing exterior valuations by indicators costs the source \(o(M)\) because the loss is at most \(M\sum_{p\ge y}1/[p(p-1)]\). Restoring target valuations increases its hinge, so count distinct labels. Write \(m=\sum_{p\in P}w_p/p\). If \(m\ge1263/1000\) the [canonical cap bound for large mass](MassThreshold_RU.md) gives \(\mathbb E_{[1,M]}\min(X,2)\ge1+1/4000-o(1)\) already for indicators. Their linear sums differ by \(o(M)\) between windows and the target cap at one is at most one, proving (1). Otherwise \(m<1263/1000\). Put \(L=3789/1000\), so \(\sum_{p\in P}1/p<L\).

## Tripled prices and base transfer

Call labels of prices \(w_q\ge5/6\) expensive and set \(e_q=3w_q-1\in[3/2,2]\) for each. Three times the load of a row of distinct labels is \(N+\sum_{q\mid v,\ q\text{ expensive}}e_q\), where \(N\) counts the labels present. The [spare-prime method](https://github.com/DenisUkranian/erdos-708-research/blob/main/research/uniform_three_2026_11_26/TWO_SPARES.md) compares the base hinges \((N-6)_+\) on the source and \((N-3)_+\) on the target.

For an explicit form valid for arbitrary \(y\to\infty\), order labels by prime size. At an anchor \(q\) on the row, the source base term requires six earlier primes and the target three. Choose the three smallest earlier source labels \(p_1<p_2<p_3\) and put \(r=p_3\) and \(d=qp_1p_2p_3\). From the quotient by \(d\) remove its full \(r\)-smooth part \(v\), leaving a composite with prime factors \(>r\). For fixed \(d,v\) compare such composites up to \(H'=M/(dv)\) with all \(r\)-rough integers on the target quotient window of length \(H'\). The error \(o(H'/\log r)\) is uniform in \(H'\ge r^2\) and \(r\to\infty\), as in the [half- and unit-price comparison](RootedMixedFull_RU.md): for bounded \(\log H'/\log r\) use Buchstab and the lower linear sieve, and otherwise the fundamental lemma. For fixed \(q\) target classes are disjoint by recovery of the first three labels and the smooth part. The full sum of \(1/v\) over smooth parts is \(\ll\log r\) by Mertens, while the sum of \(1/d\) over quadruples is \(\le L^4/24\). The total error is \(o(M)\).

## The additional contribution

Write \(K\) for the number of expensive labels on the row and \(E=\sum e_q\) for the extra weight. The additional target term \((N+E-3)_+-(N-3)_+\) is at least the sum over expensive \(q\) of
\[
 g_{e_q}(N-1),\qquad g_e(0)=0,\qquad g_e(1)=e-1,\qquad g_e(j)=e\  (j\ge2).
 \tag{2}
\]
For \(N\ge3\) the target increment is \(E\). For \(N=2\) and \(K\ge1\) it is \((E-1)_+\ge E-K\). For \(N\le1\) the required sum vanishes.

The following upper bound allocates the additional source contribution \((N+E-6)_+-(N-6)_+\) among expensive \(q\):
\[
 f_{e_q}(N,K)=\left(e_q-\frac{(6-N)_+}{K}\right)_+.
 \tag{3}
\]
The increment vanishes for \(K=0\). For \(K\ge1\) it is \((E-(6-N)_+)_+\), and the positive part of a sum is at most the sum of its positive parts.

Fix an expensive label \(q\), divide its multiples by \(q\) and obtain windows of length \(H=M/q\). Let \(Z\) count other labels up to \(\sqrt H\), let \(s\) be their reciprocal mass and let \(J\) count expensive ones among the labels present in this group. On the canonical window let \(Y\in\{0,1\}\) count other labels above \(\sqrt H\) and \(V\le Y\) the expensive ones among those present. Then (3) has \(N=Z+Y+1\) and \(K=1+J+V\). Write \(C=Y+\frac32(J+V)\). A positive source contribution of \(q\) requires at least two other labels, hence \(H\ge y^2\). Otherwise nonnegativity of the target suffices. On both windows,
\[
 \mathbb E Z=s+o(1),\qquad \mathbb E\binom Z2=s^2/2+o(1)
 \tag{4}
\]
uniformly, because small pair products are at most \(H\), the error \(O(\pi(\sqrt H)^2/H)\) vanishes, and the diagonal mass is \(\sum_{p\ge y}p^{-2}=o(1)\). On the source, \(\mathbb E\binom Z3\le s^3/6\) by counting multiples. Set \(B=6932/10000\). For \(b_Y=\sum_{\sqrt H<p\le H,\ p\in P\setminus\{q\}}1/p\) we have \(\mathbb E Y=b_Y+o(1)\) since a canonical quotient can contain at most one such label and floor errors total \(O(\pi(H)/H)\). Mertens gives \(b_Y\le\log 2+o(1)\le B+o(1)\). Also,
\[
 \mathbb E C\le L-s+o(1),\qquad
 \mathbb E(ZY)\le s\min(B,L-s)+o(1).
 \tag{5}
\]
The first estimate follows from \(\mathbb E(Z+C)\le3m\) by summing prices, since each expensive price on the tripled scale is at least \(1+3/2\). Consequently \(b_Y=\mathbb E Y+o(1)\le L-s+o(1)\). For the second use \(\mathbb E(ZY)\le s b_Y\) in the pair count, allowing incompatible pairs in the upper bound.

## Endpoints of the expensive-price interval

At fixed \(N,K\), \(e\mapsto f_e(N,K)\) is convex. For fixed \(j\), \(e\mapsto g_e(j)\) is affine throughout \([3/2,2]\). It suffices to compare means at \(e=3/2\) and \(e=2\) on the same two windows. The expensive label set and the constraint \(C\) still depend on the actual prices.

Let \(z=Z,\ n=z+Y+1,\ k=1+J+V\) and \(B_j=\binom zj\). The local majorants for \(f_{3/2}(n,k)\) are
\[
 \frac{B_2+zY}{2},\quad
 \frac{z+B_3+zY}{4},\quad
 \frac z3+\frac{zY}6,\quad
 \frac z{15}+\frac{B_2}6+\frac C{15}+\frac{zY}6,\quad
 \frac{3B_2}{20}+\frac{23C}{180}+\frac{17zY}{144}.
 \tag{6}
\]
For \(f_2(n,k)\) use
\[
 z-\frac{B_2}2+\frac{3B_3}{10},
 \qquad
 \frac{B_2}5+\frac{4C}{15}+\frac{2zY}{15}.
 \tag{7}
\]
The target minorants are
\[
\begin{split}
 g_{3/2}(z)&\ge \max\{z/2-B_2/10,\ -1/6+2z/3-B_2/6\},\\
 g_2(z)&\ge \max\{z-B_2/3,\ 4z/5-B_2/5\}.
\end{split}
\tag{8}
\]

Lean checks all cases \(0\le z\le7\), \(Y\in\{0,1\}\), \(0\le J\le z\) and \(0\le V\le Y\). Outside the table the right sides in (6) are at least \(3/2\) by the term with \(z\), \(B_2\) or \(B_3\), and the second polynomial in (7) is at least two by \(B_2/5\). The first polynomial in (7) is at least two at \(z\ge7\) and increases by \(1-z/2+3\binom z2/10>0\). In (8) all four quadratic right sides decrease past \(z\ge7\) while their left sides are constant there.

For \(e=3/2\) and \(s\le2/5\) use the first majorant in (6) and first minorant in (8). By (4) and (5) the normalized target margin is at least
\[
 s\big((1-B)/2-3s/10\big)-o(1)\ge-o(1).
\]
Similarly, for \(e=2\) and \(s\le8/5\) the first polynomials in (7) and (8) give margin at least \(s^2(1/12-s/20)-o(1)\ge-o(1)\).

For the other \(s\) substitute means \(z=s,\ B_2=s^2/2\) up to \(o(1)\) in (6)–(8) and the upper bounds \(B_3\le s^3/6\), \(C\le L-s\), \(zY\le s\min(B,L-s)\) on the corresponding means. Use the last four majorants in (6) and the second in (7), whose coefficients are nonnegative. Thus for \(Q(s)=s\min(B,L-s)\) the required check is
\[
\begin{split}
 \max\{s/2-s^2/20,\ -1/6+2s/3-s^2/12\}
 &> \min\left\{
  s/4+s^3/24+Q/4,\ s/3+Q/6,\right.\\
 &\quad\left. s/15+s^2/12+(L-s)/15+Q/6,\
  3s^2/40+23(L-s)/180+17Q/144 \right\}
 \quad (2/5\le s\le L),\\
 \max\{s-s^2/6,\ 4s/5-s^2/10\}
 &>s^2/10+4(L-s)/15+2Q/15
 \quad (8/5\le s\le L).
\end{split}
\tag{9}
\]
MixedThirdFiveSixths.lean certifies (9) on a finite rational grid. On each cell \([a,b]\) use \(a\) in the linear target terms, use \(b\) for the powers \(s^2,s^3\), use \(L-a\) for \(L-s\) and the upper bound \(b\min(B,L-a)\) for \(Q\). The minimum margins after these substitutions are at least \(1/5000\) and \(1/20\). An independent rational calculation gives the respective minima \(124379/500000000\) and \(28553/375000\).

Each additional label thus satisfies the comparison with error \(o(H)\) on its quotient window. The weighted sum of errors is \(o(M)\) since \(H\ge y^2\) for nonzero source contributions and \(\sum_{q\in P}1/q<L\). Equations (2), (3) and the base transfer give (1).

MixedThirdFiveSixths.lean checks the finite local inequalities, each grid row, the two small-mass regions and the strict logarithmic bound \(B>\log 2\) using an exponential polynomial. Counting multiples, Mertens' theorem and the uniform lower linear sieve are used in the written argument. The general question for simultaneous arbitrary weights in \((0,1/2)\) and \((1/2,1)\) remains open here.

## Stability for light prices in a narrow band

The same comparison (1) holds for arbitrary light prices in
\[
 [1/3,1/3+1/75000]
\]
together with heavy prices in \([5/6,1]\). Set \(\varepsilon=1/25000\). On the tripled scale retain the actual light prices in the base load \(B_0(v)\) and set the heavy base price equal to one. Then
\[
 N\le B_0(v)\le N+\varepsilon(N-K).
\]
The target still satisfies (2): for fixed \(E\ge0\) the function \(x\mapsto(x+E)_+-x_+\) is nondecreasing and \(B_0\ge N\). In the source (3) replace \((6-N)_+\) by \((6-B_0)_+\). The new majorants exceed the old by at most \(4\varepsilon\). They agree at \(N\ge6\) and otherwise \(N\le5\) and \(N-K\le4\) while the positive part is 1-Lipschitz. The endpoint argument for \(e\in[3/2,2]\) still works because the right side remains convex in \(e\) and the lower target bounds are affine.

Moments (4) and (5) persist since actual light prices are at least \(1/3\) and heavy prices at least \(5/6\). On the grid ranges subtract \(4\varepsilon<1/5000\) from the margin (9). For small mass, refine the two pointwise inequalities separately. At \(z=0,1\) their original right sides remain upper bounds after perturbation, as verified in MixedThirdBand.lean by exact enumeration of \(Y,J,V\) and both endpoints \(e\). At \(z\ge2\) add \(4\varepsilon\binom z2\) to the original upper bounds since \(\binom z2\ge1\). Both small-mass margins decrease by at most \(2\varepsilon s^2+o(1)\). They remain nonnegative because
\[
 (3/10+2\varepsilon)(2/5)<(1-B)/2,\qquad
 (8/5)/20+2\varepsilon<1/12.
\]
Lean also checks these comparisons.

In the base transfer all original base prices are at most \((1+\varepsilon)/3<1/2\) and positive ones are at least \(1/3\). In telescoping over increasing labels the increment for \(q\) integrates the indicator that preceding load exceeds \(1-z\) on the target or \(2-z\) on the source, where \(0<z<w_q^{\text{base}}\). Delete the two largest preceding labels from a source row. They cost at most one in total, so an earlier prefix still crosses \(1-z\). Its shortest crossing prefix leaves two labels after its largest prime and contains at most three labels, since \(1-z<1\) and each costs at least \(1/3\). Split the quotient into its smooth part and rough composite as before. Now \(d\) contains \(q\) and at most three preceding labels, keeping the full reciprocal sum over \(d\) bounded. The estimates are uniform in \(z\) and its integration range of length at most one preserves \(o(M)\). This proves the corollary.
