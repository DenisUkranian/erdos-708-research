# Ordered hinge comparison for prices from 18/25 to one

**Theorem.** Let $M\to\infty$, $y=M^{o(1)}$ and $0\le w_p\le1$. Suppose each nonzero price at $p>y$ satisfies $w_p\in[18/25,1]$. Allow arbitrary prices on $p\le y$. For any interval $I$ of $M$ positive integers and any $0\le t_0\le1$ put $X(n)=\sum_{p\le M}w_p v_p(n)$. Uniformly in the shift and prices,
$$
\sum_{n=1}^{M}(t_0+X(n)-2)_+
\le\sum_{b\in I}(t_0+X(b)-1)_+ +o(M).
\tag{1}
$$
The total reciprocal mass of the support is unrestricted. For $t_0=0$, $n=|A|\ge\rho M$ and fixed $\rho>0$, the dual objective of every such price system is at most $2n+o(n)$. For optimal vectors with arbitrary prices this conclusion remains open here.

The exact rational comparisons are checked in `MassConstants.lean`. The file `OrderedTwoThirds.lean` checks pointwise comparisons for local increments, including prices from $2/3$, and their telescoping sum. We give the arithmetic transfer and the application of Mertens' theorem below.

## 1. Arithmetic moments and large mean price

After replacing $y$ by $\max(y,\log M)$ the exterior set $P=\{p>y:w_p>0\}$ satisfies $\max_{p\in P}1/p=o(1)$. Set $a=18/25$, $e=1-a$, $\delta=3-4a$ and $\kappa=\delta/e$. First consider exterior prices without a small-prime core. Write $r_p=1/p$, $x_p=\log p/\log M$ and $W(B)=\sum_{p\in B}w_p$. A monomial $y_E(B)=1_{E\subseteq B}$ is admissible if $x(E)=\sum_{p\in E}x_p\le1$. Its reciprocal moment is $\mathcal R(y_E)=\prod_{p\in E}r_p$. Set $m=\sum_{p\in P}w_pr_p$ and $u=3-\sqrt3$.

Suppose $m\ge u$. Add primes successively to $P'\subseteq P$ until first reaching mass $m'\ge u$. Thus $m'\le u+\max r_p$. Independently thin labels $p\in P'$ with probabilities $w_p$ on a fixed mask $B$. The number retained $N$ has mean $\sum_{p\in P'\cap B}w_p\le W(B)$. Concavity of the cap and the integer inequality $\min(N,2)\ge N-\binom N2/3$ give
$$
\min(W(B),2)\ge
\sum_{p\in P'}w_p y_p(B)-\frac13\sum_{p<q,\ p,q\in P'}w_pw_qy_{pq}(B).
$$
Single-prime counting with absolute error $\pi(M)/M=o(1)$ and the pair-moment bound $1/(pq)$ give mean at least $m'-(m')^2/6-o(1)=1-o(1)$ on the right. Since the target satisfies $\min(X+t_0,1)\le1$ and its total linear valuation dominates the source by the multiple counts, this proves (1) for large initial exterior mass even with a core and all powers.

When threshold $u$ is crossed only after normalizing the small profile, use the same argument with polynomials. Take $H=W-1$ and $V=W$ minus the polynomial minorant for $\min(W,2)$, dropping inadmissible pairs. On admissible masks $V\ge(W-2)_+$, on all masks $H\le(W-1)_+$, and $\mathcal R(V-H)\le1-m'+(m')^2/6=o(1)$ holds.

## 2. Corrections to the three-prime polynomial

Assume $m<u$. Order primes increasingly. At the current label $q$ of price $w=w_q$ define
$$
C=\{p<q:2x_p+x_q\le1\},\qquad
D=\{p<q:x_p+x_q\le1<2x_p+x_q\}.
$$
An admissible mask containing $q$ has at most one predecessor from $D$. For each predecessor $p$ put $e_p=1-w_p\in[0,e]$. Write
$$
k_{pj}=w-e_p-e_j,\qquad
c_{pj}=\frac13\bigl(\tfrac32(e_p+e_j)-w\bigr)_+,\qquad
d_{pjh}=2(e_p+e_j+e_h-w)_+.
$$
All $k_{pj}$ are nonnegative since $a>2/3$. The upper source increment polynomial sums $k_{pj}y_{qpj}$ and $d_{pjh}y_{qpjh}$ over admissible predecessor sets. The lower target increment polynomial is
$$
y_q\left(\sum_{p\in C}(w-e_p)y_p-\sum_{p<j,\ p,j\in C}(k_{pj}+c_{pj})y_{pj}\right).
$$
With at most one predecessor the threshold-two source hinge increment is zero. With two it is $k_{pj}$ because the previous sum is at most two and the new three-label sum exceeds two. With three, the sum of the three pair coefficients and the cubic predecessor correction is $3w-2E+2(E-w)_+\ge w$, where $E$ sums their three deficits. All further terms are nonnegative and the increment is at most $w$.

On the target the polynomial gives the exact increment with zero or one cheap predecessor if other predecessors are ignored. Including others can only increase the increment by convexity. With two cheap predecessors the polynomial is $w-c_{pj}\le w$ and the true increment is $w$. With three it is $E-\sum c_{pj}\le w$ since $\sum c_{pj}\ge(E-w)_+$. Once three labels are present, adding another cannot increase the polynomial: for each of the three prior $j$,
$$
3(k_{pj}+c_{pj})\ge 2w-\tfrac32(e_p+e_j)\ge w-e_p
$$
by $e_p,e_j\le w/2$. Every additional subtracted coefficient is nonnegative. This proves both pointwise comparisons. Telescoping gives an upper polynomial $V$ for threshold two on admissible masks, and a lower polynomial $H$ for threshold one on all masks.

## 3. Mean difference of the polynomials

For label $q$ write
$$
b=\sum_C r_p,\quad T=\sum_{C\cup D} r_p,\quad
d_C=\sum_C e_pr_p,\quad d_D=\sum_D e_pr_p,\quad m_q=T-d_C-d_D,
\qquad \kappa_q=(3e-w)_+/e.
$$
Before the corrections, the difference of the reciprocal moments divided by $r_q$ is at most
$$
F=(T-1)(w b-d_C)-b(d_C+d_D).
$$
Each admissible predecessor pair contains a label in $C$. The doubly counted pairs within $C$ and the pairs from $C\times D$ can be bounded by summing over the rectangle $C\times(C\cup D)$ including its diagonal. Subtracting the single-label contribution $\sum_C(w-e_p)r_p$ gives the formula.

Each of the three labels in a triple correction satisfies $(e_p+e_j+e_h-w)_+\le\kappa_q e_p$ since $w-2e\ge0$ and $0\le e_p\le e$. If there is an expensive label charge it the entire correction. With three cheap labels average over the three. The source adds at most $\kappa_q b^2(d_D+d_C/3)$. The target correction consists of $c_{pj}\le\kappa_q(e_p+e_j)/6$, by convexity of $(\tfrac32 s-w)_+$ on $s\in[0,2e]$ and its value zero at $s=0$. It adds at most $\kappa_q b d_C/6$ to the difference. Thus at $b>0$ the upper estimate $F'$ for the difference in units of $r_q$ satisfies
$$
F'/b\le
(T-1)(w-d_C/b)-d_C-d_D
+\kappa_q b(d_D+d_C/3)+\kappa_q d_C/6.
\tag{2}
$$
At $b=0$ both local terms vanish.

Let $U=317/250>u$, $K=U/a$ and $h=e/\kappa=49/75$. Then $b\le T\le K$. For $T\le1$ the right side of (2) is nonpositive by $w\ge a>e$, $b\le1$ and $\kappa(1+1/6)\le1$.

For $T>1$ the right side of (2) equals
$$
w(m_q-1)
+[\kappa_q b-(1-w)]d_D
+\left[\kappa_q(b/3+1/6)-(1-w)-(T-1)/b\right]d_C.
$$
The last bracket is nonpositive. For $w\ge3e$ this follows directly from $\kappa_q=0$. For $a\le w\le3e$ it is affine in $w$, so check the endpoints. Its sign at $w=3e$ has been established. For $w=a$ and $b\le11/10$ use $\kappa((11/10)/3+1/6)<e$. For $b>11/10$ we have $(T-1)/b>(1/10)/K$ and $\kappa(K/3+1/6)<e+(1/10)/K$.

The same endpoint argument for the expensive part gives
$$
[\kappa_q b-(1-w)]_+\le[\kappa b-e]_+ .
$$
Also $d_D\le e(T-b)$. Arithmetic-geometric mean gives
$$
[\kappa b-e]_+ d_D
\le \frac{\delta}{4}(T-h)_+^2.
$$
Thus for $T>1$,
$$
 F'\le b\left[w(m_q-1)+\frac{\delta}{4}(T-h)^2\right].
\tag{3}
$$

## 4. Positive cost and negative margin

Put $z=\sum_{p<q}w_pr_p$. The step in $z$ for the next $q$ is $\Delta z=w r_q$, giving $b\le z/a$ and $T\le z/a$. By (3) and nonpositivity for $T\le1$ the total positive contribution is at most
$$
 \frac1a\int_1^U z(z-1)\,dz
 +\frac{\delta}{4a^4}\int_{ah}^U z(z-ah)^2\,dz+o(1)
 <0.079+o(1).
$$
Riemann summation is uniform since the integrands are fixed on a compact interval and the maximum step is $o(1)$.

If some $F'$ is positive, (3) gives $m_q>1-\eta$, where $\eta=\delta(K-h)^2/(4a)$. Its compatible predecessors cost at most $1/2$. By Mertens their weighted mass with $1/3<x_p\le1/2$ is at most $\log(3/2)+o(1)$. Thus labels of cost at most $1/3$ have weighted mass greater than $L=543/1000$ by a fixed margin. Lean checks the exact rational comparison $1-\eta-811/2000>L$ and the upper bound $\log(3/2)<811/2000$ from the first six exponential-series terms.

For the first $L$ units of mass along $z$, all predecessors are cheap and $b=T$, $d_C=T-z$, $d_D=0$ and $T\le L/a+o(1)<1$. Their contribution is absent from the positive cost. For the original $F$,
$$
-F/w=T(1-T)+(2T-1)(T-z)/w.
$$
Replacing $1/w$ by one gives $z(1-z)+(T-z)^2$. For $T\ge1/2$ the actual expression is at least this value. For $T<1/2$ the loss is at most $(e^2/a)T(1-2T)\le e^2/(8a)$ since $T-z\le eT$. The corrections from (2), divided by $w$, are at most
$$
\frac{\kappa}{a}\,T(T-z)(T/3+1/6)
\le \frac{\delta}{a^3}z^2\bigl(z/(3a)+1/6\bigr).
$$
Hence the early margin from negative terms is at least
$$
\frac{L^2}{2}-\frac{L^3}{3}-\frac{Le^2}{8a}
-\frac{\delta}{a^3}\left(\frac{L^4}{12a}+\frac{L^3}{18}\right)-o(1)
>0.080-o(1).
$$
This pays for the positive cost. With no positive term the sign is immediate. This proves $\mathcal R(V-H)\le o(1)$ with absolutely bounded coefficients and degree at most four.

## 5. Restoring the core and all valuations

If the initial exterior mass satisfies $m\ge u$ the direct count in §1 applies. Otherwise $\sum_{p\in P}r_p\le u/a$. Replace exterior valuations by first-occurrence indicators and temporarily truncate small valuations at fixed $k$. This lowers the target penalty. The normalized canonical loss is at most
$$
\sum_{p>y}\frac1{p(p-1)}+\sum_{p}\frac{p^{-k}}{p-1}.
$$
Its limsup tends to zero as $k$ increases.

Set $S=t_0+\sum_{p\le y}w_p\min(v_p,k)$ and $s=\min(S,1)$. In (1) separate $(S-1)_+=S-s$ exactly on the right and by an upper bound on the left. Counting multiples term by term shows the shifted sum of $S$ dominates its canonical sum. The bounded function $s$ transfers in mean up to $o(1)$ by the [small-profile lemma](ReciprocalMass.md).

For $s=1$ the linear polynomial $W$ suffices. For $s<1$ put $d=1-s$, $v_p=\min(w_p/d,1)$ and $b_p=(w_p-d)_+$. Positive $v_p$ remain in $[a,1]$. On the target we have
$$
(s+W-1)_+=\sum b_py_p+d\left(\sum v_py_p-1\right)_+ .
$$
On the source $(s+W-2)_+\le\sum b_py_p+d(\sum v_py_p-2)_+$ by $d\le1$. Apply the preceding polynomial comparison to $v_p$. The polynomial may depend on the small profile. Exterior reciprocal mass and coefficients are bounded, and every admissible monomial has modulus at most $M$. The [uniform small-profile transfer](ReciprocalMass.md) therefore applies, including monomials near the boundary $M$. First take $M$ to infinity with $k$ fixed, then $k\to\infty$. This proves (1).

The ordered-increment construction builds on the [binary-price and small-prime proof](https://github.com/DenisUkranian/erdos-708-research/blob/main/research/cofactor_flow_2026_11_26/MIXED_BINARY_PRICES.md).

## 6. Mixed prices in a single band above one half

If every positive price lies in $[A,B]\subseteq[1/2,1]$ and $11B+7\le25A$, then (1) also holds at $t_0=0$. For example the prices in $[0.62,0.77]$ may occur together.

For $B=1/2$ use the [two-spare-prime theorem](https://github.com/DenisUkranian/erdos-708-research/blob/main/research/uniform_three_2026_11_26/TWO_SPARES.md). Otherwise put $\lambda=2B-1$ and write each positive price as $w=(1-\lambda)/2+\lambda v$ with $18/25\le v\le1$, keeping zero prices zero in both systems. On every integer, counting multiplicities, both target hinges vanish when there is at most one priced occurrence. For two or more, both loads are at least one and the target hinge is affine. The source hinge at two is convex. Add the two comparisons with weights $1-\lambda$ and $\lambda$. The file `ConvexGluing.lean` checks the finite algebra including the range of interpolation coefficients.
