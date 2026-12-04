# Unit anchors with light reciprocal mass up to 11/30

Put $J=[1,M]\cap\mathbb Z$. Let $I$ consist of $M$ consecutive positive integers. Assume $y\to\infty$, $y=M^{o(1)}$, and let $X(v)=\sum_p w_pv_p(v)$ with $0\le w_p\le1$. The nonzero prices on $p>y$ are light prices $0<w_p\le1/2$ and unit prices $w_p=1$. Denote the exterior light support by $L$ and put
\[
 m=\sum_{p>y}w_p/p,\qquad \lambda(d)=\sum_{p\in L}\min(w_p/d,1)/p\quad(d>0).
\]
Consider the comparison
\[
 \sum_{v\in J}(t_0+X(v)-2)_+
 \le \sum_{v\in I}(t_0+X(v)-1)_++o(M),\qquad 0\le t_0\le1.
 \tag{1}
\]

**Theorem 1.** If $w_p=0$ for $p\le y$, then $\lambda(1-t_0)\le11/30+o(1)$ suffices for $t_0<1$. The total exterior mass and the relative positions of the two supports are unrestricted.

**Theorem 2.** Prices on $p\le y$ may be arbitrary. Suppose
\[
 \tau(m)=\max\left(\frac m{1+m}, m-\frac{m^2}{2}\right).
\]
If $m>0$ and $\lambda(\tau(m))\le11/30+o(1)$, then (1) holds for all $t_0\in[0,1]$. In particular $\sum_{p\in L}w_p/p\le (11/30+o(1))\tau(m)$ suffices. If $m=o(1)$, the comparison holds for any ratio of the masses.

**Theorem 3.** Suppose $w_p=0$ for $p\le y$ and $t_0=0$. Partition the positive exterior prices into a light support $L$ as above and an arbitrary positive support $H$. Put $s=\sum_{p\in H,\ p\le M^{1/3}}1/p$. A sufficient condition is
\[
 \sum_{p\in L}w_p/p\le1/3,\qquad
 \sum_{p\in H}(1-w_p)/p\le\frac{\min(s,19/30)^2}{100}.
 \tag{2}
\]
The prices on $H$ may differ from one. A simple sufficient special case of (2) is $s\ge c>0$ together with sufficiently small maximum deviation of the heavy prices from one and bounded reciprocal mass of $H$.

## Margin at unit anchors

Write $U=317/250$, $b=811/2000$, $\lambda_0=11/30$, $S=1-\lambda_0=19/30$, $L_0=S-b$ and $K=U-\lambda_0-b$. The reciprocal prime mass in $(M^{1/3},M^{1/2}]$ is at most $b+o(1)$ by Mertens' estimate since $\log(3/2)<b$. Write
\[
 R(s)=S s^2/2-s^3/3.
\]

Use the [unit-anchor decomposition](UnitAnchors_RU.md). On a fixed slice $d=1-t_0>0$, order the light labels first and then the unit labels by increasing prime. Let $z_q$ be the preceding reciprocal mass of unit labels, $B_q$ the normalized mass of all cheap predecessors ($p^2q\le M$), and $T_q$ the normalized mass of compatible predecessors ($pq\le M$). At a unit anchor the reciprocal moment of the source majorant minus that of the target minorant is at most
\[
 d\,q^{-1}B_q(T_q-1). \tag{3}
\]
The light prefix is covered by the two-spare-prime argument. When the total normalized mass satisfies $\ge3-\sqrt3$ the canonical quadratic estimate from the [proof for prices from $16/25$](ProductHinge_RU.md) suffices. For now take normalized mass below $3-\sqrt3<U$.

Write $\lambda=\lambda(d)$, $s=\sum_{q\le M^{1/3},\ w_q=1}q^{-1}$ over exterior labels. For $q\le M^{1/3}$ every preceding unit label is cheap, hence $B_q\ge z_q$, while $B_q\le T_q\le z_q+\lambda$ always holds. Thus the initial interval of length $t\le\min(s,S)$ gives a reserve in units of $d$ of at least
\[
 (1-\lambda)t^2/2-t^3/3+o(1)\ge R(t)+o(1).
 \tag{4}
\]
This is a Riemann sum with step size $1/q=o(1)$. The positive part of (3) in units of $d$ is at most
\[
 P=\int_1^U v(v-1)\,dv+o(1)
\]
by $B_q\le T_q\le z_q+\lambda$ and $v=z_q+\lambda$. The initial reserve is disjoint from this positive contribution.

If every residual is nonpositive, the comparison follows. Otherwise some label satisfies $T_q>1$. Each of its compatible unit predecessors is at most $M^{1/2}$ since it is smaller than $q$ and compatible with $q$. Hence $T_q\le s+\lambda+b+o(1)$ by Mertens' estimate, and $s\ge L_0-o(1)$. If $s\ge S$ use the strict inequality $R(S)>P-o(1)$.

For $s<S$ every early residual is nonpositive. At each remaining anchor $q>M^{1/3}$ a cheap unit predecessor is below $M^{1/3}$, giving $B_q\le s+\lambda$. The cost is bounded by
\[
 (s+\lambda_0)\int_1^U(\min(v,s+\lambda_0+b)-1)_+\,dv+o(1)
 =(s+\lambda_0)\frac{(U-1)^2-(K-s)_+^2}{2}+o(1),
 \tag{5}
\]
for $s\ge L_0$. Shifting the lower endpoint by $o(1)$ is harmless by continuity. If $K\le s<S$, expression (5) is at most $(U-1)^2/2+o(1)$, while the increasing $R(s)$ already exceeds this quantity at $K$. If $L_0\le s<K$ write $F(s)$ for the difference between $R(s)$ and the right-hand side of (5) without its error. For $r=43/100$,
\[
 F(s)=F(r)+F'(r)(s-r)+(s-r)^2\left(\frac{s+2r}{6}+\frac{1-2K}{2}\right).
\]
Here $F'(r)>0$, $F(r)+F'(r)(L_0-r)>0$, and the bracket is nonnegative when $s\ge L_0$. All strict comparisons are checked by `UnitAnchorBudget.lean`. Thus $R(s)$ covers (5) with a uniform margin. The proof is stable under $\lambda\le\lambda_0+o(1)$ since only bounded continuous functions on compact ranges and the length of the early interval change, the latter by $o(1)$. Theorem 1 now follows by [transfer of the compatible monomials](UnitAnchors_RU.md). At $t_0=1$ the comparison is linear.

## An arbitrary small-prime profile

Take first occurrences of exterior primes and handle higher powers and the saturated part of the core by the [transfer lemma](ProductHinge_RU.md). Condition on the small-profile capped price $s_0\in[0,1]$, including $t_0$, and put $d=1-s_0$. Write $W$ for the exterior load. We must compare $(W-1-d)_+$ and $(W-d)_+$. At $d=0$ use the common linear certificate. At large normalized mass the previous canonical quadratic bound suffices. Thus the difficult slices have $m\le\sum_{p>y}\min(w_p/d,1)/p<3-\sqrt3$.

If $0<d\le\tau(m)$, use a quadratic lower bound for the canonical cap $\min(W,1+d)$. Independently retaining present labels with probabilities $w_p$ gives a count $N$ with
\[
 \min(W,1+d)\ge\min(W,1)\ge\Pr(N>0).
\]
The first quadratic minorant is $\mathbb E[N-\binom N2]$, with reciprocal mean at least $m-m^2/2$. The second is $\mathbb E[2aN-a^2N^2]$, where $a=1/(1+m)$, by $2aN-a^2N^2\le1_{N>0}$. Its reciprocal mean is at least
\[
 2am-a^2(m+m^2)=m/(1+m).
\]
Retain compatible pairs in each polynomial, which is exact on the source. Use $W$ minus the better minorant as a source majorant, and $W-d$ as a target minorant. Their reciprocal difference is nonpositive because the canonical cap has a minorant of reciprocal mean at least $\tau(m)\ge d$.

On the remaining slices $d>\tau(m)$ we have $\lambda(d)\le\lambda(\tau(m))$. The budget above compares all unit increments, and the two-spare-prime argument with a filter covers the light increments. This filter depends only on the small-prime profile. The [compatible pair argument](MixedPairCredit_RU.md) proves transfer with any bounded profile multiplier. Bounded normalized mass on the slices and monomial coefficients proportional to the product of normalized prices give the other transfer hypotheses. On slices of large normalized mass choose a subset of normalized mass $3-\sqrt3+o(1)$ for the nonlinear terms. After rescaling, the remaining terms are linear with coefficients proportional to the original price. If the original exterior mass satisfies $m\ge3-\sqrt3$, the exterior cap and monotonicity already prove the comparison. Thus $m$ may be assumed bounded during transfer. This proves Theorem 2.

## Heavy prices close to one in reciprocal mass

In Theorem 3 round every price $H$ up to one and put $D_H=\sum_{p\in H}(1-w_p)/p$. Restoring the original prices does not increase the canonical positive-part hinge. On the target it lowers the average hinge by at most $D_H+o(1)$ by the Lipschitz property and the count of multiples. Occurrences beyond the first are handled at cost $o(1)$.

If the rounded mass is at least $U'=51/40$, then the original mass is at least $U'-S^2/100>U$ and its canonical cap suffices. For rounded mass up to $U'$ repeat (3)–(5) without switching at $3-\sqrt3$. In each upper bound the difference between the upper limits $U$ and $U'$ costs at most
\[
 J_*=\int_U^{U'}v(v-1)\,dv
\]
in either estimate. Since $\lambda\le1/3$, the early reserve on the interval of length $t$ gains $t^2/60$ over (4), of which at most $t^2/100$ is spent on rounding if $t=\min(s,S)$.

If there are no positive residuals, the early reserve $R(t)\ge S t^2/6$ suffices for rounding and the tail cost vanishes. Otherwise, when $L_0\le s\le K$, the tangent used in (5) gives $F(s)>J_*$ without the gain. At $K\le s<S$ the old lower bound plus $K^2/150$ exceeds $J_*$. At $s\ge S$ the old difference $R(S)-P$ plus $S^2/150$ also exceeds $J_*$. Lean checks these comparisons. This pays for rounding and proves Theorem 3.

For $n\ge cM$ with fixed $c>0$, each comparison gives upper bound $2n+o(n)$ for the dual value of the indicated prices. Lean checks the rational budget, the sign of the tangent bound on the full interval and the quadratic cap estimate. Transfer and the price hypotheses are treated in the written proof.
