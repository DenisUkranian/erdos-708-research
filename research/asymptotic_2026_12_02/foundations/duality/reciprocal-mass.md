# Erdős–Surányi problem 708. A joint certificate for reciprocal mass at most one

## Statement

Let a finite set $P$ of labels have costs $x_i\in(0,1]$, probabilities $r_i\in(0,1)$ and prices $v_i\in[0,d]$, where $0<d\le1$. Write $x(B)=\sum_{i\in B}x_i$, $Y(B)=\sum_{i\in B}v_i$, $y_E(B)=1_{E\subseteq B}$ and $r(E)=\prod_{i\in E}r_i$. A monomial $y_E$ is admissible if $x(E)\le1$. On their linear span define $\mathcal R(y_E)=r(E)$. Put $K=\sum_i r_i$.

**Theorem.** If $K\le1$, there are polynomials $H,V$ on admissible monomials, with zero constant terms, such that
$$
 H(B)\le (Y(B)-d)_+\quad(B\subseteq P),\qquad
 V(B)\ge (Y(B)-d-1)_+\quad(x(B)\le1),\qquad
 \mathcal R(V-H)\le0 .
$$
The absolute values of coefficients of degree $j$ are at most $32^j$. In the arithmetic application $r_p=1/p$. The earlier Theorem A on minimal sets of arbitrary order gave the threshold $K\le1/2$ without further price restrictions. The present theorem concerns conditional slices of the signed transfer. To deduce $g(n)\le (2+o(1))n$ one would also have to bound the remaining slices.

## Antichain reduction

Order the labels by nondecreasing cost, breaking ties in a fixed way. For $i\in P$ and $0<u\le v_i$ put $a=d+u-v_i>0$. Let $\mathcal F_i(u)$ consist of the inclusion-minimal sets $D\subseteq\{j:j<i\}$ satisfying $v(D)\ge a$ and $x(D)\le(1-x_i)/2$. Write $X=P\setminus\{i\}$. For an antichain $\mathcal F=\mathcal F_i(u)$ define $f(C)=1_{\exists D\in\mathcal F:D\subseteq C}$ and $f^+(C)=1_{\exists D\in\mathcal F:D\subsetneq C}$, where $C\subseteq X$. We claim that
$$
 \sum_{i\in B}\int_0^{v_i} f(B\setminus\{i\})\,du\le(Y(B)-d)_+
$$
on the whole cube, whereas
$$
 (Y(B)-d-1)_+\le\sum_{i\in B}\int_0^{v_i} f^+(B\setminus\{i\})\,du
$$
on admissible masks. Here $f,f^+$ depend on $i,u$.

For the first inequality telescope the hinge in increasing order. The root $D$ supplies the required price among the predecessors. For the second, split $B$ into two groups by assigning the labels in decreasing order to the group of smaller accumulated cost. For each nonempty subset $D'$ of one group we have $2x(D')-\max_{j\in D'}x_j\le1$. The excess of the heavier final group over the lighter one is bounded by the cost of the last label assigned to the heavier group. Twice the cost of the lighter group is at most one. The function $2x(D')-\max_{D'}x_j$ is increasing under inclusion.

Let $b_1,b_2$ be the sums of prices in the two groups. Then
$$
 (b_1+b_2-d-1)_+\le
 [b_1-\max(d,1+d-b_2)]_++[b_2-\max(d,1+d-b_1)]_+ .
$$
For $b_2\le1$ the first term equals the left side. For $b_1\le1$ the second term suffices. For $b_1,b_2\ge1$ the sum equals $b_1+b_2-2d$. Consider the telescoping increment in the first group in increasing order. If $s$ is the price of predecessors of $i$ within that group, the level $u$ contributes when $s\ge a$ and $s+b_2\ge1+a$ hold. Apply the cost bound to the predecessors together with $i$. The predecessors fit in half the remaining budget, so contain a root $D$. Its minimality gives $v(D)-a<\min_{j\in D}v_j\le1$. Thus the price of the labels $B\setminus(D\cup\{i\})$ is at least $s+b_2-v(D)>0$. The inclusion $D\subsetneq B\setminus\{i\}$ is strict. Apply the same argument to the second group.

## A minorant on the whole cube

Fix $i,u$ and the corresponding antichain $\mathcal F$ on $X$. For an empty antichain take the zero polynomials. For $E\subseteq X$ form the graph with vertices $D\in\mathcal F$ satisfying $D\subseteq E$. Join $D_1,D_2$ when $D_1\cup D_2\subsetneq E$. Write $\beta(E)=\max(0,c(E)-1)$, where $c(E)$ counts the connected components. If $\beta(E)>0$, two vertices in different components have union $E$. Thus $x(E)\le1-x_i$.

Set
$$
 h=\sum_{D\in\mathcal F}y_D-\sum_{E\subseteq X}\beta(E)y_E .
$$
Then $h(C)\le f(C)$ for every $C$. Process the sets $E\subseteq C$ in increasing order of cardinality and add $\beta(E)$ edges joining the components of the graph just defined until they are connected. After step $E$ all roots in $E$, if present, are connected in the accumulating graph. The endpoints of any edge in the graph at step $E$ were already connected at their own union, a proper subset of $E$. The new edges at step $E$ connect the remaining components. Finally the number of added edges is at least the number of roots in $C$ minus one. This proves the inequality. With no roots both sides vanish.

## An upper polynomial for the difference

Choose any order for adding roots $D$ to the antichain. Let $\mathcal G_D$ consist of the distinct inclusion-minimal sets $D'\setminus D$ for earlier roots $D'$. Each is nonempty. Adding $D$ can increase $\beta(E)$ by at most one and only when $E=D\cup W$ for some $W\in\mathcal G_D$. Indeed, the new vertex must be isolated in the presence of an old vertex. Every old vertex $D'\subseteq E$ must satisfy $D'\cup D=E$, so $E\setminus D$ is a minimal difference.

For $D\subseteq C$ write $k_D(C)=|\{W\in\mathcal G_D:W\subseteq C\setminus D\}|$. The preceding observation gives $\sum_{E\subseteq C}\beta(E)\le\sum_{D\subseteq C} k_D(C)$, with sums over $D$ restricted to roots here and below. If $f^+(C)=1$, the first root contained in $C$ has $k_D(C)=0$ and $C\setminus D\ne\varnothing$. Therefore
$$
 f^+(C)-h(C)
 \le\sum_{D\subseteq C}\{-1+\max(1_{C\setminus D\ne\varnothing},\,k_D(C))\}.
$$

Let $S_D$ be the set of labels in singleton members of $\mathcal G_D$, and let $T_D$ be the complement $X\setminus(D\cup S_D)$. Every other member of $\mathcal G_D$ lies entirely in $T_D$. For $m=|C\cap T_D|$ we have
$$
 \max(1_{C\setminus D\ne\varnothing},k_D(C))
 \le |C\cap S_D|+Q(m),
$$
where
$$
 Q(m)=m+\sum_{s\ge1}\left[-\binom m{2s}+(2s+1)\binom m{2s+1}\right].
$$
Indeed for $m=0,1,2,3$ the values of $Q$ are $0,1,1,3$. An antichain of subsets of size at least two has at most three members on three labels, or one on two labels. For $m\ge2$ sum the even binomial coefficients and the odd coefficients weighted by order to obtain $Q(m)=1+(m-2)2^{m-2}$. For $m\ge4$ this is at least $2^{m-1}$. Every antichain has at most $2^{m-1}$ members since it contains at most one set in each pair differing in the presence of a fixed label.

Form the polynomial
$$
 J_{i,u}=\left[\sum_{D\in\mathcal F} y_{D\cup\{i\}}
 \left(-1+\sum_{j\in S_D}y_j+
 Q\Big(\sum_{j\in T_D}y_j\Big)\right)\right]_{x\le1}.
$$
Brackets denote Boolean-basis expansion followed by removal of monomials of cost above one. A binomial coefficient of order $q$ in a sum of indicators expands as a sum over $q$-element subsets. Thus $J_{i,u}\ge y_i(f^+-h)$ on admissible rows.

## Reciprocal moments

For fixed $i,u,D$ put $L=D\cup\{i\}$ and
$$
 b_L=\sum_{j\notin L:\,x(L\cup\{j\})\le1}r_j,\qquad
 e_q=\sum_{Z\subseteq T_D:\,|Z|=q,\ x(L\cup Z)\le1}r(Z).
$$
The inner bracket of $\mathcal R(J_{i,u})$ in units of $r(L)$ equals
$$
 -1+b_L+\sum_{s\ge1}\{-e_{2s}+(2s+1)e_{2s+1}\}.
$$
Counting pairs consisting of an admissible set and a distinguished element gives $(q+1)e_{q+1}\le b_L e_q$. For $b_L\le1$ each paired term in the sum is nonpositive. Thus the local condition $b_L\le1$ for every root arising in the construction suffices, even if $K>1$. For $K\le1$ we obtain the quantitative bound
$$
 \mathcal R(J_{i,u})\le(K-1)\sum_{D\in\mathcal F}r(D\cup\{i\}).
$$

Finally take $H=\sum_i\int_0^{v_i} y_i h\,du$ and $V=H+\sum_i\int_0^{v_i} J_{i,u}\,du$. The root families are constant between finitely many thresholds, so the integrals are finite sums. The established signs give both pointwise bounds and the reciprocal-moment comparison. All monomials of $H$ are admissible by $\beta$. At fixed degree $j$ there are at most $j$ possible anchors and $2^j$ roots inside a specified monomial. For each root the coefficient in $J$ is at most $j+1$. The graph-correction coefficient $\beta(E)$ is at most $2^{|E|}$. Each anchor contributes over an interval of length at most one. The common coefficient base $32$ thus works for both polynomials.

Under the global condition $K\le1$ the sign extends to the exact canonical source. Indeed, $\mathcal R$ is represented by a probability measure on admissible masks. By inversion its atom at an admissible $B$ equals $r(B)\sum_q(-1)^q e_q^{(B)}$, where $e_q^{(B)}$ sums reciprocal products over $q$-element extensions of $Z$ with $x(B\cup Z)\le1$. By $(q+1)e_{q+1}^{(B)}\le K e_q^{(B)}$ each difference $e_{2s}^{(B)}-e_{2s+1}^{(B)}$ is nonnegative, including $s=0$. The masses sum to $\mathcal R(1)=1$ and inversion recovers the required moments. If $J_2$ is the exact interpolant of $(Y-d-1)_+$ on admissible masks, it follows that $\mathcal R(J_2)\le\mathcal R(V)\le\mathcal R(H)$ already for the finite set.

For original untruncated prices $w_i$ and core price $t=1-d$ put $v_i=\min(d,w_i)$ and $b_i=(w_i-d)_+$, and add the same polynomial $\sum_i b_i y_i$ to $H,V$. This is justified by $(t+\sum_Bw_i-1)_+=\sum_Bb_i+(Y(B)-d)_+$ and $(t+\sum_Bw_i-2)_+\le\sum_Bb_i+(Y(B)-d-1)_+$. For original prices at most one the stated coarse coefficient base also remains valid.

The [earlier report](https://github.com/redlydi/Erdos708-Research/blob/HEAD/reports/erdos708-stage4-higher-order.md) and the [joint-duality paper](https://github.com/redlydi/Erdos708-Research/blob/HEAD/reports/erdos708-stage4-joint-threshold-duality.md) give the definitions and the arithmetic passage to slices.

## Arithmetic corollary for arbitrary shifts

Let $c_*=1/(e+2)$, $P\subseteq[M^{c_*},M]\cap\mathbb P$, $0\le w_p\le1$ and $W(m)=\sum_{p\in P,\,p\mid m}w_p$. Uniformly over $P$, the prices, $0\le t\le1$ and intervals $I$ of $M$ consecutive integers, for $M\to\infty$ we have
$$
 \frac1M\sum_{a=1}^M(t+W(a)-2)_+
 \le \frac1M\sum_{b\in I}(t+W(b)-1)_++o(1).
$$
The price range allows arbitrary simultaneous prices between zero and one. In particular, a target row may carry five or more active prime divisors.

Indeed, put $x_p=\log p/\log M$ and $r_p=1/p$. Every carrier $L=D\cup\{i\}$ contains at least two labels. Hence
$$
 b_L\le\sum_{M^{c_*}\le p\le M^{1-2c_*}}\frac1p
 \le \log\frac{1-2c_*}{c_*}+o(1)=1+o(1)
$$
by Mertens' theorem. Also $K=O(1)$. For $b_L\le1+\eta$ and $\eta\ge0$ the previous pair estimate gives an upper bound $\eta(1+\sum_{s\ge1}e_{2s})\le \eta e^K$ in units of $r(L)$. The integral sum of $r(L)$ over roots is at most $Ke^K$. Consequently $\mathcal R(V-H)\le o(1)$ uniformly.

For any of the polynomials $G$ and any interval $J$ of length $M$, the error between $\mathcal R(G)$ and the mean of $G$ on divisor masks of integers from $J$ is at most $O(1/\log M)$. For each monomial whose labels have product $q\le M$ the counting error is at most $1/M$. Write $q=hp$ with largest prime $p$. If an extension exists then $M/h\ge M^{c_*}$, so Chebyshev's bound gives at most $O(M/(h\log M))$ extensions. Summing with coefficient base $C=32$ costs at most a constant times $C\prod_{p\in P}(1+C/p)\le Ce^{CK}$. Canonical masks on $[1,M]$ are admissible, and the target minorant holds on all masks. This proves the formula for $t<1$. The case $t=1$ follows by continuity.

## Extension to five factors

The preceding arithmetic corollary holds with $c=100/501<1/5$ in place of $c_*$. Five active primes can now occur together on the canonical interval as well as the shifted interval. In defining $\mathcal G_D$ add singleton roots first in increasing cost, then the other roots in any order.

Write $N=1/c=5.01$. Measure costs in units of $c$ in the remainder of the proof, so $s_p=\log p/(c\log M)\ge1$. For a given $L$ let $z=N-\sum_{p\in L}s_p$ be the residual budget in these units. Then $b_L\le\log(\max(1,z))+o(1)$ uniformly. For $z\le e$ the previous estimate applies. If $z>e$ then $|L|=2$, since otherwise $z\le2.01$. Write $L=\{i,j\}$ and $D=\{j\}$ with $j<i$. Then $e< z\le3.01$. Set $a=(N-z)/2$. Each label of $S_D$ has cost at most $s_j\le a$ since only earlier singleton roots preceded $D$. All active compatible labels of cost greater than $a$ outside $L$ therefore belong to $T_D$.

Let $h$ be the reciprocal mass of all primes in the range $1\le s_p\le z$ minus $b_L$. Then $h\ge0$ and $b_L=\log z-h+o(1)$. By Mertens' theorem the reciprocal mass of unordered pairs of distinct primes in the full range $s_p,s_q>a$ with $s_p+s_q\le z$ equals
$$
 F(a,z)+o(1),\qquad F(a,z)=\tfrac12\iint_{s_1,s_2>a,\ s_1+s_2\le z}\frac{ds_1\,ds_2}{s_1s_2}.
$$
Here $a\ge1$. The error is uniform over the relevant $a,z$: approximate the triangles by a square grid on a fixed compact set, apply Mertens' theorem on its cells, then send the mesh to zero. The diagonals cost $o(1)$. Removing the missing primes reduces the pair mass by at most $h(\log(z-1)+o(1))\le h$ for sufficiently large $M$. Indeed each partner of a removed prime satisfies $1\le s_q\le z-1$, and $\log(2.01)<1$. Hence $e_2\ge F(a,z)-h+o(1)$. For triples every $s_p\le z-2\le1.01$, so $3e_3\le\tfrac12(\log(1.01)+o(1))^3$. Moments of order at least four vanish.

On the integration triangle $1/(s_1s_2)\ge4/z^2$, giving
$$
 F(a,z)\ge (1-2a/z)^2=(2-5.01/z)^2.
$$
The triangle is nonempty because $z>e>5.01/2$. We verify $(2-5.01/z)^2-(\log z-1)>0.005$ uniformly. Concavity of the logarithm gives $\log z-1\le z/3-0.9$ since $\log3<1.1$. For $u=3-z\in[-0.01,0.3]$ we have
$$
 30z^2\left[(2-5/z)^2-(z/3-0.9)\right]
 =10u^3+57u^2-12u+3>2.36.
$$
by completing the square in the last three terms and using $u\ge-0.01$. Since $30z^2<272$ the difference in brackets exceeds $0.0086$. Replacing 5 by 5.01 reduces it by less than $2(2-5/z)(0.01/z)<0.0026$. Thus
$$
 -1+b_L-e_2+3e_3
 \le \log z-1-F(a,z)+\tfrac12(\log(1.01))^3+o(1)<0
$$
on all such roots for large $M$. For $z\le e$ the upper bound remains $o(1)$ in units of $r(L)$. Summation and arithmetic transfer complete the proof.

For example, for $t=0$, any $A\subseteq[1,M]$ of cardinality $n$, and prices supported on primes from $M^{100/501}$ upwards, the corollary gives
$$
 \sum_{a\in A}W(a)-\sum_{b\in I}(W(b)-1)_+\le 2n+o(M),
$$
because $\sum_A W\le2n+\sum_{a=1}^M(W(a)-2)_+$. At positive lower density $n/M$ the error is $o(n)$. The formula bounds all such dual prices. The full assertion of problem 708 also requires control of smaller primes and passage to integer covers.

**Integer corollary.** For any $A,I$ there is a set $B\subseteq I$ of cardinality at most $2n+o(M)$ such that
$$
 \sum_{b\in B}v_p(b)\ge\sum_{a\in A}v_p(a)\qquad(p\ge M^{100/501}).
$$
If $n\ge\rho M$ for fixed $\rho>0$, this gives $2n+o(n)$ throughout the stated range simultaneously. If $0\in I$ take $B=\{0\}$ in the divisibility formulation. Otherwise use valuations of absolute values.

Indeed, for $X(m)=\sum_p w_p v_p(m)$ replacing $W$ by $X$ increases the positive part on the target and increases the canonical sum over $A$ by at most
$$
 M\sum_{p\ge M^c}\sum_{j\ge2}p^{-j}=o(M).
$$
Thus the previous upper bound applies to $\sum_A X-\sum_I(X-1)_+$ as well. Relax the row-selection variables $B$ to $0\le y_b\le1$. The dual of minimizing $\sum_b y_b$ under the prime-valuation constraints maximizes $\sum_A X-\sum_I(X-1)_+$ over $w_p\ge0$. A price $w_p>1$ can be lowered to one: on all multiples of $p$ the penalty stays linear, and the increase in dual value equals $(w_p-1)(\sum_Iv_p-\sum_Av_p)\ge0$. The sign follows by counting multiples of $p^j$ in an interval of length $M$. An optimal vertex has no more fractional variables than there are relevant primes, since otherwise the corresponding columns are dependent and a small perturbation in both directions would preserve feasibility. Rounding up the fractional coordinates adds at most $\pi(M)=o(M)$ rows, yielding $B$.

**Comparison with the earlier arithmetic theorem.** For $t=0$ the earlier [Theorem 1 on removing the gap](https://github.com/redlydi/Erdos708-Research/blob/HEAD/reports/erdos708-gap-removal.md) treats arbitrary prices on all $p>M^{50/351}$ with the stronger error $o(M/(\log M)^k)$ for every fixed $k$. The arithmetic and integer corollaries above for $t=0$ give an independent proof in this range. The improvement over Theorem A on minimal sets concerns the finite conditional slice with arbitrary costs and prices and no lower bound on prime size. Its reciprocal-mass threshold increases from $1/2$ to $1$ and may be tested root by root.

## Removing the prime-size lower bound in the mass theorem

**Arithmetic theorem.** Let $S_0$ be any fixed finite set of primes. Suppose $0\le w_p\le1$ for $p\le M$ and
$$
 \sum_{p\notin S_0:\,w_p>0}\frac1p\le1.
$$
Put $X(m)=\sum_{p\le M}w_p v_p(m)$. For any interval $I$ of $M$ consecutive positive integers and $0\le t_0\le1$, uniformly over prices, $t_0$ and shifts for fixed $S_0$,
$$
 \sum_{a=1}^M(t_0+X(a)-2)_+\le
 \sum_{b\in I}(t_0+X(b)-1)_++o_{S_0}(M).
$$
Examples include arbitrary active subsets of the intermediate band $M^{0.02}\le p\le M^{0.04}$ of asymptotic reciprocal mass up to $\log 2$, together with other active primes within the stated condition. The earlier price-unrestricted certificate on a conditional slice required reciprocal mass at most $1/2$.

**Counting admissible moduli.** For fixed $C\ge1$ and a set of primes $Q$ with $\sum_{p\in Q}1/p\le1$ we have uniformly
$$
 \frac1M\sum_{E\subseteq Q:\, \prod_{p\in E}p\le M} C^{|E|}=o_C(1).
$$
Indeed, for $|E|>j$, after division by $M$, the sum is at most $\sum_{k>j} C^k/k!$ by replacing $1/M$ with $1/\prod E$. For $|E|\le j$ and $\prod E\le\sqrt M$ there are at most $\sqrt M$ distinct moduli, each of weight at most $C^j$. For $\sqrt M<\prod E\le M$ and $|E|\le j$ the largest prime is at least $M^{1/(2j)}$. Writing $\prod E=hp$, Chebyshev's estimate gives $O(jM/(h\log M))$ possible extensions per $h$. Summation with the weights gives $O(jCe^C M/\log M)$. First take $M\to\infty$ for fixed $j\ge1$, then $j\to\infty$.

**Proof of the arithmetic theorem.** Fix $Z\ge\max(S_0\cup\{2\})$ and an integer $k\ge1$. For $p\le Z$ replace $v_p$ by $\min(v_p,k)$, and for $p>Z$ replace it by $1_{p\mid m}$. On the canonical interval the lost load divided by $M$ is at most
$$
 \sum_{p\le Z}\frac{p^{-k}}{p-1}+\sum_{p>Z}\frac{1}{p(p-1)}.
$$
The replacement only decreases the target penalty. Prove the estimate after replacement, then pass first to the limit in $k$ and then in $Z$.

Put $h=\prod_{p\le Z}p^k$ and consider each residue class modulo $h$ separately. The sum $t$ of the baseline price $t_0$ and the truncated small-prime contributions is constant on the class. The exterior labels $Q=\{p>Z:w_p>0\}$ satisfy the mass condition with cost $\log p/\log M$. For $t<1$ the joint-certificate theorem and restoration of untruncated prices give $H,V$ with the upper and lower pointwise inequalities and $\mathcal R(V-H)\le0$. For $t\ge1$ take one polynomial $t-1+\sum_{p\in Q}w_p y_p$ on both sides: it equals the target hinge and majorizes the source hinge. Its constant term is bounded in terms of $Z,k$.

Each admissible monomial with modulus $q=\prod_{p\in E}p$ satisfies $(q,h)=1$. By the Chinese remainder theorem there are $M/(hq)+O(1)$ integers in an interval of length $M$ lying in the chosen class modulo $h$ and divisible by $q$, uniformly in the shift. For each polynomial $G$ its sum in the class equals $(M/h)\mathcal R(G)+o(M)$ by the count of admissible moduli and the common coefficient base. Here $h$ is fixed before passing to the limit in $M$. The canonical masks are admissible and the target minorant holds unconditionally. Sum over the $h$ residue classes and take the limits in the specified order. This proves the theorem. Reflect negative intervals not containing zero.

When $t_0=0$ the same duality and rounding argument gives integer coverage for any specified set of valuation demands $Q_M$ satisfying $\sum_{p\in Q_M\setminus S_0}1/p\le1$, using $2n+o_{S_0}(M)$ positions for arbitrary $A$. The proof uses the joint support condition.
